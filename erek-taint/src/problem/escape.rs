//! Intraprocedural and upward heap-escape gating for [`TaintProblem`].

use std::collections::{HashMap, HashSet, VecDeque};

use erek_analysis::callgraph::{func_or_lit_defines_prop, is_closed_local_cb_arg};
use erek_analysis::dataflow::heap::FieldKey;
use erek_analysis::dataflow::ifds::{CallGraphOracle, FactId};
use erek_ir::{CallKind, Const, FuncId, InstId, LexEnvKind, Op, Sym, ValueDef, ValueId};

use crate::fact::{HeapKey, TaintBase, TaintFact};
use crate::names::call_base_value;
use crate::oracle::Oracle;
use crate::summary::Endpoint;

use super::channel::{ESCAPED_SITE_WILDCARD_ID, escaped_wildcard_owner, is_escaped_wildcard_site};
use super::indexes::is_global_object;
use super::lex_env::{extract_lex_slot, is_synthetic_slot_sym};
use super::{ParamBinding, SiteClass, TaintProblem, param_binding};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum LocalSiteEscape {
    DirectOnly,
    ContainerOnly,
    Escapes,
}

impl<'m> TaintProblem<'m> {
    pub(super) fn classify_local_site_escape(&self, site: InstId) -> LocalSiteEscape {
        if is_escaped_wildcard_site(site) || self.in_path_replay {
            return LocalSiteEscape::Escapes;
        }
        let idx = site.index();
        let cached = self.site_local_escape_memo.borrow().get(idx).copied();
        match cached {
            Some(1) => return LocalSiteEscape::DirectOnly,
            Some(2) => return LocalSiteEscape::ContainerOnly,
            Some(3) => return LocalSiteEscape::Escapes,
            _ => {}
        }
        let ans = self.classify_local_site_escape_uncached(site);
        let tag = match ans {
            LocalSiteEscape::DirectOnly => 1,
            LocalSiteEscape::ContainerOnly => 2,
            LocalSiteEscape::Escapes => 3,
        };
        let mut memo = self.site_local_escape_memo.borrow_mut();
        if memo.len() <= idx {
            memo.resize(idx + 1, 0);
        }
        memo[idx] = tag;
        ans
    }

    pub(super) fn classify_local_site_escape_uncached(&self, site: InstId) -> LocalSiteEscape {
        let Some(site_inst) = self.module.inst(site) else {
            return LocalSiteEscape::Escapes;
        };
        if !matches!(
            site_inst.op,
            Op::AllocObject { .. }
                | Op::AllocArray { .. }
                | Op::AllocRegExp { .. }
                | Op::CreateObjectWithExcludedKeys { .. }
                | Op::CopyRestArgs { .. }
                | Op::GetUnmappedArgs
        ) {
            return LocalSiteEscape::Escapes;
        }
        let Some(res_v) = site_inst.result else {
            return LocalSiteEscape::Escapes;
        };
        let Some(owner) = self.links.inst_func(self.module, site) else {
            return LocalSiteEscape::Escapes;
        };
        if Some(owner) == self.harness.fid || self.is_func_main_0_site(site) {
            return LocalSiteEscape::Escapes;
        }
        let Some(fd) = self.module.func(owner) else {
            return LocalSiteEscape::Escapes;
        };
        let is_owner_local_alloc = |v: ValueId| -> bool {
            let pv = crate::names::peel_movs_fast(self.module, v);
            let Some(ValueDef::Inst(diid)) = self.module.value(pv).map(|val| val.def) else {
                return false;
            };
            self.links.inst_func(self.module, diid) == Some(owner)
                && matches!(
                    self.module.inst(diid).map(|i| &i.op),
                    Some(
                        Op::AllocObject { .. }
                            | Op::AllocArray { .. }
                            | Op::CreateObjectWithExcludedKeys { .. }
                            | Op::CopyRestArgs { .. }
                            | Op::GetUnmappedArgs
                    )
                )
        };

        let mut tracked: HashSet<ValueId> = HashSet::from([res_v]);
        let mut stored_into_container = false;
        let mut changed = true;
        while changed {
            changed = false;
            for &b in &fd.blocks {
                let Some(bb) = self.module.block(b) else {
                    continue;
                };
                for &iid in &bb.insts {
                    let Some(inst) = self.module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::Mov { src } => {
                            if tracked.contains(src)
                                && let Some(r) = inst.result
                            {
                                changed |= tracked.insert(r);
                            }
                        }
                        Op::Phi { entries } => {
                            if entries.iter().any(|(_, inc)| tracked.contains(inc))
                                && let Some(r) = inst.result
                            {
                                changed |= tracked.insert(r);
                            }
                        }
                        Op::CreateObjectWithExcludedKeys { obj, .. } => {
                            if stored_into_container
                                && tracked.contains(obj)
                                && let Some(r) = inst.result
                            {
                                changed |= tracked.insert(r);
                            }
                        }
                        Op::CopyDataProps { dst, src } | Op::ArraySpread { dst, src, .. } => {
                            if stored_into_container && tracked.contains(src) {
                                if is_owner_local_alloc(*dst) {
                                    changed |= tracked.insert(*dst);
                                } else {
                                    return LocalSiteEscape::Escapes;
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
                        }
                        | Op::DefineMethod {
                            object,
                            func: value,
                            ..
                        } => {
                            if tracked.contains(value) {
                                if is_owner_local_alloc(*object) {
                                    if !stored_into_container {
                                        stored_into_container = true;
                                        changed = true;
                                    }
                                    changed |= tracked.insert(*object);
                                } else {
                                    return LocalSiteEscape::Escapes;
                                }
                            }
                        }
                        Op::LoadProp { object, .. }
                        | Op::LoadPropIdx { object, .. }
                        | Op::LoadPropDyn { object, .. }
                        | Op::LoadPrivate { obj: object, .. }
                        | Op::LoadSuper {
                            this_value: object, ..
                        } => {
                            if stored_into_container
                                && tracked.contains(object)
                                && let Some(r) = inst.result
                            {
                                changed |= tracked.insert(r);
                            }
                        }
                        Op::Compare { .. }
                        | Op::UnaryOp { .. }
                        | Op::BinaryOp { .. }
                        | Op::TestProp { .. }
                        | Op::DeleteProp { .. }
                        | Op::GetPropIterator { .. }
                        | Op::NextPropName { .. }
                        | Op::CondBranch { .. }
                        | Op::Branch { .. }
                        | Op::Switch(_)
                        | Op::GetEnv { .. }
                        | Op::ThrowUndefinedIfHole { .. }
                        | Op::ThrowUndefinedIfHoleWithName { .. }
                        | Op::ThrowIfNotObject { .. }
                        | Op::ThrowConstAssignment { .. } => {}
                        Op::GetIterator { obj } | Op::GetAsyncIterator { obj } => {
                            if stored_into_container
                                && tracked.contains(obj)
                                && let Some(r) = inst.result
                            {
                                changed |= tracked.insert(r);
                            }
                        }
                        Op::Call {
                            callee,
                            this,
                            args,
                            kind,
                        } => {
                            let base_opt = call_base_value(self.module, inst);
                            let callee_hit = tracked.contains(callee);
                            let this_hit = this.is_some_and(|t| tracked.contains(&t))
                                || base_opt.is_some_and(|bv| tracked.contains(&bv));
                            let arg_hit = args.iter().any(|a| tracked.contains(a));
                            if callee_hit || this_hit || arg_hit {
                                if !stored_into_container
                                    && !callee_hit
                                    && !this_hit
                                    && args.len() == 1
                                    && matches!(
                                        kind,
                                        CallKind::Apply
                                            | CallKind::NewSpread
                                            | CallKind::SuperSpread
                                    )
                                    && matches!(
                                        site_inst.op,
                                        Op::AllocArray { .. }
                                            | Op::CopyRestArgs { .. }
                                            | Op::GetUnmappedArgs
                                    )
                                {
                                    continue;
                                }
                                let benign_arkui_callee = callee_hit
                                    && this_hit
                                    && self.arkui.is_non_escaping_view_call(iid)
                                    && self
                                        .module
                                        .value(crate::names::peel_movs_fast(self.module, *callee))
                                        .and_then(|v| match v.def {
                                            ValueDef::Inst(liid) => self.module.inst(liid),
                                            _ => None,
                                        })
                                        .is_some_and(|linst| {
                                            matches!(
                                                &linst.op,
                                                Op::LoadProp { object, .. }
                                                | Op::LoadSuper {
                                                    this_value: object,
                                                    ..
                                                }
                                                    if this.or(base_opt).is_some_and(|tv| {
                                                        crate::names::peel_movs_fast(
                                                            self.module,
                                                            tv,
                                                        ) == crate::names::peel_movs_fast(
                                                            self.module,
                                                            *object,
                                                        )
                                                    })
                                            )
                                        });
                                let eff_callee_hit = callee_hit && !benign_arkui_callee;
                                if !eff_callee_hit {
                                    if self.arkui.is_bookkeeping_noop_call(iid)
                                        || self.arkui.is_view_create_call(iid)
                                    {
                                        continue;
                                    }
                                    if let Some(ps) = self.arkui.param_sync_call(iid) {
                                        if tracked.contains(&ps.val) {
                                            if is_owner_local_alloc(ps.recv_this) {
                                                if !stored_into_container {
                                                    stored_into_container = true;
                                                    changed = true;
                                                }
                                                changed |= tracked.insert(ps.recv_this);
                                            } else {
                                                return LocalSiteEscape::Escapes;
                                            }
                                        }
                                        continue;
                                    }
                                    if let Some(rc) = self.arkui.render_closure_at(iid) {
                                        let cb_idx = match rc.kind {
                                            super::arkui_view::RenderClosureKind::ObserveComponent => 0,
                                            super::arkui_view::RenderClosureKind::IfElseBranch => 1,
                                        };
                                        if !stored_into_container
                                            && args.iter().enumerate().all(|(ai, av)| {
                                                ai != cb_idx || !tracked.contains(av)
                                            })
                                        {
                                            continue;
                                        }
                                    }
                                    if self.arkui.foreach_update_at(iid).is_some()
                                        && !stored_into_container
                                        && args
                                            .iter()
                                            .enumerate()
                                            .all(|(ai, av)| ai <= 1 || !tracked.contains(av))
                                    {
                                        continue;
                                    }
                                    if let Some(dw) = self.arkui.declare_watch_at(iid)
                                        && !stored_into_container
                                        && !this_hit
                                        && !tracked.contains(&dw.prop_arg)
                                        && args
                                            .iter()
                                            .enumerate()
                                            .all(|(ai, av)| ai == 1 || !tracked.contains(av))
                                        && !dw.watch_funcs.is_empty()
                                    {
                                        continue;
                                    }
                                }
                                if !stored_into_container
                                    && !callee_hit
                                    && !this_hit
                                    && self.arkui.lazy_create_at(iid).is_some()
                                    && args
                                        .iter()
                                        .enumerate()
                                        .all(|(ai, av)| ai <= 1 || !tracked.contains(av))
                                {
                                    continue;
                                }
                                if !stored_into_container
                                    && !callee_hit
                                    && !this_hit
                                    && self.arkui.is_animate_to_call(iid)
                                    && args.len() >= 2
                                    && args[2..].iter().all(|av| !tracked.contains(av))
                                {
                                    let only_param = !tracked.contains(&args[1]);
                                    let only_cb = !tracked.contains(&args[0])
                                        && matches!(
                                            site_inst.op,
                                            Op::DefineFunc { .. } | Op::AllocClosure { .. }
                                        )
                                        && self.arkui.animate_to_callbacks(iid).is_some_and(
                                            |cbs| {
                                                !cbs.is_empty()
                                                    && cbs.iter().all(|&cf| {
                                                        self.module.func(cf).is_some_and(|cfd| {
                                                            match param_binding(self.module, cf) {
                                                                ParamBinding::Precise {
                                                                    this_slot,
                                                                    formal_base,
                                                                } => {
                                                                    formal_base == 0
                                                                        || this_slot == Some(0)
                                                                        || cfd.params.first().is_none_or(
                                                                            |&p0| {
                                                                                !cfd.blocks.iter().any(|&b| {
                                                                                    self.module
                                                                                        .block(b)
                                                                                        .is_some_and(|bb| {
                                                                                            bb.insts.iter().any(|&ri| {
                                                                                                self.module
                                                                                                    .inst(ri)
                                                                                                    .is_some_and(|ins| {
                                                                                                        ins.op
                                                                                                            .has_operand(p0)
                                                                                                    })
                                                                                            })
                                                                                        })
                                                                                })
                                                                            },
                                                                        )
                                                                }
                                                                ParamBinding::OverApproxAll => {
                                                                    false
                                                                }
                                                            }
                                                        })
                                                    })
                                            },
                                        );
                                    if only_param || only_cb {
                                        continue;
                                    }
                                }
                                if self.call_has_body_callee(iid)
                                    || self.gap_edges.contains_key(&iid)
                                {
                                    return LocalSiteEscape::Escapes;
                                }
                                let SiteClass::Summary { name, .. } =
                                    self.compute_class(iid, true).0
                                else {
                                    return LocalSiteEscape::Escapes;
                                };
                                if callee_hit {
                                    let benign_method_load = this_hit
                                        && self
                                            .module
                                            .value(crate::names::peel_movs_fast(
                                                self.module,
                                                *callee,
                                            ))
                                            .and_then(|v| match v.def {
                                                ValueDef::Inst(liid) => self.module.inst(liid),
                                                _ => None,
                                            })
                                            .is_some_and(|linst| {
                                                matches!(
                                                    &linst.op,
                                                    Op::LoadProp { object, name: mname }
                                                        if this.or(base_opt).is_some_and(|tv| {
                                                            crate::names::peel_movs_fast(
                                                                self.module,
                                                                tv,
                                                            ) == crate::names::peel_movs_fast(
                                                                self.module,
                                                                *object,
                                                            )
                                                        }) && !func_or_lit_defines_prop(
                                                            self.module,
                                                            fd,
                                                            *mname,
                                                        )
                                                )
                                            });
                                    if !benign_method_load {
                                        return LocalSiteEscape::Escapes;
                                    }
                                }
                                let Some(sum) = self.registry.peek(&name, args.len()) else {
                                    return LocalSiteEscape::Escapes;
                                };
                                if sum.callback.is_some() {
                                    return LocalSiteEscape::Escapes;
                                }
                                if Self::is_json_stringify_summary(&name)
                                    && !self.is_non_escaping_json_stringify(args, Some(site))
                                {
                                    return LocalSiteEscape::Escapes;
                                }
                                if !Self::is_primitive_or_fresh_summary(&name) {
                                    if arg_hit {
                                        let mutates_base = sum.flows.iter().any(|f| {
                                            matches!(f.to, Endpoint::Base | Endpoint::Field(_))
                                        });
                                        if mutates_base && let Some(bv) = base_opt.or(*this) {
                                            if is_owner_local_alloc(bv) {
                                                if !stored_into_container {
                                                    stored_into_container = true;
                                                    changed = true;
                                                }
                                                changed |= tracked.insert(bv);
                                            } else {
                                                return LocalSiteEscape::Escapes;
                                            }
                                        }
                                        for flow in &sum.flows {
                                            if let Endpoint::Param(pi) = flow.to
                                                && let Some(&tv) = args.get(pi as usize)
                                            {
                                                if is_owner_local_alloc(tv) {
                                                    if !stored_into_container {
                                                        stored_into_container = true;
                                                        changed = true;
                                                    }
                                                    changed |= tracked.insert(tv);
                                                } else {
                                                    return LocalSiteEscape::Escapes;
                                                }
                                            }
                                        }
                                    }
                                    let has_ret = sum.flows.iter().any(|f| {
                                        matches!(f.to, Endpoint::Return | Endpoint::ReturnField(_))
                                    });
                                    if has_ret && let Some(rv) = inst.result {
                                        if arg_hit {
                                            if !stored_into_container {
                                                stored_into_container = true;
                                                changed = true;
                                            }
                                            changed |= tracked.insert(rv);
                                        } else if this_hit
                                            && matches!(
                                                name.as_ref(),
                                                "Array.prototype.pop"
                                                    | "Array.prototype.shift"
                                                    | "Map.prototype.get"
                                                    | "Object.values"
                                                    | "Object.entries"
                                            )
                                        {
                                            if stored_into_container {
                                                changed |= tracked.insert(rv);
                                            }
                                        } else {
                                            stored_into_container = true;
                                            changed |= tracked.insert(rv);
                                        }
                                    }
                                }
                            }
                        }
                        _ => {
                            if tracked.iter().any(|&tv| inst.op.has_operand(tv)) {
                                return LocalSiteEscape::Escapes;
                            }
                        }
                    }
                }
            }
        }
        if stored_into_container {
            LocalSiteEscape::ContainerOnly
        } else {
            LocalSiteEscape::DirectOnly
        }
    }

    /// Whether a heap allocation `site` inside `owner` can escape upward to `owner`'s
    /// callers (via `Return`, `AsyncResolve`, `AsyncReject`, `Yield`, `Throw`, or
    /// mutation of a non-local container / lexical / module / global slot across
    /// `owner` and its bounded downward call cone; `#78`, `#84`).
    pub(super) fn site_escapes_upward_from_owner(&self, site: InstId) -> bool {
        if site == ESCAPED_SITE_WILDCARD_ID || self.in_path_replay {
            return true;
        }
        if escaped_wildcard_owner(site).is_some() {
            return false;
        }
        if let Some(&cached) = self.site_upward_escape_memo.borrow().get(&site) {
            return cached;
        }
        let ans = self.site_escapes_upward_from_owner_uncached(site);
        self.site_upward_escape_memo.borrow_mut().insert(site, ans);
        ans
    }

    #[inline]
    pub(super) fn is_json_stringify_summary(name: &str) -> bool {
        matches!(
            name,
            "JSON.stringify" | "@ohos.util.json.stringify" | "@kit.ArkTS.JSON.stringify"
        )
    }

    /// Whether a registered summary returns an ECMA-262 primitive value (`string`,
    /// `number`, `boolean`, `bigint`, `symbol`, or `undefined`) when invoked without
    /// `new` (`#99`). Excludes `"Object.keys"` (which returns an `Array`).
    #[inline]
    pub(super) fn is_primitive_return_summary(name: &str) -> bool {
        Self::is_json_stringify_summary(name)
            || matches!(
                name,
                "Boolean"
                    | "Number"
                    | "String"
                    | "String.raw"
                    | "BigInt"
                    | "Symbol"
                    | "isNaN"
                    | "isFinite"
                    | "Number.isNaN"
                    | "Number.isFinite"
                    | "Number.isInteger"
                    | "Number.isSafeInteger"
                    | "parseInt"
                    | "Number.parseInt"
                    | "parseFloat"
                    | "Number.parseFloat"
                    | "Date.now"
                    | "RegExp.prototype.test"
                    | "Array.prototype.join"
                    | "Array.prototype.toString"
                    | "Array.prototype.indexOf"
                    | "Array.prototype.lastIndexOf"
                    | "Array.prototype.includes"
                    | "Array.isArray"
                    | "Object.is"
                    | "Object.hasOwn"
                    | "Object.prototype.toString"
                    | "String.prototype.charCodeAt"
                    | "String.prototype.codePointAt"
                    | "String.prototype.repeat"
                    | "String.prototype.slice"
                    | "String.prototype.substring"
                    | "String.prototype.substr"
                    | "String.prototype.trim"
                    | "String.prototype.trimStart"
                    | "String.prototype.trimEnd"
                    | "String.prototype.toLowerCase"
                    | "String.prototype.toUpperCase"
                    | "String.prototype.concat"
                    | "String.prototype.replace"
                    | "String.prototype.replaceAll"
                    | "String.prototype.padStart"
                    | "String.prototype.padEnd"
                    | "String.prototype.charAt"
                    | "String.prototype.indexOf"
                    | "String.prototype.lastIndexOf"
                    | "String.prototype.includes"
                    | "String.prototype.startsWith"
                    | "String.prototype.endsWith"
                    | "String.prototype.toString"
                    | "String.prototype.valueOf"
                    | "encodeURI"
                    | "encodeURIComponent"
                    | "decodeURI"
                    | "decodeURIComponent"
            )
    }

    /// Whether a registered summary returns only a primitive or fresh key-array
    /// value without retaining or returning object references from its operands.
    #[inline]
    pub(super) fn is_primitive_or_fresh_summary(name: &str) -> bool {
        Self::is_primitive_return_summary(name) || name == "Object.keys"
    }

    /// Ensure `self.to_json_hazard` (`(to_json_sites, object_proto_has_to_json)`) is populated.
    pub(super) fn ensure_to_json_hazard_sites(&self) {
        if self.to_json_hazard.borrow().is_some() {
            return;
        }
        let tj_opt = (0..self.module.sym.len())
            .map(|i| Sym::new(i as u32))
            .find(|&s| self.module.sym.resolve(s) == Some("toJSON"));
        let Some(tj_sym) = tj_opt else {
            *self.to_json_hazard.borrow_mut() = Some((HashSet::new(), false));
            return;
        };
        let mut tj_sites: HashSet<InstId> = HashSet::new();
        let mut tj_ctors: HashSet<FuncId> = HashSet::new();
        let mut obj_proto_tj = false;

        let is_object_proto = |val: ValueId| -> bool {
            let pv = crate::names::peel_movs_fast(self.module, val);
            let Some(ValueDef::Inst(liid)) = self.module.value(pv).map(|v| v.def) else {
                return false;
            };
            let Some(Op::LoadProp { object, name }) = self.module.inst(liid).map(|i| &i.op) else {
                return false;
            };
            if self.module.sym.resolve(*name) != Some("prototype") {
                return false;
            }
            let po = crate::names::peel_movs_fast(self.module, *object);
            let Some(ValueDef::Inst(oiid)) = self.module.value(po).map(|v| v.def) else {
                return false;
            };
            match self.module.inst(oiid).map(|i| &i.op) {
                Some(Op::TryGetGlobal { name: gname, .. }) => {
                    self.module.sym.resolve(*gname) == Some("Object")
                }
                Some(Op::LoadProp {
                    object: go,
                    name: gname,
                }) => {
                    is_global_object(self.module, *go)
                        && self.module.sym.resolve(*gname) == Some("Object")
                }
                _ => false,
            }
        };

        for (raw_idx, inst) in self.module.insts.iter().enumerate() {
            let iid = InstId::new(raw_idx as u32);
            match &inst.op {
                Op::DefineClass(cls) | Op::DefineSendableClass(cls) => {
                    let mut cstack = vec![cls.members];
                    let mut cseen = Vec::new();
                    while let Some(cid) = cstack.pop() {
                        if cseen.contains(&cid) || cseen.len() >= 32 {
                            continue;
                        }
                        cseen.push(cid);
                        match self.module.consts.get(cid) {
                            Some(Const::LiteralBufferRef(inner)) => cstack.push(*inner),
                            Some(Const::ArrayLiteral(items))
                                if items.iter().any(|&ic| {
                                    self.module.consts.get(ic) == Some(&Const::String(tj_sym))
                                }) =>
                            {
                                tj_ctors.insert(cls.ctor);
                                tj_sites.insert(iid);
                            }
                            Some(Const::ObjectLiteral { keys, .. })
                                if keys.iter().any(|&kc| {
                                    self.module.consts.get(kc) == Some(&Const::String(tj_sym))
                                }) =>
                            {
                                tj_ctors.insert(cls.ctor);
                                tj_sites.insert(iid);
                            }
                            _ => {}
                        }
                    }
                }
                Op::AllocObject { shape } => {
                    let mut cstack = vec![*shape];
                    let mut cseen = Vec::new();
                    while let Some(cid) = cstack.pop() {
                        if cseen.contains(&cid) || cseen.len() >= 32 {
                            continue;
                        }
                        cseen.push(cid);
                        match self.module.consts.get(cid) {
                            Some(Const::LiteralBufferRef(inner)) => cstack.push(*inner),
                            Some(Const::ObjectLiteral { keys, .. })
                                if keys.iter().any(|&kc| {
                                    self.module.consts.get(kc) == Some(&Const::String(tj_sym))
                                }) =>
                            {
                                tj_sites.insert(iid);
                            }
                            _ => {}
                        }
                    }
                }
                Op::StoreProp { object, name, .. }
                | Op::StoreOwnPropName { object, name, .. }
                | Op::DefineMethod { object, name, .. }
                    if *name == tj_sym =>
                {
                    if is_object_proto(*object) {
                        obj_proto_tj = true;
                    }
                    let known = self.oracle.borrow().known_sites_at(*object, iid);
                    for s in known.iter() {
                        tj_sites.insert(s);
                    }
                }
                Op::StorePropDyn { object, key, .. } | Op::StoreOwnPropDyn { object, key, .. } => {
                    let fk = self.classify_dyn_prop_key_precise(*key);
                    if matches!(fk, FieldKey::Named(s) if s == tj_sym)
                        || matches!(fk, FieldKey::AnyDynamic)
                    {
                        if is_object_proto(*object) {
                            obj_proto_tj = true;
                        }
                        if matches!(fk, FieldKey::Named(s) if s == tj_sym) {
                            let known = self.oracle.borrow().known_sites_at(*object, iid);
                            for s in known.iter() {
                                tj_sites.insert(s);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        if !tj_ctors.is_empty() {
            for (raw_idx, inst) in self.module.insts.iter().enumerate() {
                let iid = InstId::new(raw_idx as u32);
                if matches!(
                    inst.op,
                    Op::Call {
                        kind: CallKind::New | CallKind::NewSpread,
                        ..
                    }
                ) {
                    let callees = self.callgraph.callees_of_call_at(iid);
                    if callees.is_empty() || callees.iter().any(|f| tj_ctors.contains(f)) {
                        tj_sites.insert(iid);
                    }
                }
            }
        }
        *self.to_json_hazard.borrow_mut() = Some((tj_sites, obj_proto_tj));
    }

    pub(super) fn is_non_escaping_json_stringify(
        &self,
        args: &[ValueId],
        tracked_site: Option<InstId>,
    ) -> bool {
        if args
            .get(1)
            .is_some_and(|&rv| !crate::gap::definitely_not_callable(self.module, rv))
        {
            return false;
        }
        self.ensure_to_json_hazard_sites();
        let borrow = self.to_json_hazard.borrow();
        let Some((tj_sites, obj_proto_tj)) = borrow.as_ref() else {
            return false;
        };
        if *obj_proto_tj {
            return false;
        }
        tracked_site.is_none_or(|s| !tj_sites.contains(&s))
    }

    pub(super) fn site_escapes_upward_from_owner_uncached(&self, site: InstId) -> bool {
        const MAX_CALL_DEPTH: u8 = 5;
        const MAX_VISITED_FUNCS: usize = 64;

        if self.classify_local_site_escape(site) != LocalSiteEscape::Escapes {
            return false;
        }
        let Some(site_inst) = self.module.inst(site) else {
            return true;
        };
        let is_new_call = matches!(
            site_inst.op,
            Op::Call {
                kind: CallKind::New | CallKind::NewSpread,
                ..
            }
        );
        if !is_new_call
            && !matches!(
                site_inst.op,
                Op::AllocObject { .. }
                    | Op::AllocArray { .. }
                    | Op::AllocRegExp { .. }
                    | Op::CreateObjectWithExcludedKeys { .. }
                    | Op::CopyRestArgs { .. }
                    | Op::GetUnmappedArgs
            )
        {
            return true;
        }
        let Some(res_v) = site_inst.result else {
            return true;
        };
        let Some(owner) = self.links.inst_func(self.module, site) else {
            return true;
        };
        if Some(owner) == self.harness.fid || self.is_func_main_0_site(site) {
            return true;
        }

        self.ensure_closed_dispatch();

        let is_local_alloc_in = |fid: FuncId, v: ValueId| -> bool {
            let pv = crate::names::peel_movs_fast(self.module, v);
            let Some(ValueDef::Inst(diid)) = self.module.value(pv).map(|val| val.def) else {
                return false;
            };
            self.links.inst_func(self.module, diid) == Some(fid)
                && matches!(
                    self.module.inst(diid).map(|i| &i.op),
                    Some(
                        Op::AllocObject { .. }
                            | Op::AllocArray { .. }
                            | Op::CreateObjectWithExcludedKeys { .. }
                            | Op::CopyRestArgs { .. }
                            | Op::GetUnmappedArgs
                    )
                )
        };
        let is_ext_result_unused = |fd: &erek_ir::FunctionData, rv: ValueId| -> bool {
            let mut await_vals: Vec<ValueId> = Vec::new();
            for &ub in &fd.blocks {
                let Some(ubb) = self.module.block(ub) else {
                    continue;
                };
                for &ui in &ubb.insts {
                    let Some(uinst) = self.module.inst(ui) else {
                        continue;
                    };
                    if !uinst.op.has_operand(rv) {
                        continue;
                    }
                    match &uinst.op {
                        Op::Await { value } | Op::AwaitUncaught { value, .. } if *value == rv => {
                            await_vals.push(rv);
                            if let Some(ar) = uinst.result {
                                await_vals.push(ar);
                            }
                        }
                        Op::SuspendGenerator { value, .. } if *value == rv => {
                            await_vals.push(rv);
                        }
                        _ => return false,
                    }
                }
            }
            if await_vals.is_empty() {
                return true;
            }
            let mut any_paired = false;
            for &ub in &fd.blocks {
                let Some(ubb) = self.module.block(ub) else {
                    continue;
                };
                for &ui in &ubb.insts {
                    let Some(uinst) = self.module.inst(ui) else {
                        continue;
                    };
                    if let Op::SuspendGenerator { value, .. } = &uinst.op
                        && await_vals.contains(value)
                        && uinst.result.is_some()
                    {
                        return false;
                    }
                    if matches!(uinst.op, Op::ResumeGenerator { .. }) {
                        let avs = self.coroutine_idx.awaited_values(ui);
                        if avs.iter().any(|av| await_vals.contains(av)) {
                            any_paired = true;
                            if !self.is_truly_unused_await_resume(ui) {
                                return false;
                            }
                        }
                    }
                }
            }
            any_paired
        };

        let mut tracked_by_func: HashMap<FuncId, HashSet<ValueId>> = HashMap::new();
        let mut depth_by_func: HashMap<FuncId, u8> = HashMap::new();
        let mut func_queue: VecDeque<FuncId> = VecDeque::new();
        let mut callee_returns_tracked: HashSet<FuncId> = HashSet::new();
        let mut call_edges_seen: Vec<(FuncId, InstId, FuncId)> = Vec::new();
        let mut tracked_lex_slots: HashSet<(InstId, u16)> = HashSet::new();
        let mut lex_spawned_funcs: HashSet<FuncId> = HashSet::new();
        let mut stored_in_container = false;

        tracked_by_func.insert(owner, HashSet::from([res_v]));
        depth_by_func.insert(owner, 0);
        func_queue.push_back(owner);

        if is_new_call {
            if matches!(
                site_inst.op,
                Op::Call {
                    kind: CallKind::NewSpread,
                    ..
                }
            ) || self.call_resolution_incomplete(site)
                || !self.call_has_body_callee(site)
                || self.gap_edges.contains_key(&site)
                || self.source_cb_edges.contains_key(&site)
            {
                return true;
            }
            let Op::Call { args, .. } = &site_inst.op else {
                return true;
            };
            for &ctor_fid in self.callgraph.callees_of_call_at(site) {
                if ctor_fid == owner || Some(ctor_fid) == self.harness.fid {
                    return true;
                }
                let ParamBinding::Precise {
                    this_slot: Some(ts),
                    formal_base,
                } = param_binding(self.module, ctor_fid)
                else {
                    return true;
                };
                let Some(ctor_fd) = self.module.func(ctor_fid) else {
                    return true;
                };
                if self.variadic_ops.contains_key(&ctor_fid)
                    && args.len() > ctor_fd.params.len().saturating_sub(formal_base)
                {
                    return true;
                }
                let Some(&tp) = ctor_fd.params.get(ts) else {
                    return true;
                };
                let set = tracked_by_func.entry(ctor_fid).or_default();
                if set.insert(tp) {
                    depth_by_func.entry(ctor_fid).or_insert(1);
                    if !func_queue.contains(&ctor_fid) {
                        func_queue.push_back(ctor_fid);
                    }
                }
            }
        }

        while let Some(cur_fid) = func_queue.pop_front() {
            let cur_depth = depth_by_func.get(&cur_fid).copied().unwrap_or(0);
            let Some(fd) = self.module.func(cur_fid) else {
                return true;
            };
            let mut local_changed = true;
            while local_changed {
                local_changed = false;
                for &b in &fd.blocks {
                    let Some(bb) = self.module.block(b) else {
                        continue;
                    };
                    for &iid in &bb.insts {
                        if iid == site {
                            continue;
                        }
                        let Some(inst) = self.module.inst(iid) else {
                            continue;
                        };
                        match &inst.op {
                            Op::Mov { src }
                            | Op::AllocClosure { func: src }
                            | Op::Await { value: src }
                            | Op::AwaitUncaught { value: src, .. } => {
                                let has_src = tracked_by_func
                                    .get(&cur_fid)
                                    .is_some_and(|s| s.contains(src));
                                if has_src
                                    && let Some(r) = inst.result
                                    && let Some(s) = tracked_by_func.get_mut(&cur_fid)
                                {
                                    local_changed |= s.insert(r);
                                }
                            }
                            Op::CreateObjectWithExcludedKeys { obj: src, .. } => {
                                if stored_in_container
                                    && let Some(r) = inst.result
                                    && tracked_by_func
                                        .get(&cur_fid)
                                        .is_some_and(|s| s.contains(src))
                                    && let Some(s) = tracked_by_func.get_mut(&cur_fid)
                                {
                                    local_changed |= s.insert(r);
                                }
                            }
                            Op::PutLexVar {
                                env,
                                level,
                                slot,
                                value,
                                kind,
                            } => {
                                let val_hit = tracked_by_func
                                    .get(&cur_fid)
                                    .is_some_and(|s| s.contains(value));
                                if val_hit {
                                    if env.as_value().is_some()
                                        || *level != 0
                                        || *kind == LexEnvKind::Patch
                                    {
                                        return true;
                                    }
                                    let env_sites = self.static_lex_env.explicit_sites_at(iid);
                                    if env_sites.is_empty() {
                                        return true;
                                    }
                                    let mut nested_readers: Vec<(FuncId, ValueId)> = Vec::new();
                                    let mut local_reads: Vec<ValueId> = Vec::new();
                                    {
                                        let cd_borrow = self.closed_dispatch.borrow();
                                        let Some(cd_idx) = cd_borrow.as_ref() else {
                                            return true;
                                        };
                                        for &es in env_sites {
                                            if self.links.inst_func(self.module, es)
                                                != Some(cur_fid)
                                                || cd_idx.unsealed_lex_env_sites().contains(&es)
                                                || self.explicit_lex_env.is_site_non_lex_escaped(es)
                                                || self.explicit_lex_env.uses_value_env_site(es)
                                            {
                                                return true;
                                            }
                                            if tracked_lex_slots.insert((es, *slot)) {
                                                for &(rf, rv) in
                                                    cd_idx.lex_explicit_readers(es, *slot)
                                                {
                                                    if rf == cur_fid {
                                                        local_reads.push(rv);
                                                    } else {
                                                        nested_readers.push((rf, rv));
                                                    }
                                                }
                                            }
                                        }
                                    }
                                    if !local_reads.is_empty()
                                        && let Some(s) = tracked_by_func.get_mut(&cur_fid)
                                    {
                                        for rv in local_reads {
                                            local_changed |= s.insert(rv);
                                        }
                                    }
                                    for (rf, rv) in nested_readers {
                                        if rf == owner
                                            || Some(rf) == self.harness.fid
                                            || cur_depth >= MAX_CALL_DEPTH
                                            || callee_returns_tracked.contains(&rf)
                                        {
                                            return true;
                                        }
                                        if tracked_by_func.len() >= MAX_VISITED_FUNCS
                                            && !tracked_by_func.contains_key(&rf)
                                        {
                                            return true;
                                        }
                                        lex_spawned_funcs.insert(rf);
                                        // Mark closure values for `rf` in `cur_fid` as carrying `site`.
                                        for &cb_b in &fd.blocks {
                                            if let Some(cb_bb) = self.module.block(cb_b) {
                                                for &cb_i in &cb_bb.insts {
                                                    if let Some(cb_inst) = self.module.inst(cb_i)
                                                        && let Some(cb_res) = cb_inst.result
                                                    {
                                                        let matches_rf = match &cb_inst.op {
                                                            Op::DefineFunc { body, .. } => {
                                                                *body == rf
                                                            }
                                                            Op::LoadConst(cid) => matches!(
                                                                self.module.consts.get(*cid),
                                                                Some(Const::MethodRef {
                                                                    func,
                                                                    ..
                                                                }) if *func == rf
                                                            ),
                                                            _ => false,
                                                        };
                                                        if matches_rf
                                                            && let Some(s) =
                                                                tracked_by_func.get_mut(&cur_fid)
                                                        {
                                                            stored_in_container = true;
                                                            local_changed |= s.insert(cb_res);
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                        let rset = tracked_by_func.entry(rf).or_default();
                                        if rset.insert(rv) {
                                            depth_by_func.entry(rf).or_insert(cur_depth + 1);
                                            if !func_queue.contains(&rf) {
                                                func_queue.push_back(rf);
                                            }
                                        }
                                    }
                                }
                            }
                            Op::GetLexVar { .. }
                            | Op::GetEnv { .. }
                            | Op::NewLexEnv { .. }
                            | Op::NewLexEnvWithName { .. }
                            | Op::PopLexEnv => {}
                            Op::ResumeGenerator { genobj } => {
                                if let Some(r) = inst.result {
                                    let avs = self.coroutine_idx.awaited_values(iid);
                                    let inc = self.coroutine_idx.is_pairing_incomplete(iid);
                                    let any_hit = tracked_by_func.get(&cur_fid).is_some_and(|s| {
                                        avs.iter().any(|av| s.contains(av))
                                            || (inc
                                                && (s.contains(genobj)
                                                    || self
                                                        .incomplete_coro_suspend_vals(cur_fid)
                                                        .iter()
                                                        .any(|av| s.contains(av))))
                                    });
                                    if any_hit && let Some(s) = tracked_by_func.get_mut(&cur_fid) {
                                        local_changed |= s.insert(r);
                                    }
                                }
                            }
                            Op::SuspendGenerator { genobj, value } => {
                                let g = crate::names::peel_movs_fast(self.module, *genobj);
                                let is_async_enter = matches!(
                                    self.module.value(g).map(|v| v.def),
                                    Some(ValueDef::Inst(gi))
                                        if matches!(
                                            self.module.inst(gi).map(|i| &i.op),
                                            Some(Op::AsyncFunctionEnter)
                                        )
                                );
                                if !is_async_enter
                                    && tracked_by_func
                                        .get(&cur_fid)
                                        .is_some_and(|s| s.contains(value))
                                {
                                    return true;
                                }
                            }
                            Op::Phi { entries } => {
                                let any_hit = tracked_by_func.get(&cur_fid).is_some_and(|s| {
                                    entries.iter().any(|(_, inc)| s.contains(inc))
                                });
                                if any_hit
                                    && let Some(r) = inst.result
                                    && let Some(s) = tracked_by_func.get_mut(&cur_fid)
                                {
                                    local_changed |= s.insert(r);
                                }
                            }
                            Op::CopyDataProps { dst, src } | Op::ArraySpread { dst, src, .. } => {
                                if stored_in_container
                                    && tracked_by_func
                                        .get(&cur_fid)
                                        .is_some_and(|s| s.contains(src))
                                {
                                    if is_local_alloc_in(cur_fid, *dst) {
                                        if let Some(s) = tracked_by_func.get_mut(&cur_fid) {
                                            local_changed |= s.insert(*dst);
                                        }
                                    } else {
                                        return true;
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
                            }
                            | Op::DefineMethod {
                                object,
                                func: value,
                                ..
                            } => {
                                let val_hit = tracked_by_func
                                    .get(&cur_fid)
                                    .is_some_and(|s| s.contains(value));
                                if val_hit {
                                    if is_local_alloc_in(cur_fid, *object) {
                                        if !stored_in_container {
                                            stored_in_container = true;
                                            local_changed = true;
                                        }
                                        if let Some(s) = tracked_by_func.get_mut(&cur_fid) {
                                            local_changed |= s.insert(*object);
                                        }
                                    } else {
                                        return true;
                                    }
                                }
                            }
                            Op::LoadProp { object, .. }
                            | Op::LoadPropIdx { object, .. }
                            | Op::LoadPropDyn { object, .. }
                            | Op::LoadPrivate { obj: object, .. }
                            | Op::LoadSuper {
                                this_value: object, ..
                            }
                            | Op::GetIterator { obj: object }
                            | Op::GetAsyncIterator { obj: object }
                            | Op::IteratorNext { iterator: object } => {
                                if stored_in_container
                                    && let Some(r) = inst.result
                                    && tracked_by_func
                                        .get(&cur_fid)
                                        .is_some_and(|s| s.contains(object))
                                    && let Some(s) = tracked_by_func.get_mut(&cur_fid)
                                {
                                    local_changed |= s.insert(r);
                                }
                            }
                            Op::IteratorReturn { iterator } => {
                                let iter_hit = tracked_by_func
                                    .get(&cur_fid)
                                    .is_some_and(|s| s.contains(iterator));
                                if iter_hit {
                                    let p_iter =
                                        crate::names::peel_movs_fast(self.module, *iterator);
                                    let is_local_arr_iter = match self
                                        .module
                                        .value(p_iter)
                                        .map(|v| v.def)
                                    {
                                        Some(ValueDef::Inst(gi)) => {
                                            match self.module.inst(gi).map(|i| &i.op) {
                                                Some(Op::GetIterator { obj }) => {
                                                    let po = crate::names::peel_movs_fast(
                                                        self.module,
                                                        *obj,
                                                    );
                                                    matches!(
                                                        self.module.value(po).map(|v| v.def),
                                                        Some(ValueDef::Inst(ai))
                                                            if self.links.inst_func(self.module, ai)
                                                                == Some(cur_fid)
                                                                && matches!(
                                                                    self.module.inst(ai).map(|i| &i.op),
                                                                    Some(
                                                                        Op::AllocArray { .. }
                                                                            | Op::CopyRestArgs { .. }
                                                                            | Op::GetUnmappedArgs
                                                                    )
                                                                )
                                                    )
                                                }
                                                _ => false,
                                            }
                                        }
                                        _ => false,
                                    };
                                    if !is_local_arr_iter {
                                        return true;
                                    }
                                }
                            }
                            Op::Compare { .. }
                            | Op::UnaryOp { .. }
                            | Op::BinaryOp { .. }
                            | Op::TestProp { .. }
                            | Op::DeleteProp { .. }
                            | Op::GetPropIterator { .. }
                            | Op::NextPropName { .. }
                            | Op::CondBranch { .. }
                            | Op::Branch { .. }
                            | Op::Switch(_)
                            | Op::ThrowUndefinedIfHole { .. }
                            | Op::ThrowUndefinedIfHoleWithName { .. }
                            | Op::ThrowIfNotObject { .. }
                            | Op::ThrowConstAssignment { .. } => {}
                            Op::Return { value: Some(v) } | Op::AsyncResolve { value: v, .. } => {
                                let hit =
                                    tracked_by_func.get(&cur_fid).is_some_and(|s| s.contains(v));
                                if hit {
                                    if cur_fid == owner || lex_spawned_funcs.contains(&cur_fid) {
                                        return true;
                                    }
                                    if callee_returns_tracked.insert(cur_fid) {
                                        for &(caller_f, call_i, sub_f) in &call_edges_seen {
                                            if sub_f == cur_fid
                                                && let Some(rv) = self
                                                    .module
                                                    .inst(call_i)
                                                    .and_then(|ci| ci.result)
                                                && let Some(cs) = tracked_by_func.get_mut(&caller_f)
                                                && cs.insert(rv)
                                            {
                                                stored_in_container = true;
                                                if !func_queue.contains(&caller_f) {
                                                    func_queue.push_back(caller_f);
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            Op::Return { value: None } => {}
                            Op::AsyncReject { value: v, .. }
                            | Op::Throw { value: v }
                            | Op::AsyncGeneratorResolve { value: v, .. }
                            | Op::AsyncGeneratorReject { value: v, .. } => {
                                if tracked_by_func.get(&cur_fid).is_some_and(|s| s.contains(v)) {
                                    return true;
                                }
                            }
                            Op::Call {
                                callee,
                                this,
                                args,
                                kind,
                            } => {
                                let base_opt = call_base_value(self.module, inst);
                                let (raw_callee_hit, this_hit, arg_hit) = {
                                    let Some(ts) = tracked_by_func.get(&cur_fid) else {
                                        continue;
                                    };
                                    (
                                        ts.contains(callee),
                                        this.is_some_and(|t| ts.contains(&t))
                                            || base_opt.is_some_and(|bv| ts.contains(&bv)),
                                        args.iter().any(|a| ts.contains(a)),
                                    )
                                };
                                if !(raw_callee_hit || this_hit || arg_hit) {
                                    continue;
                                }
                                if !stored_in_container
                                    && !raw_callee_hit
                                    && !this_hit
                                    && cur_fid == owner
                                    && args.len() == 1
                                    && matches!(
                                        kind,
                                        CallKind::Apply
                                            | CallKind::NewSpread
                                            | CallKind::SuperSpread
                                    )
                                    && matches!(
                                        site_inst.op,
                                        Op::AllocArray { .. }
                                            | Op::CopyRestArgs { .. }
                                            | Op::GetUnmappedArgs
                                    )
                                {
                                    continue;
                                }
                                if self.source_cb_edges.contains_key(&iid) {
                                    return true;
                                }
                                let site_cls = self.compute_class(iid, true).0;
                                let benign_method_callee = raw_callee_hit
                                    && this_hit
                                    && self
                                        .module
                                        .value(crate::names::peel_movs_fast(self.module, *callee))
                                        .and_then(|v| match v.def {
                                            ValueDef::Inst(liid) => self.module.inst(liid),
                                            _ => None,
                                        })
                                        .is_some_and(|linst| match &linst.op {
                                            Op::LoadProp {
                                                object,
                                                name: mname,
                                            } => {
                                                this.or(base_opt).is_some_and(|tv| {
                                                    crate::names::peel_movs_fast(self.module, tv)
                                                        == crate::names::peel_movs_fast(
                                                            self.module,
                                                            *object,
                                                        )
                                                }) && (self.arkui.is_non_escaping_view_call(iid)
                                                    || (matches!(
                                                        site_cls,
                                                        SiteClass::Summary { .. }
                                                    ) && !func_or_lit_defines_prop(
                                                        self.module,
                                                        fd,
                                                        *mname,
                                                    ))
                                                    || (self.call_has_body_callee(iid)
                                                        && !self.call_resolution_incomplete(iid)))
                                            }
                                            Op::LoadSuper {
                                                this_value: object, ..
                                            } => {
                                                this.or(base_opt).is_some_and(|tv| {
                                                    crate::names::peel_movs_fast(self.module, tv)
                                                        == crate::names::peel_movs_fast(
                                                            self.module,
                                                            *object,
                                                        )
                                                }) && (self.arkui.is_non_escaping_view_call(iid)
                                                    || (self.call_has_body_callee(iid)
                                                        && !self.call_resolution_incomplete(iid)))
                                            }
                                            _ => false,
                                        });
                                let callee_hit = raw_callee_hit && !benign_method_callee;
                                if callee_hit {
                                    return true;
                                }
                                if self.arkui.is_bookkeeping_noop_call(iid)
                                    || self.arkui.is_view_create_call(iid)
                                {
                                    continue;
                                }
                                if let Some(ps) = self.arkui.param_sync_call(iid) {
                                    let val_tracked = tracked_by_func
                                        .get(&cur_fid)
                                        .is_some_and(|s| s.contains(&ps.val));
                                    if val_tracked {
                                        if is_local_alloc_in(cur_fid, ps.recv_this) {
                                            stored_in_container = true;
                                            if let Some(s) = tracked_by_func.get_mut(&cur_fid) {
                                                local_changed |= s.insert(ps.recv_this);
                                            }
                                        } else {
                                            return true;
                                        }
                                    }
                                    continue;
                                }
                                if let Some(rc) = self.arkui.render_closure_at(iid) {
                                    let cb_idx = match rc.kind {
                                        super::arkui_view::RenderClosureKind::ObserveComponent => 0,
                                        super::arkui_view::RenderClosureKind::IfElseBranch => 1,
                                    };
                                    let cb_hit = args.get(cb_idx).is_some_and(|av| {
                                        tracked_by_func
                                            .get(&cur_fid)
                                            .is_some_and(|s| s.contains(av))
                                    });
                                    let extra_hit = args.iter().enumerate().any(|(ai, av)| {
                                        ai > 1
                                            && tracked_by_func
                                                .get(&cur_fid)
                                                .is_some_and(|s| s.contains(av))
                                    });
                                    if extra_hit
                                        || (cb_hit
                                            && (stored_in_container || rc.cb_funcs.is_empty()))
                                    {
                                        return true;
                                    }
                                    continue;
                                }
                                if let Some(fe) = self.arkui.foreach_update_at(iid) {
                                    let gen_hit = args.iter().enumerate().any(|(ai, av)| {
                                        (ai == 2 || ai == 3)
                                            && tracked_by_func
                                                .get(&cur_fid)
                                                .is_some_and(|s| s.contains(av))
                                    });
                                    let extra_hit = args.iter().enumerate().any(|(ai, av)| {
                                        ai >= 4
                                            && tracked_by_func
                                                .get(&cur_fid)
                                                .is_some_and(|s| s.contains(av))
                                    });
                                    if extra_hit
                                        || (gen_hit
                                            && (stored_in_container || fe.gen_funcs.is_empty()))
                                    {
                                        return true;
                                    }
                                    let arr_tracked = tracked_by_func
                                        .get(&cur_fid)
                                        .is_some_and(|s| s.contains(&fe.arr));
                                    if arr_tracked && stored_in_container {
                                        if cur_depth >= MAX_CALL_DEPTH || fe.gen_funcs.is_empty() {
                                            return true;
                                        }
                                        for &gf in &fe.gen_funcs {
                                            if gf == owner || Some(gf) == self.harness.fid {
                                                return true;
                                            }
                                            if tracked_by_func.len() >= MAX_VISITED_FUNCS
                                                && !tracked_by_func.contains_key(&gf)
                                            {
                                                return true;
                                            }
                                            let ParamBinding::Precise { formal_base, .. } =
                                                param_binding(self.module, gf)
                                            else {
                                                return true;
                                            };
                                            let Some(gfd) = self.module.func(gf) else {
                                                return true;
                                            };
                                            if let Some(vops) = self.variadic_ops.get(&gf)
                                                && vops
                                                    .iter()
                                                    .any(|&(_, ms)| ms.is_none_or(|s| s == 0))
                                            {
                                                return true;
                                            }
                                            if let Some(&p0) = gfd.params.get(formal_base) {
                                                let sub_set =
                                                    tracked_by_func.entry(gf).or_default();
                                                if sub_set.insert(p0) {
                                                    depth_by_func
                                                        .entry(gf)
                                                        .or_insert(cur_depth + 1);
                                                    if !func_queue.contains(&gf) {
                                                        func_queue.push_back(gf);
                                                    }
                                                }
                                            }
                                        }
                                    }
                                    continue;
                                }
                                if let Some(dw) = self.arkui.declare_watch_at(iid) {
                                    let extra_hit = args.iter().enumerate().any(|(ai, av)| {
                                        ai >= 2
                                            && tracked_by_func
                                                .get(&cur_fid)
                                                .is_some_and(|s| s.contains(av))
                                    });
                                    let cb_hit = args.get(1).is_some_and(|av| {
                                        tracked_by_func
                                            .get(&cur_fid)
                                            .is_some_and(|s| s.contains(av))
                                    });
                                    let cb_is_this_method = cb_hit
                                        && args.get(1).is_some_and(|&av| {
                                            let pv =
                                                crate::names::peel_movs_fast(self.module, av);
                                            matches!(
                                                self.module.value(pv).and_then(|v| match v.def {
                                                    ValueDef::Inst(li) => self.module.inst(li),
                                                    _ => None,
                                                }),
                                                Some(erek_ir::Inst {
                                                    op: Op::LoadProp { object, .. },
                                                    ..
                                                }) if crate::names::peel_movs_fast(self.module, *object)
                                                    == crate::names::peel_movs_fast(self.module, dw.recv_this)
                                            )
                                        });
                                    if extra_hit
                                        || dw.watch_funcs.is_empty()
                                        || (cb_hit && !cb_is_this_method && stored_in_container)
                                    {
                                        return true;
                                    }
                                    let prop_tracked = tracked_by_func
                                        .get(&cur_fid)
                                        .is_some_and(|s| s.contains(&dw.prop_arg));
                                    if this_hit || prop_tracked {
                                        if cur_depth >= MAX_CALL_DEPTH {
                                            return true;
                                        }
                                        for &wf in &dw.watch_funcs {
                                            if wf == owner || Some(wf) == self.harness.fid {
                                                return true;
                                            }
                                            if tracked_by_func.len() >= MAX_VISITED_FUNCS
                                                && !tracked_by_func.contains_key(&wf)
                                            {
                                                return true;
                                            }
                                            let ParamBinding::Precise {
                                                this_slot,
                                                formal_base,
                                            } = param_binding(self.module, wf)
                                            else {
                                                return true;
                                            };
                                            let Some(wfd) = self.module.func(wf) else {
                                                return true;
                                            };
                                            if prop_tracked
                                                && let Some(vops) = self.variadic_ops.get(&wf)
                                                && vops
                                                    .iter()
                                                    .any(|&(_, ms)| ms.is_none_or(|s| s == 0))
                                            {
                                                return true;
                                            }
                                            let sub_set = tracked_by_func.entry(wf).or_default();
                                            let mut added = false;
                                            if this_hit
                                                && !matches!(
                                                    wfd.kind,
                                                    erek_ir::FunctionKind::Arrow
                                                        | erek_ir::FunctionKind::AsyncArrow
                                                )
                                            {
                                                if let Some(ts) = this_slot
                                                    && let Some(&tp) = wfd.params.get(ts)
                                                {
                                                    added |= sub_set.insert(tp);
                                                } else {
                                                    return true;
                                                }
                                            }
                                            if prop_tracked
                                                && let Some(&p0) = wfd.params.get(formal_base)
                                            {
                                                added |= sub_set.insert(p0);
                                            }
                                            if added {
                                                depth_by_func.entry(wf).or_insert(cur_depth + 1);
                                                if !func_queue.contains(&wf) {
                                                    func_queue.push_back(wf);
                                                }
                                            }
                                        }
                                    }
                                    continue;
                                }
                                if let Some(lf) = self.arkui.lazy_create_at(iid) {
                                    if callee_hit || this_hit {
                                        return true;
                                    }
                                    if args.iter().enumerate().any(|(ai, av)| {
                                        ai >= 3
                                            && tracked_by_func
                                                .get(&cur_fid)
                                                .is_some_and(|s| s.contains(av))
                                    }) {
                                        return true;
                                    }
                                    let ds_tracked = tracked_by_func
                                        .get(&cur_fid)
                                        .is_some_and(|s| s.contains(&lf.data_source));
                                    if !ds_tracked {
                                        if stored_in_container {
                                            return true;
                                        }
                                        continue;
                                    }
                                    if cur_depth >= MAX_CALL_DEPTH {
                                        return true;
                                    }
                                    for &gd_fid in &lf.get_data_funcs {
                                        if gd_fid == owner || Some(gd_fid) == self.harness.fid {
                                            return true;
                                        }
                                        if tracked_by_func.len() >= MAX_VISITED_FUNCS
                                            && !tracked_by_func.contains_key(&gd_fid)
                                        {
                                            return true;
                                        }
                                        let ParamBinding::Precise {
                                            this_slot: Some(ts),
                                            ..
                                        } = param_binding(self.module, gd_fid)
                                        else {
                                            return true;
                                        };
                                        let Some(gd_fd) = self.module.func(gd_fid) else {
                                            return true;
                                        };
                                        let Some(&tp) = gd_fd.params.get(ts) else {
                                            return true;
                                        };
                                        let edge_tuple = (cur_fid, iid, gd_fid);
                                        if !call_edges_seen.contains(&edge_tuple) {
                                            call_edges_seen.push(edge_tuple);
                                        }
                                        let sub_set = tracked_by_func.entry(gd_fid).or_default();
                                        if sub_set.insert(tp) {
                                            depth_by_func.entry(gd_fid).or_insert(cur_depth + 1);
                                            if !func_queue.contains(&gd_fid) {
                                                func_queue.push_back(gd_fid);
                                            }
                                        }
                                        if callee_returns_tracked.contains(&gd_fid) {
                                            return true;
                                        }
                                    }
                                    continue;
                                }
                                if self.arkui.is_animate_to_call(iid) {
                                    if !this_hit
                                        && !stored_in_container
                                        && args.len() >= 2
                                        && args[1..].iter().all(|av| {
                                            !tracked_by_func
                                                .get(&cur_fid)
                                                .is_some_and(|s| s.contains(av))
                                        })
                                    {
                                        continue;
                                    }
                                    return true;
                                }
                                if let SiteClass::Summary { name, .. } = site_cls {
                                    let Some(sum) = self.registry.peek(&name, args.len()) else {
                                        return true;
                                    };
                                    if let Some(cb_spec) = &sum.callback {
                                        if matches!(
                                            name.as_ref(),
                                            "Promise.prototype.then"
                                                | "Array.prototype.forEach"
                                                | "Array.prototype.map"
                                                | "Array.prototype.filter"
                                        ) && args.len() == 1
                                            && !arg_hit
                                            && this_hit
                                            && cur_depth < MAX_CALL_DEPTH
                                            && let Some(gap_callees) = self.gap_edges.get(&iid)
                                            && !gap_callees.is_empty()
                                            && is_closed_local_cb_arg(
                                                self.module,
                                                args[0],
                                                gap_callees,
                                            )
                                        {
                                            for &cb_fid in gap_callees {
                                                if cb_fid == owner
                                                    || Some(cb_fid) == self.harness.fid
                                                {
                                                    return true;
                                                }
                                                if tracked_by_func.len() >= MAX_VISITED_FUNCS
                                                    && !tracked_by_func.contains_key(&cb_fid)
                                                {
                                                    return true;
                                                }
                                                let ParamBinding::Precise { formal_base, .. } =
                                                    param_binding(self.module, cb_fid)
                                                else {
                                                    return true;
                                                };
                                                let Some(cb_fd) = self.module.func(cb_fid) else {
                                                    return true;
                                                };
                                                if let Some(vops) = self.variadic_ops.get(&cb_fid)
                                                    && vops.iter().any(|&(_, min_s)| {
                                                        min_s.is_none_or(|ms| ms == 0)
                                                    })
                                                {
                                                    return true;
                                                }
                                                if cb_spec.return_to_result.is_some() {
                                                    let edge_tuple = (cur_fid, iid, cb_fid);
                                                    if !call_edges_seen.contains(&edge_tuple) {
                                                        call_edges_seen.push(edge_tuple);
                                                    }
                                                }
                                                if let Some(&p0) = cb_fd.params.get(formal_base) {
                                                    let sub_set =
                                                        tracked_by_func.entry(cb_fid).or_default();
                                                    if sub_set.insert(p0) {
                                                        depth_by_func
                                                            .entry(cb_fid)
                                                            .or_insert(cur_depth + 1);
                                                        if !func_queue.contains(&cb_fid) {
                                                            func_queue.push_back(cb_fid);
                                                        }
                                                    }
                                                }
                                                if cb_spec.return_to_result.is_some()
                                                    && callee_returns_tracked.contains(&cb_fid)
                                                    && let Some(rv) = inst.result
                                                    && let Some(cs) =
                                                        tracked_by_func.get_mut(&cur_fid)
                                                {
                                                    stored_in_container = true;
                                                    local_changed |= cs.insert(rv);
                                                }
                                            }
                                            if name.as_ref() == "Array.prototype.filter"
                                                && let Some(rv) = inst.result
                                                && let Some(cs) = tracked_by_func.get_mut(&cur_fid)
                                            {
                                                stored_in_container = true;
                                                local_changed |= cs.insert(rv);
                                            }
                                            continue;
                                        }
                                        return true;
                                    }
                                    if self.gap_edges.contains_key(&iid) {
                                        return true;
                                    }
                                    if Self::is_json_stringify_summary(&name)
                                        && !self.is_non_escaping_json_stringify(args, Some(site))
                                    {
                                        return true;
                                    }
                                    if !Self::is_primitive_or_fresh_summary(&name) {
                                        if arg_hit {
                                            let mutates_base = sum.flows.iter().any(|f| {
                                                matches!(f.to, Endpoint::Base | Endpoint::Field(_))
                                            });
                                            if mutates_base && let Some(bv) = base_opt.or(*this) {
                                                if is_local_alloc_in(cur_fid, bv) {
                                                    stored_in_container = true;
                                                    if let Some(s) =
                                                        tracked_by_func.get_mut(&cur_fid)
                                                    {
                                                        local_changed |= s.insert(bv);
                                                    }
                                                } else {
                                                    return true;
                                                }
                                            }
                                            for flow in &sum.flows {
                                                if let Endpoint::Param(pi) = flow.to
                                                    && let Some(&tv) = args.get(pi as usize)
                                                {
                                                    if is_local_alloc_in(cur_fid, tv) {
                                                        stored_in_container = true;
                                                        if let Some(s) =
                                                            tracked_by_func.get_mut(&cur_fid)
                                                        {
                                                            local_changed |= s.insert(tv);
                                                        }
                                                    } else {
                                                        return true;
                                                    }
                                                }
                                            }
                                        }
                                        let has_ret = sum.flows.iter().any(|f| {
                                            matches!(
                                                f.to,
                                                Endpoint::Return | Endpoint::ReturnField(_)
                                            )
                                        });
                                        if has_ret
                                            && let Some(rv) = inst.result
                                            && let Some(s) = tracked_by_func.get_mut(&cur_fid)
                                        {
                                            stored_in_container = true;
                                            local_changed |= s.insert(rv);
                                        }
                                    }
                                    continue;
                                }
                                if self.gap_edges.contains_key(&iid) {
                                    return true;
                                }
                                if !self.call_has_body_callee(iid) {
                                    let tracks_closure =
                                        matches!(
                                            site_inst.op,
                                            Op::AllocClosure { .. } | Op::DefineFunc { .. }
                                        ) || tracked_by_func.get(&cur_fid).is_some_and(|ts| {
                                            args.iter().any(|a| {
                                                ts.contains(a)
                                                    && (matches!(
                                                        self.module
                                                            .value(crate::names::peel_movs_fast(
                                                                self.module,
                                                                *a,
                                                            ))
                                                            .and_then(|v| match v.def {
                                                                ValueDef::Inst(di) => {
                                                                    self.module.inst(di)
                                                                }
                                                                _ => None,
                                                            })
                                                            .map(|i| &i.op),
                                                        Some(
                                                            Op::AllocClosure { .. }
                                                                | Op::DefineFunc { .. }
                                                        )
                                                    ) || self
                                                        .oracle
                                                        .borrow()
                                                        .known_sites_at(*a, iid)
                                                        .iter()
                                                        .any(|s| {
                                                            matches!(
                                                                self.module.inst(s).map(|i| &i.op),
                                                                Some(Op::AllocClosure { .. })
                                                            )
                                                        }))
                                            })
                                        });
                                    if !tracks_closure
                                        && !self.source_cb_edges.contains_key(&iid)
                                        && self.is_known_non_escaping_void_call(cur_fid, iid, inst)
                                        && inst.result.is_none_or(|rv| is_ext_result_unused(fd, rv))
                                    {
                                        continue;
                                    }
                                    return true;
                                }
                                if self.call_resolution_incomplete(iid)
                                    || cur_depth >= MAX_CALL_DEPTH
                                    || !matches!(
                                        kind,
                                        CallKind::Direct
                                            | CallKind::Dynamic
                                            | CallKind::New
                                            | CallKind::Super
                                            | CallKind::SuperArrow
                                            | CallKind::ClassInit
                                    )
                                {
                                    return true;
                                }
                                let hit_arg_indices: Vec<usize> = tracked_by_func
                                    .get(&cur_fid)
                                    .map(|ts| {
                                        args.iter()
                                            .enumerate()
                                            .filter_map(|(i, a)| ts.contains(a).then_some(i))
                                            .collect()
                                    })
                                    .unwrap_or_default();
                                let recv_val = this.or(base_opt);
                                let recv_is_tracked = recv_val.is_some_and(|rv| {
                                    tracked_by_func
                                        .get(&cur_fid)
                                        .is_some_and(|ts| ts.contains(&rv))
                                });
                                for &sub_fid in self.callgraph.callees_of_call_at(iid) {
                                    if sub_fid == owner || Some(sub_fid) == self.harness.fid {
                                        return true;
                                    }
                                    if tracked_by_func.len() >= MAX_VISITED_FUNCS
                                        && !tracked_by_func.contains_key(&sub_fid)
                                    {
                                        return true;
                                    }
                                    let ParamBinding::Precise {
                                        this_slot,
                                        formal_base,
                                    } = param_binding(self.module, sub_fid)
                                    else {
                                        return true;
                                    };
                                    let Some(sub_fd) = self.module.func(sub_fid) else {
                                        return true;
                                    };
                                    if let Some(vops) = self.variadic_ops.get(&sub_fid)
                                        && hit_arg_indices.iter().any(|&ai| {
                                            vops.iter().any(|&(_, min_s)| {
                                                min_s.is_none_or(|ms| ai >= ms as usize)
                                            })
                                        })
                                    {
                                        return true;
                                    }
                                    let edge_tuple = (cur_fid, iid, sub_fid);
                                    if !call_edges_seen.contains(&edge_tuple) {
                                        call_edges_seen.push(edge_tuple);
                                    }
                                    let mut sub_added = false;
                                    {
                                        let sub_set = tracked_by_func.entry(sub_fid).or_default();
                                        if recv_is_tracked {
                                            if matches!(kind, CallKind::New) {
                                                // `New` binds a fresh instance to `this`, not caller `this`.
                                            } else if let Some(ts_idx) = this_slot
                                                && let Some(&tp) = sub_fd.params.get(ts_idx)
                                            {
                                                sub_added |= sub_set.insert(tp);
                                            } else {
                                                return true;
                                            }
                                        }
                                        for &ai in &hit_arg_indices {
                                            if let Some(&ap) = sub_fd.params.get(formal_base + ai) {
                                                sub_added |= sub_set.insert(ap);
                                            }
                                        }
                                    }
                                    if sub_added {
                                        depth_by_func.entry(sub_fid).or_insert(cur_depth + 1);
                                        if !func_queue.contains(&sub_fid) {
                                            func_queue.push_back(sub_fid);
                                        }
                                    }
                                    if callee_returns_tracked.contains(&sub_fid)
                                        && let Some(rv) = inst.result
                                        && let Some(cs) = tracked_by_func.get_mut(&cur_fid)
                                    {
                                        stored_in_container = true;
                                        local_changed |= cs.insert(rv);
                                    }
                                }
                            }
                            _ => {
                                let any_op = tracked_by_func
                                    .get(&cur_fid)
                                    .is_some_and(|ts| ts.iter().any(|&tv| inst.op.has_operand(tv)));
                                if any_op {
                                    return true;
                                }
                            }
                        }
                    }
                }
            }
        }
        false
    }

    #[inline]
    pub(super) fn site_may_reach_unknown(&self, site: InstId) -> bool {
        if is_escaped_wildcard_site(site) {
            return true;
        }
        if self.classify_local_site_escape(site) == LocalSiteEscape::DirectOnly {
            return false;
        }
        if self.in_path_replay || !matches!(*self.oracle.borrow(), Oracle::Rung2(..)) {
            return true;
        }
        if self.is_variadic_args_site(site) {
            return false;
        }
        if !self.links.has_multi_record_esm() {
            return true;
        }
        self.ensure_heap_site_index();
        let idx_borrow = self.heap_site_index.borrow();
        let Some(idx) = idx_borrow.as_ref() else {
            return true;
        };
        !idx.is_rung2_oracle || idx.escaped_sites.contains(&site)
    }

    pub(super) fn can_callee_use_heap_site_for_fact(
        &self,
        site: InstId,
        callee: FuncId,
        lex_slot: Option<u16>,
        first_is_any_index: bool,
    ) -> bool {
        if self.is_env_alloc_site(site) {
            return self.can_callee_read_env_site(site, lex_slot, callee);
        }
        if !self.in_path_replay
            && matches!(*self.oracle.borrow(), Oracle::Rung2(..))
            && self.is_variadic_args_site(site)
        {
            return self.explicit_callee_uses_heap_site(site, callee);
        }
        self.ensure_heap_site_index();
        if self.site_may_reach_unknown(site)
            && let Some(idx) = self.heap_site_index.borrow().as_ref()
        {
            let cone = if first_is_any_index {
                &idx.unknown_index_deref_cone
            } else {
                &idx.unknown_deref_cone
            };
            if cone.get(callee.index()) {
                return true;
            }
        }
        self.explicit_callee_uses_heap_site(site, callee)
    }

    /// Gate state-base facts entering `callee` across any call edge (reader-cone
    /// pruning for monotone `ModuleVar`, `Global`, `LexVar`, and `Heap` state
    /// across all module sizes and rungs, plus synthetic `__erek_ohos_harness__`
    /// component isolation; memoizes non-empty `Heap` checks by `(callee, source_id.0)`).
    pub(super) fn allow_state_into_callee_id(
        &self,
        call: InstId,
        callee: FuncId,
        source_id: FactId,
        fact: &TaintFact,
    ) -> bool {
        if self.is_harness_call(call) && !self.allow_state_across_harness(call, callee, fact, true)
        {
            return false;
        }
        match &fact.base {
            TaintBase::ModuleVar(src_cid, src_slot) => {
                if !self.can_callee_read_module_var(*src_cid, *src_slot, callee) {
                    return false;
                }
            }
            TaintBase::Global(sym) => {
                if !self.can_callee_read_global(*sym, callee) {
                    return false;
                }
            }
            TaintBase::LexVar(_, _) if !self.can_callee_read_lex_var(callee) => {
                return false;
            }
            TaintBase::Heap(sites) => {
                if sites.is_empty() {
                    if self.suppress_empty_heap_wildcard() {
                        return false;
                    }
                    if !matches!(*self.oracle.borrow(), Oracle::Rung0(_)) {
                        return match fact.fields.elements().first() {
                            Some(&FieldKey::Named(prop)) => {
                                self.can_callee_unknown_read_named_prop(prop, callee)
                            }
                            Some(&FieldKey::AnyIndex) => {
                                self.ensure_heap_site_index();
                                self.heap_site_index.borrow().as_ref().is_none_or(|idx| {
                                    idx.unknown_index_deref_cone.get(callee.index())
                                })
                            }
                            None | Some(&FieldKey::AnyDynamic) => {
                                self.ensure_heap_site_index();
                                self.heap_site_index
                                    .borrow()
                                    .as_ref()
                                    .is_none_or(|idx| idx.unknown_deref_cone.get(callee.index()))
                            }
                        };
                    }
                    if let Some(&FieldKey::Named(prop)) = fact.fields.elements().first()
                        && !self.can_callee_read_prop(prop, callee)
                    {
                        return false;
                    }
                } else {
                    if sites.site().is_some_and(is_escaped_wildcard_site) {
                        return false;
                    }
                    if !self.in_path_replay && source_id.0 != 0 {
                        return self
                            .heap_fact_reader_cone(source_id, fact, *sites)
                            .get(callee.index());
                    }
                    return self.allow_nonempty_heap_into_callee_uncached(callee, fact, *sites);
                }
            }
            _ => {}
        }
        true
    }

    pub(super) fn allow_nonempty_heap_into_callee_uncached(
        &self,
        callee: FuncId,
        fact: &TaintFact,
        sites: HeapKey,
    ) -> bool {
        let first = fact.fields.elements().first().copied();
        let has_env = sites.iter().any(|s| self.is_env_alloc_site(s));
        if !has_env && let Some(FieldKey::Named(prop)) = first {
            let is_synth = is_synthetic_slot_sym(prop);
            sites.iter().any(|s| {
                self.classify_local_site_escape(s) == LocalSiteEscape::Escapes
                    && ((self.explicit_callee_uses_heap_site(s, callee)
                        && self.can_callee_read_prop(prop, callee))
                        || (!is_synth && self.callee_passes_site_to_sink_or_summary(s, callee))
                        || (self.site_may_reach_unknown(s)
                            && self.can_callee_unknown_read_named_prop(prop, callee)))
            })
        } else {
            let lex_slot = extract_lex_slot(fact);
            let first_is_any_index = first == Some(FieldKey::AnyIndex);
            sites.iter().any(|s| {
                self.classify_local_site_escape(s) == LocalSiteEscape::Escapes
                    && self.can_callee_use_heap_site_for_fact(
                        s,
                        callee,
                        lex_slot,
                        first_is_any_index,
                    )
            })
        }
    }
}
