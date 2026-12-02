//! `super` constructor/method, receiver `this`, and method-override queries on [`LocalViewHierarchy`].

use std::collections::{BTreeSet, HashSet, VecDeque};

use erek_analysis::dataflow::ifds::CallGraphOracle;
use erek_analysis::dataflow::peel_movs;
use erek_ir::{CallKind, FuncId, InstId, LexEnvKind, Module, Op, Sym, ValueDef, ValueId};
use erek_taint::platform::ReactiveTaintViewCtx;

use crate::taint::ohos_sdk::is_plausible_view_this_recv;

use super::LocalViewHierarchy;

impl LocalViewHierarchy {
    /// Whether `iid` inside `fid` is a `super(...)` call in a **direct** subclass
    /// constructor of an unshadowed SDK base class (`ViewPU` or OHOS lifecycle).
    /// Returns `Some(ctor_fid)` when matched.
    pub(in crate::taint) fn is_direct_sdk_super_ctor_call(
        &self,
        module: &Module,
        fid: FuncId,
        kind: CallKind,
        callee: ValueId,
    ) -> Option<FuncId> {
        if self.ambiguous_sdk_funcs.contains(&fid) {
            return None;
        }
        let &ctor_fid = self.ctor_of_sdk_func.get(&fid)?;
        match kind {
            CallKind::Super | CallKind::SuperSpread | CallKind::SuperForwardAllArgs => {
                if fid != ctor_fid {
                    return None;
                }
            }
            CallKind::SuperArrow => {
                let pcal = peel_movs(module, callee);
                if matches!(
                    module.value(pcal).and_then(|v| match v.def {
                        ValueDef::Inst(li) => module.inst(li).map(|i| &i.op),
                        _ => None,
                    }),
                    Some(Op::LoadSuper { .. })
                ) {
                    return None;
                }
            }
            _ => return None,
        }
        let &cls_site = self.ctor_to_class_site.get(&ctor_fid)?;
        if !self.direct_sdk_base_classes.contains(&cls_site)
            || self.proto_mutated_classes.contains(&cls_site)
        {
            return None;
        }
        Some(ctor_fid)
    }

    /// Returns `false` iff `cls_site`'s static inheritance chain ends at an unshadowed
    /// external SDK base class and **no** internal user superclass strictly above
    /// `cls_site` defines `method_sym` (nor is `method_sym` shadowed on `SDKBase.prototype`).
    pub(in crate::taint) fn is_method_defined_in_strict_superclasses(
        &self,
        cls_site: InstId,
        method_sym: Sym,
    ) -> bool {
        if !self.sdk_base_class_sites.contains(&cls_site)
            || self.all_sdk_view_methods_shadowed
            || self.shadowed_sdk_view_methods.contains(&method_sym)
            || self.proto_mutated_classes.contains(&cls_site)
        {
            return true;
        }
        let mut top = cls_site;
        let mut cur = self.class_super_site.get(&cls_site).copied();
        let mut seen_up: Vec<InstId> = vec![cls_site];
        while let Some(anc) = cur {
            if seen_up.contains(&anc) || seen_up.len() >= 16 {
                return true;
            }
            seen_up.push(anc);
            if self.proto_mutated_classes.contains(&anc)
                || self.dyn_overridden_classes.contains(&anc)
                || self.own_inst_overrides.contains(&(anc, method_sym))
                || self.bridged_prop_set.contains(&(anc, method_sym))
            {
                return true;
            }
            top = anc;
            cur = self.class_super_site.get(&anc).copied();
        }
        !self.direct_sdk_base_classes.contains(&top)
    }

    pub(in crate::taint) fn is_method_overridden_in_hierarchy(
        &self,
        cls_site: InstId,
        method_sym: Sym,
    ) -> bool {
        if self.all_sdk_view_methods_shadowed
            || self.shadowed_sdk_view_methods.contains(&method_sym)
            || self.proto_mutated_classes.contains(&cls_site)
        {
            return true;
        }
        // Check `cls_site` and its internal superclasses.
        let mut cur = Some(cls_site);
        let mut seen_up: Vec<InstId> = Vec::new();
        while let Some(cs) = cur {
            if seen_up.contains(&cs) || seen_up.len() >= 16 {
                break;
            }
            seen_up.push(cs);
            if self.proto_mutated_classes.contains(&cs)
                || self.dyn_overridden_classes.contains(&cs)
                || self.own_inst_overrides.contains(&(cs, method_sym))
            {
                return true;
            }
            cur = self.class_super_site.get(&cs).copied();
        }
        // Check internal subclasses of `cls_site`.
        let mut q: VecDeque<InstId> = VecDeque::new();
        let mut seen_down: HashSet<InstId> = HashSet::new();
        if let Some(subs) = self.class_sub_sites.get(&cls_site) {
            for &s in subs {
                if seen_down.insert(s) {
                    q.push_back(s);
                }
            }
        }
        while let Some(sub) = q.pop_front() {
            if seen_down.len() > 64 {
                return true;
            }
            if self.proto_mutated_classes.contains(&sub)
                || self.dyn_overridden_classes.contains(&sub)
                || self.own_inst_overrides.contains(&(sub, method_sym))
            {
                return true;
            }
            if let Some(kids) = self.class_sub_sites.get(&sub) {
                for &k in kids {
                    if seen_down.insert(k) {
                        q.push_back(k);
                    }
                }
            }
        }
        false
    }

    fn is_hierarchy_this_at(
        &self,
        ctx: &ReactiveTaintViewCtx<'_, '_>,
        fid: FuncId,
        call_iid: InstId,
        recv_obj: ValueId,
        allowed_class_sites: &HashSet<InstId>,
    ) -> bool {
        let pv = peel_movs(ctx.module(), recv_obj);
        if self
            .valid_sdk_this
            .get(&fid)
            .is_some_and(|s| s.contains(&recv_obj) || s.contains(&pv))
        {
            return true;
        }
        if let Some(ValueDef::Inst(giid)) = ctx.module().value(pv).map(|v| v.def)
            && let Some(Op::GetLexVar { slot, kind, .. }) = ctx.module().inst(giid).map(|i| &i.op)
            && *kind != LexEnvKind::Patch
        {
            let eids = ctx.static_lex_env().env_ids_at(giid);
            if !eids.is_empty()
                && eids
                    .iter()
                    .all(|&eid| !self.non_this_lex_slots.contains(&(eid, *slot)))
            {
                return true;
            }
        }
        if !self.direct_sdk_member_funcs.contains(&fid)
            && matches!(
                ctx.module().value(pv).map(|v| v.def),
                Some(ValueDef::Inst(_))
            )
            && is_plausible_view_this_recv(ctx.module(), pv)
        {
            let info = ctx.oracle().site_info_at(pv, call_iid);
            if !info.sites.is_empty() && !info.has_unknown {
                return info.sites.iter().all(|s| {
                    ctx.callgraph().callees_of_call_at(s).iter().all(|cf| {
                        self.ctor_to_class_site
                            .get(cf)
                            .is_some_and(|cs| allowed_class_sites.contains(cs))
                    })
                });
            }
        }
        false
    }

    #[inline]
    pub(in crate::taint) fn is_view_class_site(&self, cls_site: InstId) -> bool {
        self.view_class_sites.contains(&cls_site)
    }

    #[inline]
    pub(in crate::taint) fn is_view_this_at(
        &self,
        ctx: &ReactiveTaintViewCtx<'_, '_>,
        fid: FuncId,
        call_iid: InstId,
        recv_obj: ValueId,
    ) -> bool {
        self.view_func_class_site.contains_key(&fid)
            && self.is_hierarchy_this_at(ctx, fid, call_iid, recv_obj, &self.view_class_sites)
    }

    #[inline]
    pub(in crate::taint) fn is_sdk_this_at(
        &self,
        ctx: &ReactiveTaintViewCtx<'_, '_>,
        fid: FuncId,
        call_iid: InstId,
        recv_obj: ValueId,
    ) -> bool {
        self.sdk_func_class_site.contains_key(&fid)
            && self.is_hierarchy_this_at(ctx, fid, call_iid, recv_obj, &self.sdk_base_class_sites)
    }

    pub(in crate::taint) fn resolve_view_method_targets(
        &self,
        cls_site: InstId,
        method_sym: Sym,
    ) -> Vec<FuncId> {
        let mut out: BTreeSet<FuncId> = BTreeSet::new();
        // Nearest definition up the superclass chain from `cls_site`.
        let mut cur = Some(cls_site);
        let mut seen_up: Vec<InstId> = Vec::new();
        while let Some(cs) = cur {
            if seen_up.contains(&cs) || seen_up.len() >= 16 {
                break;
            }
            seen_up.push(cs);
            if let Some(ms) = self.inst_methods_by_class.get(&(cs, method_sym)) {
                for &mf in ms {
                    out.insert(mf);
                }
                break;
            }
            cur = self.class_super_site.get(&cs).copied();
        }
        // Plus any overriding definitions on internal subclasses of `cls_site`.
        let mut q: VecDeque<InstId> = VecDeque::new();
        let mut seen_down: HashSet<InstId> = HashSet::new();
        if let Some(subs) = self.class_sub_sites.get(&cls_site) {
            for &s in subs {
                if seen_down.insert(s) {
                    q.push_back(s);
                }
            }
        }
        while let Some(sub) = q.pop_front() {
            if seen_down.len() > 64 {
                break;
            }
            if let Some(ms) = self.inst_methods_by_class.get(&(sub, method_sym)) {
                for &mf in ms {
                    out.insert(mf);
                }
            }
            if let Some(kids) = self.class_sub_sites.get(&sub) {
                for &k in kids {
                    if seen_down.insert(k) {
                        q.push_back(k);
                    }
                }
            }
        }
        out.into_iter().collect()
    }
}
