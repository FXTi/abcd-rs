//! reactive reactive state wrapper (reactive view),
//! `@Provide` / `@Consume`, `@Observed`, `Context.animateTo`, `DataSourceIter.create`,
//! and prototype accessor (`DefineGetterSetterByValue` & `DefineClass` getter/setter)
//! integration for Rung-2 PTA (`#97`, `#98`).

use std::collections::BTreeSet;

use erek_ir::{CallKind, FuncId, InstId, Op, Sym, ValueDef, ValueId};

use crate::callgraph::reactive::{DataSourceMethodKind, ViewRenderCall, WrapperMethodOp};
use crate::callgraph::{DYNAMIC_CONTEXT_CHANNEL_SYM, ReactiveAccessorBridge, ReactiveWrapperKind};
use crate::dataflow::callable::const_string_sym;
use crate::dataflow::heap::peel_movs;
use crate::frame::frame_slots_of;

use super::scan::callable_body;
use super::solver::{FireStep, Pta};
use super::{Handler, Obj, ObjLoc, PackedCtx, PackedFunc, Ptr, Read, Slot};

#[derive(Clone, Copy, Debug)]
pub(super) enum ReactiveCallHandler {
    /// `Context.animateTo(param, cb)` / `param.onFinish` / `observeComponentCreation*` /
    /// `ifElseBranchUpdateFunction` zero-arg callback invocation.
    InvokeCallback0 {
        call_site: InstId,
        caller_ctx: PackedCtx,
    },
    /// Optional 0-arg `paramsLambda` (`args.get(4)`) on `new ChildView(...)` / `super(...)`,
    /// invoked without adding to `call_targets` of the `New` / `Super` site.
    InvokeViewParamsLambda {
        call_site: InstId,
        caller_ctx: PackedCtx,
    },
    /// `this.declareWatch(prop, cb)`: invoke `@Watch` callback with `this = recv_ptr` and 0 object args.
    DeclareWatch {
        call_site: InstId,
        caller_ctx: PackedCtx,
        recv_ptr: Ptr,
    },
    /// `Context.animateTo(param, cb)`: read optional `param.onFinish` callback.
    AnimateParam {
        call_site: InstId,
        caller_ctx: PackedCtx,
    },
    /// `DataSourceIter.create(..., dataSource, ...)`: invoke `IDataSource` methods on `dataSource`.
    DataSourceIter {
        call_site: InstId,
        caller_ctx: PackedCtx,
    },
    /// `DataSourceIter.create(..., itemGen, keyGen, ...)` / `forEachUpdateFunction`:
    /// invoke generator with yielded `item`.
    DataSourceGenerator {
        call_site: InstId,
        caller_ctx: PackedCtx,
    },
    /// Deferred `IDataSource` method dispatch (`getData`, `totalCount`,
    /// `registerDataChangeListener`, `unregisterDataChangeListener`) bound to `recv_obj`.
    InvokeDataSourceMethod {
        call_site: InstId,
        caller_ctx: PackedCtx,
        recv_obj: Obj,
        kind: DataSourceMethodKind,
    },
}

#[derive(Clone, Copy)]
enum ReactiveThis {
    None,
    Obj(Obj),
    Ptr(Ptr),
}

#[derive(Clone, Copy)]
enum ReactiveArg0 {
    None,
    Obj(Obj),
    Ptr(Ptr),
}

fn is_object_proto_builtin_sym(module: &erek_ir::Module, sym: Sym) -> bool {
    module
        .sym
        .resolve(sym)
        .is_some_and(crate::builtins::is_object_proto_builtin_prop)
}

type ResolvedClassInstProp = Result<ReactiveAccessorBridge, (Option<FuncId>, Option<FuncId>)>;

impl<'m> Pta<'m> {
    /// Seed `DefineClass` and static/prototype `DefineGetterSetterByValue`
    /// non-bridge accessors onto `(cls_site, cls_ctx)`.
    pub(super) fn seed_class_accessors(&mut self, cls_site: InstId, cls_ctx: PackedCtx) {
        let accs = self.reactive.accessors_of_class(cls_site);
        if accs.is_empty() {
            return;
        }
        let cls_loc = ObjLoc::Site(cls_site, cls_ctx);
        let proto_loc = ObjLoc::ClassProto(cls_site, cls_ctx);
        let mut to_attach = Vec::with_capacity(accs.len());
        for acc in accs {
            if acc.is_static {
                to_attach.push((cls_loc, acc.prop, acc.getter, acc.setter));
            } else if self
                .reactive
                .non_bridge_accessor_on(cls_site, false, acc.prop)
                .is_some()
            {
                to_attach.push((proto_loc, acc.prop, acc.getter, acc.setter));
            }
        }
        for (loc, prop, getter, setter) in to_attach {
            self.install_loc_accessor_deferred(loc, prop, getter, setter);
        }
    }

    fn install_loc_accessor_deferred(
        &mut self,
        loc: ObjLoc,
        prop: Sym,
        getter: Option<FuncId>,
        setter: Option<FuncId>,
    ) {
        if let Some(grp) = self.mega_canary_group(loc) {
            self.taint_mega_canary_deferred(grp);
            if self.demand_base_ctx {
                for f in [getter, setter].into_iter().flatten() {
                    self.activate(f, PackedCtx::NONE);
                }
            }
            return;
        }
        self.note_loc_accessor_funcs(loc, getter, setter);
        let is_new_key = !self.loc_accessors.contains_key(&(loc, prop));
        let entry = self
            .loc_accessors
            .entry((loc, prop))
            .or_insert((None, None));
        let mut changed_get = false;
        let mut changed_set = false;
        if let Some(g) = getter
            && entry.0 != Some(g)
        {
            entry.0 = Some(g);
            changed_get = true;
        }
        if let Some(s) = setter
            && entry.1 != Some(s)
        {
            entry.1 = Some(s);
            changed_set = true;
        }
        if is_new_key || changed_get || changed_set {
            self.drain_filter_this_named_waiters(loc, prop);
        }
        if changed_get {
            if !self.mega_loc_membership.is_empty() {
                self.rearm_mega_storage_accessor_deferred(loc, prop);
            }
            if let Some(loads) = self.named_loads_by_loc.get(&(loc, prop)) {
                let rearm: Vec<(u32, Obj)> = loads.iter().copied().collect();
                for &(id, o) in &rearm {
                    self.graph.clear_fired(id, o);
                }
                for (id, o) in rearm.into_iter().rev() {
                    self.enqueue_fire(id, o);
                }
            }
            if let Some(dyn_loads) = self.dyn_loads_by_obj.get(&loc) {
                let rearm: Vec<(u32, Obj)> = dyn_loads.iter().copied().collect();
                for &(id, o) in &rearm {
                    self.graph.clear_fired(id, o);
                }
                for (id, o) in rearm.into_iter().rev() {
                    self.enqueue_fire(id, o);
                }
            }
        }
        if (changed_get || changed_set)
            && let Some(stores) = self.named_stores_by_loc.get(&(loc, prop))
        {
            let rearm: Vec<(u32, Obj)> = stores.iter().copied().collect();
            for &(id, o) in &rearm {
                self.graph.clear_fired(id, o);
            }
            for (id, o) in rearm.into_iter().rev() {
                self.enqueue_fire(id, o);
            }
        }
    }

    /// Associate `inst_loc` (`CallKind::New | NewSpread`) with the `DefineClass`
    /// site(s) of constructor `ctor`.
    pub(super) fn register_constructed_instance_classes(&mut self, inst_loc: ObjLoc, ctor: FuncId) {
        if let Some(sites) = self.ctor_class_sites.get(&ctor).cloned() {
            let mut changed = false;
            let set = self.inst_classes.entry(inst_loc).or_default();
            for s in sites {
                changed |= set.insert(s);
            }
            if changed && !self.mega_loc_membership.is_empty() {
                self.rearm_mega_storage_inst_classes_deferred(inst_loc);
            }
        }
    }

    /// Whether `ctor` belongs to an reactive reactive component class whose constructor value escaped.
    pub(super) fn ctor_has_escaped_view_class(&self, ctor: FuncId) -> bool {
        self.ctor_class_sites.get(&ctor).is_some_and(|sites| {
            sites
                .iter()
                .any(|&s| self.reactive.is_view_class_escaped(s))
        })
    }

    /// Whether all `DefineClass` sites of `ctor` are reactive reactive component / `View` / reactive component /
    /// dialog component component classes.
    pub(super) fn ctor_is_view_class(&self, ctor: FuncId) -> bool {
        self.ctor_class_sites.get(&ctor).is_some_and(|sites| {
            !sites.is_empty() && sites.iter().all(|&s| self.reactive.is_view_class(s))
        })
    }

    /// Wire ACE Engine lifecycle/render methods (`aboutToAppear`, `initialRender`,
    /// `build`, `rerender`, `updateStateVars`, …) onto a child reactive view
    /// instance constructed at a non-harness `CallKind::New` site so `@Prop` /
    /// `@Link` / `@ObjectLink` state synced from the parent executes with `this`
    /// bound to the child instance.
    pub(super) fn wire_new_view_lifecycle_methods(
        &mut self,
        call: InstId,
        caller_ctx: PackedCtx,
        ctor: FuncId,
        inst_obj: Obj,
        params_val: Option<ValueId>,
    ) {
        let Some(cls_sites) = self.ctor_class_sites.get(&ctor).cloned() else {
            return;
        };
        let mut hooks: Vec<(FuncId, bool)> = Vec::new();
        for cs in cls_sites {
            for item in self.reactive.view_lifecycle_methods_of(cs) {
                if !hooks.contains(&item) {
                    hooks.push(item);
                }
            }
        }
        if hooks.is_empty() {
            return;
        }
        let caller_fn = self
            .base
            .edge_at(call)
            .map(|e| e.caller)
            .or_else(|| self.links.inst_func(self.module, call));
        let next_hop = caller_fn
            .and_then(|f| self.func_hop.get(f.index()).copied())
            .unwrap_or(u8::MAX)
            .saturating_add(1);
        let ctor_collapsed = self
            .collapsed_0cfa
            .get(ctor.index())
            .copied()
            .unwrap_or(false);

        for (mfid, takes_params) in hooks {
            let Some(mfd) = self.module.func(mfid) else {
                continue;
            };
            if mfd.is_external || mfd.blocks.is_empty() {
                continue;
            }
            let mi = mfid.index();
            let m_ctx = if ctor_collapsed || self.collapsed_0cfa.get(mi).copied().unwrap_or(false) {
                if let Some(cnt) = self.counted_collapsed.get_mut(mi)
                    && !*cnt
                {
                    *cnt = true;
                    self.stats.collapsed_0cfa_funcs += 1;
                }
                PackedCtx::COLLAPSED
            } else {
                PackedCtx::some(call).unwrap_or(PackedCtx::COLLAPSED)
            };
            if self.root_keep.is_some()
                && !self.is_base_slice_allowed(mfid)
                && !self.try_record_dyn_hop(mfid, next_hop)
            {
                if let Some(cf) = caller_fn {
                    self.hop_cut_activations.insert((cf, mfid, m_ctx));
                }
                continue;
            }
            let m_params = mfd.params.clone();
            self.activate(mfid, m_ctx);
            let m_func_obj = Obj::Site {
                site: call,
                ctx: PackedCtx::NONE,
                callable: PackedFunc::some(mfid),
                keyed: false,
            };
            match frame_slots_of(self.module, mfid) {
                Some(slots) if m_params.len() >= slots.implicit_count() => {
                    if slots.func {
                        self.add_fact(Ptr::Local(m_params[0], m_ctx), m_func_obj);
                    }
                    if let Some(this_idx) = slots.this_index() {
                        self.add_fact(Ptr::Local(m_params[this_idx], m_ctx), inst_obj);
                    }
                    if takes_params
                        && let Some(pv) = params_val
                        && let Some(&p0) = m_params.get(slots.implicit_count())
                    {
                        self.add_edge(Ptr::Local(pv, caller_ctx), Ptr::Local(p0, m_ctx));
                    }
                }
                _ => {
                    for &p in &m_params {
                        self.add_fact(Ptr::Local(p, m_ctx), inst_obj);
                        if takes_params && let Some(pv) = params_val {
                            self.add_edge(Ptr::Local(pv, caller_ctx), Ptr::Local(p, m_ctx));
                        }
                    }
                }
            }
        }
    }

    /// Seed `Ptr::Local(val, ctx)` when `val` is a direct `ValueDef::Const(Const::MethodRef)`.
    pub(super) fn materialize_const_callable(
        &mut self,
        val: ValueId,
        site: InstId,
        ctx: PackedCtx,
    ) {
        let pv = peel_movs(self.module, val);
        if let Some(ValueDef::Const(cid)) = self.module.value(pv).map(|v| v.def)
            && let Some(erek_ir::Const::MethodRef { func: mfid, .. }) = self.module.consts.get(cid)
        {
            self.add_fact(
                Ptr::Local(val, ctx),
                Obj::Site {
                    site,
                    ctx,
                    callable: PackedFunc::some(*mfid),
                    keyed: false,
                },
            );
        }
    }

    /// Resolve the nearest prototype property declaration (`Bridge`, non-bridge
    /// `Accessor`, or shadowing non-bridge own member) on `start_site` for `prop`.
    pub(super) fn resolve_class_inst_prop(
        &self,
        start_site: InstId,
        prop: Sym,
    ) -> Option<ResolvedClassInstProp> {
        let mut cur = start_site;
        let mut steps = 0usize;
        while steps < 32 {
            steps += 1;
            if let Some(b) = self
                .reactive
                .bridges_of_class(cur)
                .iter()
                .find(|b| b.prop == prop)
            {
                return Some(Ok(*b));
            }
            if let Some(pair) = self.reactive.non_bridge_accessor_on(cur, false, prop) {
                return Some(Err(pair));
            }
            if self.reactive.has_own_non_bridge_inst_member(cur, prop) {
                return None;
            }
            match self.class_super_sites.get(&cur).copied() {
                Some(sup) => cur = sup,
                None => break,
            }
        }
        None
    }

    pub(super) fn static_accessor_for_class_loc(
        &self,
        loc: ObjLoc,
        prop: Sym,
    ) -> Option<(Option<FuncId>, Option<FuncId>)> {
        let ObjLoc::Site(cls_site, _) = loc else {
            return None;
        };
        if !self.class_sites.contains(&cls_site) {
            return None;
        }
        let mut cur = cls_site;
        let mut steps = 0usize;
        while steps < 32 {
            steps += 1;
            if let Some(pair) = self.reactive.non_bridge_accessor_on(cur, true, prop) {
                return Some(pair);
            }
            match self.class_super_sites.get(&cur).copied() {
                Some(sup) => cur = sup,
                None => break,
            }
        }
        None
    }

    /// Invoke any own or prototype/bridge getters on `src_loc` when copying
    /// properties onto `dst_loc` (`CopyFromSrc`).
    pub(super) fn fire_copy_source_getters(
        &mut self,
        copy_id: u32,
        src_loc: ObjLoc,
        dst_obj: Obj,
        dst_loc: ObjLoc,
        excl_idx: u32,
        invoke_accessors: bool,
    ) {
        let mut props_to_read: BTreeSet<Sym> = BTreeSet::new();
        for &(loc, prop) in self.loc_accessors.keys() {
            if loc == src_loc {
                props_to_read.insert(prop);
            }
        }
        if invoke_accessors && let Some(sites) = self.inst_classes.get(&src_loc).cloned() {
            for cls_site in sites {
                let mut cur = cls_site;
                let mut steps = 0usize;
                while steps < 32 {
                    steps += 1;
                    for b in self.reactive.bridges_of_class(cur) {
                        props_to_read.insert(b.prop);
                    }
                    for acc in self.reactive.accessors_of_class(cur) {
                        if !acc.is_static {
                            props_to_read.insert(acc.prop);
                        }
                    }
                    match self.class_super_sites.get(&cur).copied() {
                        Some(sup) => cur = sup,
                        None => break,
                    }
                }
            }
        }
        if props_to_read.is_empty() {
            return;
        }
        let src_obj = match src_loc {
            ObjLoc::Site(site, ctx) => Obj::Site {
                site,
                ctx,
                callable: PackedFunc::NONE,
                keyed: false,
            },
            other => Obj::Proto(other),
        };
        for prop in props_to_read {
            if self
                .copy_excluded
                .get(excl_idx as usize)
                .is_some_and(|ex| ex.contains(&prop))
            {
                continue;
            }
            let dst_field = Ptr::Field(dst_loc, Slot::Named(prop));
            let mut read_any = false;
            if let Some(&(Some(gfid), _)) = self.loc_accessors.get(&(src_loc, prop)) {
                self.wire_implicit_getter_deferred(copy_id, gfid, src_obj, dst_field);
                read_any = true;
            } else if invoke_accessors && let Some(sites) = self.inst_classes.get(&src_loc).cloned()
            {
                let mut bridges = Vec::new();
                let mut getters = BTreeSet::new();
                for cls_site in sites {
                    match self.resolve_class_inst_prop(cls_site, prop) {
                        Some(Ok(b)) => {
                            if !bridges.contains(&b.backing_prop) {
                                bridges.push(b.backing_prop);
                            }
                        }
                        Some(Err((Some(gf), _))) => {
                            getters.insert(gf);
                        }
                        _ => {}
                    }
                }
                for bp in bridges {
                    self.register_deferred(
                        Ptr::Field(src_loc, Slot::Named(bp)),
                        Handler::ReactiveUnwrapVal { dst: dst_field },
                    );
                    read_any = true;
                }
                for gfid in getters {
                    self.wire_implicit_getter_deferred(copy_id, gfid, src_obj, dst_field);
                    read_any = true;
                }
            }
            if read_any {
                if invoke_accessors
                    && self.fire_store_named_accessor(copy_id, dst_obj, dst_loc, prop, dst_field)
                {
                    continue;
                }
                let rearm = self.note_bucket_rearms(dst_loc, Slot::Named(prop));
                for (rid, ro) in rearm.into_iter().rev() {
                    self.fire_stack.push(FireStep::Fire(rid, ro));
                }
            }
        }
    }

    /// Fire any reactive accessor bridge or prototype/static getter on `loc` for `prop`,
    /// unioning across all candidate classes in `inst_classes[loc]`.
    pub(super) fn fire_load_named_accessor(
        &mut self,
        load_id: u32,
        o: Obj,
        loc: ObjLoc,
        prop: Sym,
        result: Ptr,
    ) {
        if self.accessor_props.contains(&prop) {
            self.named_loads_by_loc
                .entry((loc, prop))
                .or_default()
                .insert((load_id, o));
        }
        if let Some(&(Some(gfid), _)) = self.loc_accessors.get(&(loc, prop)) {
            self.wire_implicit_getter_deferred(load_id, gfid, o, result);
            return;
        }
        if let Some(sites) = self.inst_classes.get(&loc).cloned() {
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
                    Ptr::Field(loc, Slot::Named(bp)),
                    Handler::ReactiveUnwrapVal { dst: result },
                );
            }
            for gfid in getters {
                self.wire_implicit_getter_deferred(load_id, gfid, o, result);
            }
            return;
        }
        if self.accessor_props.contains(&prop)
            && let Some((Some(gfid), _)) = self.static_accessor_for_class_loc(loc, prop)
        {
            self.wire_implicit_getter_deferred(load_id, gfid, o, result);
        }
    }

    /// Fire any reactive accessor bridge or prototype/static setter on `loc` for
    /// `prop`, returning `true` when every candidate class on `loc` handles `prop`
    /// via an accessor/bridge (so raw own-data-property overwrite is skipped).
    pub(super) fn fire_store_named_accessor(
        &mut self,
        store_id: u32,
        o: Obj,
        loc: ObjLoc,
        prop: Sym,
        value: Ptr,
    ) -> bool {
        if self.accessor_props.contains(&prop) {
            self.named_stores_by_loc
                .entry((loc, prop))
                .or_default()
                .insert((store_id, o));
        }
        if let Some(&(getter, setter)) = self.loc_accessors.get(&(loc, prop)) {
            if let Some(sfid) = setter {
                self.wire_implicit_setter_deferred(store_id, sfid, o, value);
            }
            if getter.is_some() || setter.is_some() {
                return true;
            }
        }
        if let Some(sites) = self.inst_classes.get(&loc).cloned()
            && !sites.is_empty()
        {
            let mut all_governed = true;
            let mut backing_props = Vec::new();
            let mut setters = BTreeSet::new();
            for cls_site in sites {
                match self.resolve_class_inst_prop(cls_site, prop) {
                    Some(Ok(bridge)) => {
                        if bridge.setter.is_some() && !backing_props.contains(&bridge.backing_prop)
                        {
                            backing_props.push(bridge.backing_prop);
                        }
                    }
                    Some(Err((getter, setter))) => {
                        if let Some(sfid) = setter {
                            setters.insert(sfid);
                        }
                        if getter.is_none() && setter.is_none() {
                            all_governed = false;
                        }
                    }
                    None => {
                        all_governed = false;
                    }
                }
            }
            for bp in backing_props {
                self.register_deferred(
                    Ptr::Field(loc, Slot::Named(bp)),
                    Handler::ReactiveWriteThroughWrapper { value },
                );
            }
            for sfid in setters {
                self.wire_implicit_setter_deferred(store_id, sfid, o, value);
            }
            return all_governed;
        }
        if self.accessor_props.contains(&prop)
            && let Some((getter, setter)) = self.static_accessor_for_class_loc(loc, prop)
        {
            if let Some(sfid) = setter {
                self.wire_implicit_setter_deferred(store_id, sfid, o, value);
            }
            if getter.is_some() || setter.is_some() {
                return true;
            }
        }
        false
    }

    pub(super) fn wire_implicit_getter_deferred(
        &mut self,
        handler_id: u32,
        gfid: FuncId,
        recv_obj: Obj,
        result: Ptr,
    ) {
        let Some(fd) = self.module.func(gfid) else {
            return;
        };
        if fd.is_external || fd.blocks.is_empty() {
            self.add_fact(result, Obj::Unknown);
            return;
        }
        if self.root_keep.is_some()
            && !self.is_base_slice_allowed(gfid)
            && !self.try_record_dyn_hop(gfid, 1)
        {
            self.hop_cut_fires.insert((handler_id, recv_obj));
            self.add_fact(result, Obj::Unknown);
            return;
        }
        let g_ctx = PackedCtx::COLLAPSED;
        let params = fd.params.clone();
        self.activate(gfid, g_ctx);
        if let Some(slots) = frame_slots_of(self.module, gfid)
            && let Some(this_idx) = slots.this_index()
            && let Some(&tp) = params.get(this_idx)
        {
            self.add_fact(Ptr::Local(tp, g_ctx), recv_obj);
        }
        let returns = self.returns_of_func(gfid);
        for rv in returns {
            self.fire_stack
                .push(FireStep::AddEdge(Ptr::Local(rv, g_ctx), result));
        }
    }

    fn wire_implicit_setter_deferred(
        &mut self,
        handler_id: u32,
        sfid: FuncId,
        recv_obj: Obj,
        value: Ptr,
    ) {
        let Some(fd) = self.module.func(sfid) else {
            return;
        };
        if fd.is_external || fd.blocks.is_empty() {
            return;
        };
        if self.root_keep.is_some()
            && !self.is_base_slice_allowed(sfid)
            && !self.try_record_dyn_hop(sfid, 1)
        {
            self.hop_cut_fires.insert((handler_id, recv_obj));
            return;
        }
        let s_ctx = PackedCtx::COLLAPSED;
        let params = fd.params.clone();
        self.activate(sfid, s_ctx);
        match frame_slots_of(self.module, sfid) {
            Some(slots) if params.len() >= slots.implicit_count() => {
                if let Some(this_idx) = slots.this_index()
                    && let Some(&tp) = params.get(this_idx)
                {
                    self.add_fact(Ptr::Local(tp, s_ctx), recv_obj);
                }
                if let Some(&arg_p) = params.get(slots.implicit_count()) {
                    self.fire_stack
                        .push(FireStep::AddEdge(value, Ptr::Local(arg_p, s_ctx)));
                }
            }
            _ => {
                for &p in &params {
                    self.fire_stack
                        .push(FireStep::AddEdge(value, Ptr::Local(p, s_ctx)));
                }
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "wires synthetic reactive framework callback/method activation without heap allocation"
    )]
    fn wire_reactive_callback_deferred(
        &mut self,
        handler_id: u32,
        fired_obj: Obj,
        call_site: InstId,
        caller_ctx: PackedCtx,
        func_obj: Obj,
        callee: FuncId,
        this_arg: ReactiveThis,
        arg0: ReactiveArg0,
        ret_dst: Option<Ptr>,
        record_target: bool,
    ) {
        if record_target {
            if self
                .call_targets
                .entry((call_site, caller_ctx))
                .or_default()
                .insert(callee)
            {
                self.stats.call_edges_resolved += 1;
            }
            if self.demand_base_ctx
                && (self.call_unknown.contains(&(call_site, caller_ctx))
                    || self.tainted_calls.contains(&(call_site, caller_ctx)))
            {
                self.activate(callee, PackedCtx::NONE);
            }
        }
        let Some(fd) = self.module.func(callee) else {
            return;
        };
        if fd.is_external || fd.blocks.is_empty() {
            if let Some(dst) = ret_dst {
                self.add_fact(dst, Obj::Unknown);
            }
            return;
        }
        if self.root_keep.is_some() {
            let caller_fn = self
                .base
                .edge_at(call_site)
                .map(|e| e.caller)
                .or_else(|| self.links.inst_func(self.module, call_site));
            let next_hop = caller_fn
                .and_then(|f| self.func_hop.get(f.index()).copied())
                .unwrap_or(u8::MAX)
                .saturating_add(1);
            if !self.is_base_slice_allowed(callee) && !self.try_record_dyn_hop(callee, next_hop) {
                if record_target {
                    self.hop_cut_calls.insert(call_site);
                }
                self.hop_cut_fires.insert((handler_id, fired_obj));
                if let Some(dst) = ret_dst {
                    self.add_fact(dst, Obj::Unknown);
                }
                return;
            }
        }
        let ci = callee.index();
        let callee_ctx = if self.collapsed_0cfa.get(ci).copied().unwrap_or(false) {
            if let Some(cnt) = self.counted_collapsed.get_mut(ci)
                && !*cnt
            {
                *cnt = true;
                self.stats.collapsed_0cfa_funcs += 1;
            }
            PackedCtx::COLLAPSED
        } else {
            PackedCtx::some(call_site).unwrap_or(PackedCtx::COLLAPSED)
        };
        let callee_params = fd.params.clone();
        let callee_variadics = self
            .variadic_sinks
            .get(&callee)
            .cloned()
            .unwrap_or_default();
        self.activate(callee, callee_ctx);
        match frame_slots_of(self.module, callee) {
            Some(slots) if callee_params.len() >= slots.implicit_count() => {
                if slots.func {
                    self.add_fact(Ptr::Local(callee_params[0], callee_ctx), func_obj);
                }
                if let Some(this_idx) = slots.this_index() {
                    match this_arg {
                        ReactiveThis::None => {}
                        ReactiveThis::Obj(t_obj) => {
                            self.add_fact(Ptr::Local(callee_params[this_idx], callee_ctx), t_obj);
                        }
                        ReactiveThis::Ptr(t_ptr) => {
                            self.fire_stack.push(FireStep::AddEdge(
                                t_ptr,
                                Ptr::Local(callee_params[this_idx], callee_ctx),
                            ));
                        }
                    }
                }
                let formal_base = slots.implicit_count();
                match arg0 {
                    ReactiveArg0::None => {}
                    ReactiveArg0::Obj(a_obj) => {
                        if let Some(&p0) = callee_params.get(formal_base) {
                            self.add_fact(Ptr::Local(p0, callee_ctx), a_obj);
                        }
                        for &(var_iid, skip) in &callee_variadics {
                            if skip == 0 {
                                let var_loc = ObjLoc::Site(var_iid, callee_ctx);
                                let rearm = self.note_bucket_rearms(var_loc, Slot::Index);
                                for (rid, ro) in rearm.into_iter().rev() {
                                    self.fire_stack.push(FireStep::Fire(rid, ro));
                                }
                                self.add_fact(Ptr::Field(var_loc, Slot::Index), a_obj);
                            }
                        }
                    }
                    ReactiveArg0::Ptr(a_ptr) => {
                        if let Some(&p0) = callee_params.get(formal_base) {
                            self.fire_stack
                                .push(FireStep::AddEdge(a_ptr, Ptr::Local(p0, callee_ctx)));
                        }
                        for &(var_iid, skip) in &callee_variadics {
                            if skip == 0 {
                                let var_loc = ObjLoc::Site(var_iid, callee_ctx);
                                let rearm = self.note_bucket_rearms(var_loc, Slot::Index);
                                for (rid, ro) in rearm.into_iter().rev() {
                                    self.fire_stack.push(FireStep::Fire(rid, ro));
                                }
                                self.fire_stack.push(FireStep::AddEdge(
                                    a_ptr,
                                    Ptr::Field(var_loc, Slot::Index),
                                ));
                            }
                        }
                    }
                }
            }
            _ => {
                match this_arg {
                    ReactiveThis::None => {}
                    ReactiveThis::Obj(t_obj) => {
                        for &p in &callee_params {
                            self.add_fact(Ptr::Local(p, callee_ctx), t_obj);
                        }
                    }
                    ReactiveThis::Ptr(t_ptr) => {
                        for &p in &callee_params {
                            self.fire_stack
                                .push(FireStep::AddEdge(t_ptr, Ptr::Local(p, callee_ctx)));
                        }
                    }
                }
                match arg0 {
                    ReactiveArg0::None => {}
                    ReactiveArg0::Obj(a_obj) => {
                        for &p in &callee_params {
                            self.add_fact(Ptr::Local(p, callee_ctx), a_obj);
                        }
                        for &(var_iid, _) in &callee_variadics {
                            let var_loc = ObjLoc::Site(var_iid, callee_ctx);
                            let rearm = self.note_bucket_rearms(var_loc, Slot::Index);
                            for (rid, ro) in rearm.into_iter().rev() {
                                self.fire_stack.push(FireStep::Fire(rid, ro));
                            }
                            self.add_fact(Ptr::Field(var_loc, Slot::Index), a_obj);
                        }
                    }
                    ReactiveArg0::Ptr(a_ptr) => {
                        for &p in &callee_params {
                            self.fire_stack
                                .push(FireStep::AddEdge(a_ptr, Ptr::Local(p, callee_ctx)));
                        }
                        for &(var_iid, _) in &callee_variadics {
                            let var_loc = ObjLoc::Site(var_iid, callee_ctx);
                            let rearm = self.note_bucket_rearms(var_loc, Slot::Index);
                            for (rid, ro) in rearm.into_iter().rev() {
                                self.fire_stack.push(FireStep::Fire(rid, ro));
                            }
                            self.fire_stack
                                .push(FireStep::AddEdge(a_ptr, Ptr::Field(var_loc, Slot::Index)));
                        }
                    }
                }
            }
        }
        if let Some(dst) = ret_dst {
            let returns = self.returns_of_func(callee);
            for rv in returns {
                self.fire_stack
                    .push(FireStep::AddEdge(Ptr::Local(rv, callee_ctx), dst));
            }
        }
    }

    fn loc_inherits_external_get_data(&self, loc: ObjLoc, get_data_syms: &[Sym]) -> bool {
        let Some(cls_sites) = self.inst_classes.get(&loc) else {
            return false;
        };
        for &start_cls in cls_sites {
            let mut cur = start_cls;
            let mut steps = 0usize;
            let mut has_own_get_data = false;
            let mut reaches_ext_super = false;
            while steps < 32 {
                steps += 1;
                if get_data_syms
                    .iter()
                    .any(|&gs| self.reactive.has_own_non_bridge_inst_member(cur, gs))
                {
                    has_own_get_data = true;
                    break;
                }
                if self.external_super_class_sites.contains(&cur) {
                    reaches_ext_super = true;
                    break;
                }
                match self.class_super_sites.get(&cur).copied() {
                    Some(sup) => cur = sup,
                    None => break,
                }
            }
            if reaches_ext_super && !has_own_get_data {
                return true;
            }
        }
        false
    }

    fn fire_reactive_call_handler(&mut self, handler_id: u32, ch: ReactiveCallHandler, o: Obj) {
        if let Obj::Proto(loc) = o
            && let Some(storage_grp) = self.mega_canary_group(loc)
        {
            self.taint_mega_canary_deferred(storage_grp);
            if let ReactiveCallHandler::AnimateParam {
                call_site,
                caller_ctx,
            } = ch
                && self.call_unknown.insert((call_site, caller_ctx))
            {
                self.stats.call_sites_partial += 1;
                self.activate_incomplete_call_targets(call_site, caller_ctx);
            }
            return;
        }
        match ch {
            ReactiveCallHandler::InvokeCallback0 {
                call_site,
                caller_ctx,
            } => match o {
                Obj::Unknown | Obj::GlobalThis => {
                    if self.call_unknown.insert((call_site, caller_ctx)) {
                        self.stats.call_sites_partial += 1;
                        self.activate_incomplete_call_targets(call_site, caller_ctx);
                    }
                }
                Obj::Site { callable, .. } if callable.is_some() => {
                    if let Some(callee) = callable.to_opt() {
                        self.wire_reactive_callback_deferred(
                            handler_id,
                            o,
                            call_site,
                            caller_ctx,
                            o,
                            callee,
                            ReactiveThis::None,
                            ReactiveArg0::None,
                            None,
                            true,
                        );
                    }
                }
                _ => {}
            },
            ReactiveCallHandler::InvokeViewParamsLambda {
                call_site,
                caller_ctx,
            } => {
                if let Obj::Site { callable, .. } = o
                    && let Some(callee) = callable.to_opt()
                {
                    self.wire_reactive_callback_deferred(
                        handler_id,
                        o,
                        call_site,
                        caller_ctx,
                        o,
                        callee,
                        ReactiveThis::None,
                        ReactiveArg0::None,
                        None,
                        false,
                    );
                }
            }
            ReactiveCallHandler::DeclareWatch {
                call_site,
                caller_ctx,
                recv_ptr,
            } => match o {
                Obj::Unknown | Obj::GlobalThis => {
                    if self.call_unknown.insert((call_site, caller_ctx)) {
                        self.stats.call_sites_partial += 1;
                        self.activate_incomplete_call_targets(call_site, caller_ctx);
                    }
                    self.register_deferred(recv_ptr, Handler::TaintEscape);
                }
                Obj::Site { callable, .. } if callable.is_some() => {
                    if let Some(callee) = callable.to_opt() {
                        self.wire_reactive_callback_deferred(
                            handler_id,
                            o,
                            call_site,
                            caller_ctx,
                            o,
                            callee,
                            ReactiveThis::Ptr(recv_ptr),
                            ReactiveArg0::None,
                            None,
                            true,
                        );
                    }
                }
                _ => {}
            },
            ReactiveCallHandler::AnimateParam {
                call_site,
                caller_ctx,
            } => {
                let Some(loc) = o.loc() else {
                    return;
                };
                let cb_h = Handler::ReactiveCall(ReactiveCallHandler::InvokeCallback0 {
                    call_site,
                    caller_ctx,
                });
                let syms: Vec<Sym> = self.reactive.on_finish_syms().to_vec();
                if syms.is_empty() {
                    return;
                }
                let getter_dst = Ptr::Field(
                    ObjLoc::ClassProto(call_site, caller_ctx),
                    Slot::ReactiveCellVal,
                );
                let mut wired_getter = false;
                for sym in syms {
                    if self.accessor_props.contains(&sym) {
                        self.fire_load_named_accessor(handler_id, o, loc, sym, getter_dst);
                        wired_getter = true;
                    }
                    self.register_deferred(Ptr::Field(loc, Slot::Named(sym)), cb_h);
                }
                if wired_getter {
                    self.register_deferred(getter_dst, cb_h);
                }
                self.register_deferred(Ptr::Field(loc, Slot::Dynamic), cb_h);
            }
            ReactiveCallHandler::DataSourceIter {
                call_site,
                caller_ctx,
            } => {
                let item_ptr =
                    Ptr::Field(ObjLoc::Site(call_site, caller_ctx), Slot::ReactiveCellVal);
                match o.loc() {
                    Some(loc) => {
                        let ds_methods: Vec<(Sym, DataSourceMethodKind)> =
                            self.reactive.data_source_method_syms().to_vec();
                        let get_data_syms: Vec<Sym> = ds_methods
                            .iter()
                            .filter_map(|&(s, k)| (k == DataSourceMethodKind::GetData).then_some(s))
                            .collect();
                        if get_data_syms.is_empty()
                            || self.loc_inherits_external_get_data(loc, &get_data_syms)
                        {
                            self.add_fact(item_ptr, Obj::Unknown);
                        }
                        for (msym, mkind) in ds_methods {
                            self.register_deferred(
                                Ptr::Field(loc, Slot::Named(msym)),
                                Handler::ReactiveCall(
                                    ReactiveCallHandler::InvokeDataSourceMethod {
                                        call_site,
                                        caller_ctx,
                                        recv_obj: o,
                                        kind: mkind,
                                    },
                                ),
                            );
                        }
                        for mkind in [
                            DataSourceMethodKind::GetData,
                            DataSourceMethodKind::TotalCount,
                            DataSourceMethodKind::RegisterListener,
                        ] {
                            self.register_deferred(
                                Ptr::Field(loc, Slot::Dynamic),
                                Handler::ReactiveCall(
                                    ReactiveCallHandler::InvokeDataSourceMethod {
                                        call_site,
                                        caller_ctx,
                                        recv_obj: o,
                                        kind: mkind,
                                    },
                                ),
                            );
                        }
                    }
                    None => {
                        if matches!(o, Obj::Unknown | Obj::GlobalThis) {
                            self.add_fact(item_ptr, Obj::Unknown);
                            if self.call_unknown.insert((call_site, caller_ctx)) {
                                self.stats.call_sites_partial += 1;
                                self.activate_incomplete_call_targets(call_site, caller_ctx);
                            }
                        }
                    }
                }
            }
            ReactiveCallHandler::DataSourceGenerator {
                call_site,
                caller_ctx,
            } => {
                let item_ptr =
                    Ptr::Field(ObjLoc::Site(call_site, caller_ctx), Slot::ReactiveCellVal);
                match o {
                    Obj::Unknown | Obj::GlobalThis => {
                        if self.call_unknown.insert((call_site, caller_ctx)) {
                            self.stats.call_sites_partial += 1;
                            self.activate_incomplete_call_targets(call_site, caller_ctx);
                        }
                        self.register_deferred(item_ptr, Handler::TaintEscape);
                    }
                    Obj::Site { callable, .. } if callable.is_some() => {
                        if let Some(gen_fid) = callable.to_opt() {
                            self.wire_reactive_callback_deferred(
                                handler_id,
                                o,
                                call_site,
                                caller_ctx,
                                o,
                                gen_fid,
                                ReactiveThis::None,
                                ReactiveArg0::Ptr(item_ptr),
                                None,
                                true,
                            );
                        }
                    }
                    _ => {}
                }
            }
            ReactiveCallHandler::InvokeDataSourceMethod {
                call_site,
                caller_ctx,
                recv_obj,
                kind,
            } => {
                let item_ptr =
                    Ptr::Field(ObjLoc::Site(call_site, caller_ctx), Slot::ReactiveCellVal);
                match o {
                    Obj::Unknown | Obj::GlobalThis => {
                        if kind == DataSourceMethodKind::GetData {
                            self.add_fact(item_ptr, Obj::Unknown);
                        }
                        if self.call_unknown.insert((call_site, caller_ctx)) {
                            self.stats.call_sites_partial += 1;
                            self.activate_incomplete_call_targets(call_site, caller_ctx);
                        }
                    }
                    Obj::Site { callable, .. } if callable.is_some() => {
                        if let Some(mfid) = callable.to_opt() {
                            let (arg0, ret_dst) = match kind {
                                DataSourceMethodKind::GetData => {
                                    (ReactiveArg0::None, Some(item_ptr))
                                }
                                DataSourceMethodKind::TotalCount => (ReactiveArg0::None, None),
                                DataSourceMethodKind::RegisterListener
                                | DataSourceMethodKind::UnregisterListener => (
                                    ReactiveArg0::Obj(Obj::Site {
                                        site: call_site,
                                        ctx: caller_ctx,
                                        callable: PackedFunc::NONE,
                                        keyed: false,
                                    }),
                                    None,
                                ),
                            };
                            self.wire_reactive_callback_deferred(
                                handler_id,
                                o,
                                call_site,
                                caller_ctx,
                                o,
                                mfid,
                                ReactiveThis::Obj(recv_obj),
                                arg0,
                                ret_dst,
                                true,
                            );
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    /// Execute one reactive or accessor `Handler` firing step from `drain_fires`.
    pub(super) fn fire_reactive_handler(&mut self, handler_id: u32, handler: Handler, o: Obj) {
        match handler {
            Handler::ReactiveInitWrapper { cell_loc, two_way } => {
                let dst_slot = Ptr::Field(cell_loc, Slot::ReactiveCellVal);
                if let Some(src_loc) = o.loc()
                    && self.wrapper_locs.contains(&src_loc)
                {
                    let src_slot = Ptr::Field(src_loc, Slot::ReactiveCellVal);
                    self.fire_stack.push(FireStep::AddEdge(src_slot, dst_slot));
                    if two_way {
                        self.fire_stack.push(FireStep::AddEdge(dst_slot, src_slot));
                        if let Some(&(alias, is_rec)) = self.consume_wrapper_aliases.get(&src_loc) {
                            self.wire_consume_write_deferred(src_slot, alias, is_rec);
                        }
                        if let Some(src_links) = self.storage_link_wrappers.get(&src_loc).cloned() {
                            for (ch, skey, is_rec) in src_links {
                                if skey.is_some() {
                                    self.wire_storage_write_deferred(dst_slot, ch, skey, is_rec);
                                } else {
                                    for eo in self.graph.pts_diff_vec(dst_slot, src_slot) {
                                        self.fire_storage_direct_obj_write_deferred(
                                            eo, ch, None, is_rec,
                                        );
                                    }
                                    self.storage_link_wrappers
                                        .entry(cell_loc)
                                        .or_default()
                                        .insert((ch, None, is_rec));
                                }
                            }
                        }
                    }
                    if let Some(&(alias, is_rec)) = self.consume_wrapper_aliases.get(&cell_loc) {
                        self.wire_consume_write_deferred(dst_slot, alias, is_rec);
                    }
                    if let Some(cell_links) = self.storage_link_wrappers.get(&cell_loc).cloned() {
                        for (ch, skey, is_rec) in cell_links {
                            if !two_way
                                || !self
                                    .storage_link_wrappers
                                    .get(&src_loc)
                                    .is_some_and(|s| s.contains(&(ch, skey, is_rec)))
                            {
                                self.wire_storage_write_deferred(src_slot, ch, skey, is_rec);
                            }
                        }
                    }
                } else {
                    self.add_fact(dst_slot, o);
                    if let Some(&(alias, is_rec)) = self.consume_wrapper_aliases.get(&cell_loc) {
                        self.wire_consume_write_deferred(dst_slot, alias, is_rec);
                    }
                    if let Some(cell_links) = self.storage_link_wrappers.get(&cell_loc).cloned() {
                        for (ch, skey, is_rec) in cell_links {
                            self.fire_storage_direct_obj_write_deferred(o, ch, skey, is_rec);
                        }
                    }
                }
            }
            Handler::ReactiveProvide { alias, is_recorded } => {
                let rec_slot =
                    Ptr::Field(ObjLoc::ContextChannel(alias, true), Slot::ReactiveCellVal);
                let base_slot =
                    Ptr::Field(ObjLoc::ContextChannel(alias, false), Slot::ReactiveCellVal);
                let target_slot = if is_recorded { rec_slot } else { base_slot };
                if let Some(w_loc) = o.loc()
                    && self.wrapper_locs.contains(&w_loc)
                {
                    let w_slot = Ptr::Field(w_loc, Slot::ReactiveCellVal);
                    self.fire_stack.push(FireStep::AddEdge(w_slot, target_slot));
                    self.fire_stack.push(FireStep::AddEdge(target_slot, w_slot));
                    if is_recorded {
                        self.fire_stack.push(FireStep::AddEdge(w_slot, base_slot));
                    }
                } else {
                    self.add_fact(target_slot, o);
                    if is_recorded {
                        self.add_fact(base_slot, o);
                    }
                }
            }
            Handler::ReactiveUnwrapVal { dst } => {
                if let Some(w_loc) = o.loc() {
                    if self.is_mega_storage_canary_loc(w_loc) {
                        self.add_fact(dst, o);
                        self.fire_mega_storage_wrapper_read_deferred(w_loc, dst);
                        return;
                    }
                    if self.wrapper_locs.contains(&w_loc) {
                        self.fire_stack.push(FireStep::AddEdge(
                            Ptr::Field(w_loc, Slot::ReactiveCellVal),
                            dst,
                        ));
                        return;
                    }
                }
                self.add_fact(dst, o);
            }
            Handler::ReactiveWriteThroughWrapper { value } => {
                if let Some(w_loc) = o.loc() {
                    if let Some(grp) = self.mega_canary_group(w_loc) {
                        self.taint_mega_canary_deferred(grp);
                        self.register_deferred(value, Handler::TaintEscape);
                        return;
                    }
                    if self.wrapper_locs.contains(&w_loc) {
                        self.register_deferred(
                            value,
                            Handler::ReactiveInitWrapper {
                                cell_loc: w_loc,
                                two_way: false,
                            },
                        );
                    }
                }
            }
            Handler::ReactiveWrapperGet { result } => {
                if let Some(w_loc) = o.loc() {
                    if self.is_mega_storage_canary_loc(w_loc) {
                        self.fire_mega_storage_wrapper_read_deferred(w_loc, result);
                        return;
                    }
                    if self.wrapper_locs.contains(&w_loc) {
                        self.fire_stack.push(FireStep::AddEdge(
                            Ptr::Field(w_loc, Slot::ReactiveCellVal),
                            result,
                        ));
                    }
                }
            }
            Handler::ReactiveWrapperSet { value } => {
                if let Some(w_loc) = o.loc() {
                    if let Some(grp) = self.mega_canary_group(w_loc) {
                        self.taint_mega_canary_deferred(grp);
                        self.register_deferred(value, Handler::TaintEscape);
                        return;
                    }
                    if self.wrapper_locs.contains(&w_loc) {
                        self.register_deferred(
                            value,
                            Handler::ReactiveInitWrapper {
                                cell_loc: w_loc,
                                two_way: false,
                            },
                        );
                    }
                }
            }
            Handler::AttachAccessor {
                prop,
                getter,
                setter,
            } => match o.loc() {
                Some(loc) => {
                    self.install_loc_accessor_deferred(loc, prop, getter.to_opt(), setter.to_opt());
                }
                None => {
                    if matches!(o, Obj::GlobalThis) {
                        self.add_fact(Ptr::Global(prop), Obj::Unknown);
                    }
                }
            },
            Handler::ReactiveCall(ch) => {
                self.fire_reactive_call_handler(handler_id, ch, o);
            }
            _ => {}
        }
    }

    fn wire_consume_write_deferred(&mut self, cell_slot: Ptr, alias: Sym, is_recorded: bool) {
        if self.reactive.has_provider_for(alias) {
            self.fire_stack.push(FireStep::AddEdge(
                cell_slot,
                Ptr::Field(ObjLoc::ContextChannel(alias, false), Slot::ReactiveCellVal),
            ));
            if is_recorded {
                self.fire_stack.push(FireStep::AddEdge(
                    cell_slot,
                    Ptr::Field(ObjLoc::ContextChannel(alias, true), Slot::ReactiveCellVal),
                ));
            }
        }
        if self.reactive.has_dynamic_provide_alias() {
            self.fire_stack.push(FireStep::AddEdge(
                cell_slot,
                Ptr::Field(
                    ObjLoc::ContextChannel(DYNAMIC_CONTEXT_CHANNEL_SYM, false),
                    Slot::ReactiveCellVal,
                ),
            ));
            if is_recorded {
                self.fire_stack.push(FireStep::AddEdge(
                    cell_slot,
                    Ptr::Field(
                        ObjLoc::ContextChannel(DYNAMIC_CONTEXT_CHANNEL_SYM, true),
                        Slot::ReactiveCellVal,
                    ),
                ));
            }
        }
    }

    /// Scan `Op::DefineGetterSetterByValue` in `scan.rs`.
    #[expect(
        clippy::too_many_arguments,
        reason = "borrows unpacked instruction operands directly from scan()"
    )]
    pub(super) fn scan_define_getter_setter(
        &mut self,
        func: FuncId,
        iid: InstId,
        ctx: PackedCtx,
        obj: ValueId,
        key: ValueId,
        getter: ValueId,
        setter: ValueId,
        result: Option<ValueId>,
        sliced: bool,
        next_dyn_hop: u8,
    ) {
        if sliced {
            for inner in [getter, setter] {
                if let Some(body_fn) = callable_body(self.module, inner) {
                    self.activate_sliced(func, body_fn, PackedCtx::NONE, next_dyn_hop);
                }
            }
        }
        if let Some(r) = result {
            self.add_fact(Ptr::Local(r, ctx), Obj::Unknown);
        }
        if self.reactive.is_sealed_accessor_attach(iid) {
            return;
        }
        let local = |v: ValueId| Ptr::Local(v, ctx);
        match const_string_sym(self.module, key) {
            Some(prop)
                if !matches!(
                    self.module.sym.resolve(prop),
                    Some("__proto__" | "constructor")
                ) =>
            {
                let gf = PackedFunc::from_opt(callable_body(self.module, getter));
                let sf = PackedFunc::from_opt(callable_body(self.module, setter));
                self.register(
                    local(obj),
                    Handler::AttachAccessor {
                        prop,
                        getter: gf,
                        setter: sf,
                    },
                );
            }
            _ => {
                self.register(local(obj), Handler::TaintDynamic { from_global: false });
            }
        }
    }

    /// Try to handle an reactive reactive constructor, factory, `@Provide`,
    /// `ObservedObject.GetRawObject`, `@Observed`, or root registration call.
    /// Returns `true` when the call is completely modeled without pushing to
    /// `scanned_calls`.
    #[expect(
        clippy::too_many_arguments,
        reason = "scans unpacked Op::Call operands in place"
    )]
    pub(super) fn try_scan_reactive_call(
        &mut self,
        func: FuncId,
        iid: InstId,
        ctx: PackedCtx,
        args: &[ValueId],
        kind: CallKind,
        result: Option<ValueId>,
        sliced: bool,
        next_dyn_hop: u8,
    ) -> bool {
        let local = |v: ValueId| Ptr::Local(v, ctx);
        let is_recorded = self.is_storage_recorded(func, ctx);

        if let Some(result_used) = self.reactive.sdk_super_method_call(iid) {
            if result_used && let Some(r) = result {
                self.add_fact(local(r), Obj::Unknown);
            }
            return true;
        }

        if self.try_scan_storage_call(func, iid, ctx, result, sliced, next_dyn_hop) {
            return true;
        }

        if let Some(wc) = self.reactive.wrapper_call(iid) {
            let w_loc = ObjLoc::Site(iid, ctx);
            self.wrapper_locs.insert(w_loc);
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
            match wc.kind {
                ReactiveWrapperKind::ObservedLocal
                | ReactiveWrapperKind::SynchedOneWay
                | ReactiveWrapperKind::SynchedObjectLink => {
                    if let Some(init_v) = wc.init_arg {
                        self.register(
                            local(init_v),
                            Handler::ReactiveInitWrapper {
                                cell_loc: w_loc,
                                two_way: false,
                            },
                        );
                    }
                }
                ReactiveWrapperKind::SynchedTwoWay => {
                    if let Some(init_v) = wc.init_arg {
                        self.register(
                            local(init_v),
                            Handler::ReactiveInitWrapper {
                                cell_loc: w_loc,
                                two_way: true,
                            },
                        );
                    }
                }
                ReactiveWrapperKind::ContextConsume { alias } => {
                    self.consume_wrapper_aliases
                        .insert(w_loc, (alias, is_recorded));
                    let cell_ptr = Ptr::Field(w_loc, Slot::ReactiveCellVal);
                    let has_static = self.reactive.has_provider_for(alias);
                    let has_dyn = self.reactive.has_dynamic_provide_alias();
                    if !has_static && !has_dyn {
                        self.add_fact(cell_ptr, Obj::Unknown);
                    } else {
                        if has_static {
                            let prov_ptr = Ptr::Field(
                                ObjLoc::ContextChannel(alias, is_recorded),
                                Slot::ReactiveCellVal,
                            );
                            self.add_edge(prov_ptr, cell_ptr);
                        }
                        if has_dyn {
                            let dyn_ptr = Ptr::Field(
                                ObjLoc::ContextChannel(DYNAMIC_CONTEXT_CHANNEL_SYM, is_recorded),
                                Slot::ReactiveCellVal,
                            );
                            self.add_edge(dyn_ptr, cell_ptr);
                        }
                    }
                }
                ReactiveWrapperKind::ChannelBacked => {
                    self.scan_storage_backed_wrapper(
                        w_loc,
                        ctx,
                        wc,
                        is_recorded,
                        sliced,
                        next_dyn_hop,
                    );
                }
            }
            return true;
        }

        if let Some(pc) = self.reactive.provide_call(iid) {
            self.register(
                local(pc.value),
                Handler::ReactiveProvide {
                    alias: pc.alias,
                    is_recorded,
                },
            );
            return true;
        }

        if let Some(arg_v) = self.reactive.get_raw_object_arg(iid) {
            if let Some(r) = result {
                self.register(local(arg_v), Handler::ReactiveUnwrapVal { dst: local(r) });
            }
            return true;
        }

        if self.reactive.is_observed_decorator_call(iid) {
            if let (Some(&cls_arg), Some(r)) = (args.first(), result) {
                self.add_edge(local(cls_arg), local(r));
            }
            return true;
        }

        if self.reactive.is_root_registration_call(iid) {
            if let Some(&first_arg) = args.first()
                && let Some(rfid) = callable_body(self.module, first_arg)
                && self.reactive.is_route_factory_func(rfid)
            {
                if sliced {
                    self.activate_sliced(func, rfid, PackedCtx::COLLAPSED, next_dyn_hop);
                } else {
                    self.activate(rfid, PackedCtx::COLLAPSED);
                }
            }
            return true;
        }

        if self.reactive.is_polyfill_reflect_set(iid) {
            return true;
        }

        if self.reactive.is_subscriber_registry_get_call(iid) {
            if let Some(r) = result {
                self.add_fact(
                    local(r),
                    Obj::Site {
                        site: iid,
                        ctx,
                        callable: PackedFunc::NONE,
                        keyed: false,
                    },
                );
            }
            return true;
        }

        if matches!(kind, CallKind::Direct | CallKind::Dynamic) {
            if self.reactive.is_view_this_bookkeeping_call(iid) {
                return true;
            }

            if let Some(dc) = self.reactive.declare_watch_call(iid) {
                let recv_ptr = local(dc.recv);
                let dw_h = Handler::ReactiveCall(ReactiveCallHandler::DeclareWatch {
                    call_site: iid,
                    caller_ctx: ctx,
                    recv_ptr,
                });
                if let Some(watch_sym) = const_string_sym(self.module, dc.cb) {
                    let fn_ptr = Ptr::Field(ObjLoc::Site(iid, ctx), Slot::ReactiveCellVal);
                    self.register(
                        recv_ptr,
                        Handler::Load {
                            result: fn_ptr,
                            read: Read::Named(watch_sym),
                        },
                    );
                    self.register(fn_ptr, dw_h);
                } else {
                    self.materialize_const_callable(dc.cb, iid, ctx);
                    self.register(local(dc.cb), dw_h);
                }
                return true;
            }

            if let Some(vrc) = self.reactive.view_render_call(iid).cloned() {
                match vrc {
                    ViewRenderCall::ObserveComponent { cb, .. }
                    | ViewRenderCall::IfElseBranch { cb } => {
                        self.materialize_const_callable(cb, iid, ctx);
                        self.register(
                            local(cb),
                            Handler::ReactiveCall(ReactiveCallHandler::InvokeCallback0 {
                                call_site: iid,
                                caller_ctx: ctx,
                            }),
                        );
                    }
                    ViewRenderCall::ForEachUpdate { arr, generators } => {
                        let item_ptr = Ptr::Field(ObjLoc::Site(iid, ctx), Slot::ReactiveCellVal);
                        self.register(
                            local(arr),
                            Handler::Load {
                                result: item_ptr,
                                read: Read::Index,
                            },
                        );
                        for gen_v in generators.iter().copied() {
                            self.materialize_const_callable(gen_v, iid, ctx);
                            self.register(
                                local(gen_v),
                                Handler::ReactiveCall(ReactiveCallHandler::DataSourceGenerator {
                                    call_site: iid,
                                    caller_ctx: ctx,
                                }),
                            );
                        }
                    }
                }
                return true;
            }

            if let Some(psc) = self.reactive.view_param_sync_call(iid) {
                let slot = match psc.prop {
                    Some(sym) => Slot::Named(sym),
                    None => Slot::Dynamic,
                };
                self.register(
                    local(psc.recv),
                    Handler::Store {
                        value: local(psc.value),
                        slot,
                        is_own_define: false,
                    },
                );
                return true;
            }

            if let Some((param_v, cb_v)) = self.reactive.animate_to_call(iid) {
                self.register(
                    local(cb_v),
                    Handler::ReactiveCall(ReactiveCallHandler::InvokeCallback0 {
                        call_site: iid,
                        caller_ctx: ctx,
                    }),
                );
                self.register(
                    local(param_v),
                    Handler::ReactiveCall(ReactiveCallHandler::AnimateParam {
                        call_site: iid,
                        caller_ctx: ctx,
                    }),
                );
                return true;
            }

            if let Some(lfe) = self.reactive.data_source_call(iid) {
                let ds_val = lfe.data_source;
                let gens: Vec<ValueId> = lfe.generators.to_vec();
                self.register(
                    local(ds_val),
                    Handler::ReactiveCall(ReactiveCallHandler::DataSourceIter {
                        call_site: iid,
                        caller_ctx: ctx,
                    }),
                );
                for gen_v in gens {
                    self.register(
                        local(gen_v),
                        Handler::ReactiveCall(ReactiveCallHandler::DataSourceGenerator {
                            call_site: iid,
                            caller_ctx: ctx,
                        }),
                    );
                }
                return true;
            }
        }

        if matches!(kind, CallKind::Direct | CallKind::Dynamic)
            && let Some(wms) = self.reactive.wrapper_method_call(iid)
        {
            match wms.op {
                WrapperMethodOp::Get => {
                    if let Some(r) = result {
                        self.register(
                            local(wms.recv),
                            Handler::ReactiveWrapperGet { result: local(r) },
                        );
                    }
                }
                WrapperMethodOp::Set(val_v) => {
                    self.register(
                        local(wms.recv),
                        Handler::ReactiveWrapperSet {
                            value: local(val_v),
                        },
                    );
                }
                WrapperMethodOp::LifecycleNoop => {}
            }
        }

        false
    }

    fn is_untainted_unshadowed_view_inst(&self, o: Obj, method_sym: Sym) -> bool {
        let Some(loc) = o.loc() else {
            return false;
        };
        if self.tainted_locs.contains(&loc)
            || self.loc_accessors.contains_key(&(loc, method_sym))
            || self.buckets.get(&loc).is_some_and(|b: &BTreeSet<Slot>| {
                b.contains(&Slot::Named(method_sym)) || b.contains(&Slot::Dynamic)
            })
        {
            return false;
        }
        self.inst_classes.get(&loc).is_some_and(|sites| {
            !sites.is_empty()
                && sites.iter().all(|&cs| {
                    self.reactive.is_view_class(cs)
                        && !self.reactive.view_hierarchy_defines_member(cs, method_sym)
                })
        })
    }

    fn is_untainted_subscriber_manager_stub(&self, o: Obj, method_sym: Sym) -> bool {
        matches!(
            o,
            Obj::Site {
                site,
                ctx: obj_ctx,
                ..
            } if self.reactive.is_subscriber_registry_get_call(site)
                && !self.tainted_locs.contains(&ObjLoc::Site(site, obj_ctx))
                && !self
                    .buckets
                    .get(&ObjLoc::Site(site, obj_ctx))
                    .is_some_and(|b: &BTreeSet<Slot>| {
                        b.contains(&Slot::Named(method_sym)) || b.contains(&Slot::Dynamic)
                    })
        )
    }

    /// Whether `result` is an empty `LoadProp` that provably yields no unknown
    /// heap object (`w.<wrapper_op>`, reactive view SDK methods on confirmed
    /// component instances, `subscriber registry.Get()` `.delete` / `.id__`,
    /// `DataChangeListener` stub methods, or reading an unset non-builtin property
    /// on untainted plain `AllocObject`s).
    pub(super) fn should_skip_empty_load_unknown(&self, result: Ptr) -> bool {
        let Ptr::Local(r_vid, ctx) = result else {
            return false;
        };
        let Some(ValueDef::Inst(load_iid)) = self.module.value(r_vid).map(|v| v.def) else {
            return false;
        };
        if let Some(recv) = self.reactive.wrapper_method_load_recv(load_iid)
            && self.graph.pts_nonempty_all(Ptr::Local(recv, ctx), |o| {
                o.loc().is_some_and(|l| {
                    self.wrapper_locs.contains(&l) || self.channel_handle_locs.contains_key(&l)
                })
            })
        {
            return true;
        }
        if let Some(recv) = self.reactive.cand_channel_handle_load_recv(load_iid)
            && let Some(Op::LoadProp { name, .. }) = self.module.inst(load_iid).map(|i| &i.op)
            && self.graph.pts_nonempty_all(Ptr::Local(recv, ctx), |o| {
                self.is_untainted_local_storage_obj(o, *name)
            })
        {
            return true;
        }
        let named_load = match self.module.inst(load_iid).map(|i| &i.op) {
            Some(Op::LoadProp { object, name }) => Some((*object, *name)),
            Some(Op::LoadPropDyn { object, key }) => {
                const_string_sym(self.module, *key).map(|name| (*object, name))
            }
            _ => None,
        };
        if let Some((obj, name)) = named_load
            && self.length_syms.contains(&name)
            && self.graph.pts_nonempty_all(Ptr::Local(obj, ctx), |o| {
                o.loc().is_some_and(|loc| self.is_exotic_array_site(o, loc))
            })
        {
            return true;
        }
        if let Some(Op::LoadProp { object, name }) = self.module.inst(load_iid).map(|i| &i.op) {
            if (self.reactive.view_method_load_recv(load_iid).is_some()
                || self.reactive.is_view_bookkeeping_sym(*name))
                && self.graph.pts_nonempty_all(Ptr::Local(*object, ctx), |o| {
                    self.is_untainted_unshadowed_view_inst(o, *name)
                })
            {
                return true;
            }
            if self.reactive.is_channel_handle_method_sym(*name)
                && self.graph.pts_nonempty_all(Ptr::Local(*object, ctx), |o| {
                    self.is_untainted_local_storage_obj(o, *name)
                })
            {
                return true;
            }
            if self.reactive.is_subscriber_registry_noop_sym(*name)
                && self.graph.pts_nonempty_all(Ptr::Local(*object, ctx), |o| {
                    self.is_untainted_subscriber_manager_stub(o, *name)
                })
            {
                return true;
            }
            if self.reactive.is_listener_method_sym(*name)
                && self.graph.pts_nonempty_all(Ptr::Local(*object, ctx), |o| {
                    matches!(
                        o,
                        Obj::Site {
                            site,
                            ctx: obj_ctx,
                            ..
                        } if self.reactive.data_source_call(site).is_some()
                            && !self.tainted_locs.contains(&ObjLoc::Site(site, obj_ctx))
                            && !self
                                .buckets
                                .get(&ObjLoc::Site(site, obj_ctx))
                                .is_some_and(|b: &BTreeSet<Slot>| {
                                    b.contains(&Slot::Named(*name)) || b.contains(&Slot::Dynamic)
                                })
                    )
                })
            {
                return true;
            }
            if !is_object_proto_builtin_sym(self.module, *name)
                && self
                    .graph
                    .pts_nonempty_all(Ptr::Local(*object, ctx), |o| match o {
                        Obj::Site {
                            site, ctx: obj_ctx, ..
                        } => {
                            let loc = ObjLoc::Site(site, obj_ctx);
                            matches!(
                                self.module.inst(site).map(|i| &i.op),
                                Some(Op::AllocObject { .. })
                            ) && !self.tainted_locs.contains(&loc)
                                && !self.loc_accessors.contains_key(&(loc, *name))
                                && !self.buckets.get(&loc).is_some_and(|b: &BTreeSet<Slot>| {
                                    b.contains(&Slot::Named(*name)) || b.contains(&Slot::Dynamic)
                                })
                        }
                        _ => false,
                    })
            {
                return true;
            }
        }
        false
    }

    /// Whether `(call, caller_ctx)` is a `w.get()` / `w.set(v)` / lifecycle call
    /// whose receiver points exclusively to reactive wrapper cells, an unshadowed
    /// reactive view SDK bookkeeping call on confirmed component instances,
    /// `subscriber registry.Get().delete/id__`, or a pure `DataChangeListener` stub
    /// notification (`listener.onDataReloaded()`, …).
    pub(super) fn is_handled_wrapper_call(&self, call: InstId, caller_ctx: PackedCtx) -> bool {
        if self.call_unknown.contains(&(call, caller_ctx)) {
            return false;
        }
        if let Some(wms) = self.reactive.wrapper_method_call(call)
            && self
                .graph
                .pts_nonempty_all(Ptr::Local(wms.recv, caller_ctx), |o| {
                    o.loc().is_some_and(|l| self.wrapper_locs.contains(&l))
                })
        {
            return true;
        }
        let Some(Op::Call {
            callee,
            this,
            kind: CallKind::Direct | CallKind::Dynamic | CallKind::Apply,
            ..
        }) = self.module.inst(call).map(|i| &i.op)
        else {
            return false;
        };
        let pcal = peel_movs(self.module, *callee);
        let Some(ValueDef::Inst(load_iid)) = self.module.value(pcal).map(|v| v.def) else {
            return false;
        };
        let Some(Op::LoadProp { object, name }) = self.module.inst(load_iid).map(|i| &i.op) else {
            return false;
        };
        if !this.is_none_or(|t| peel_movs(self.module, t) == peel_movs(self.module, *object)) {
            return false;
        }
        let obj_ptr = Ptr::Local(*object, caller_ctx);
        if self.reactive.is_channel_handle_method_sym(*name)
            && self
                .graph
                .pts_nonempty_all(obj_ptr, |o| self.is_untainted_local_storage_obj(o, *name))
        {
            return true;
        }
        if self.reactive.is_subscriber_registry_noop_sym(*name)
            && self.graph.pts_nonempty_all(obj_ptr, |o| {
                self.is_untainted_subscriber_manager_stub(o, *name)
            })
        {
            return true;
        }
        if (self.reactive.is_view_cand_bookkeeping_call(call)
            || self.reactive.is_view_bookkeeping_sym(*name))
            && self.graph.pts_nonempty_all(obj_ptr, |o| {
                self.is_untainted_unshadowed_view_inst(o, *name)
            })
        {
            return true;
        }
        self.reactive.is_listener_method_sym(*name)
            && self.graph.pts_nonempty_all(obj_ptr, |o| {
                matches!(
                    o,
                    Obj::Site {
                        site,
                        ctx: obj_ctx,
                        ..
                    } if self.reactive.data_source_call(site).is_some()
                        && !self.tainted_locs.contains(&ObjLoc::Site(site, obj_ctx))
                )
            })
    }
}
