//! Demand-driven `PackedCtx::NONE` activation and transitive heap-escape propagation
//! for whole-app `OhosHarness` pointer analysis (`#98`, `#104`).

use std::collections::{BTreeSet, HashMap, HashSet};

use abcd_ir::{
    CallKind, Const, ConstId, FuncId, FunctionKind, InstId, LitMethodKind, Module, Op, SuperKey,
    Sym, ValueDef, ValueId,
};

use crate::callgraph::arkui_state::is_definitely_pure_primitive_val;
use crate::dataflow::callable::definitely_not_callable;
use crate::dataflow::heap::peel_movs;
use crate::dataflow::ifds::CallGraphOracle;
use crate::frame::frame_slots_of;
use crate::module_link::{ModuleLinkTable, ModuleSlotRef};

use super::arkui_storage_canary::StorageCanaryGroup;
use super::scan::{callable_body, class_named_methods, const_string_sym, is_super_call_kind};
use super::solver::{FireStep, Pta};
use super::{Handler, Obj, ObjLoc, PackedCtx, PackedFunc, Ptr, Slot};

const ROOT_BOOLEAN: u8 = 1 << 0;
const ROOT_ARRAY: u8 = 1 << 1;
const ROOT_OBJECT: u8 = 1 << 2;
const ROOT_NUMBER: u8 = 1 << 3;
const ROOT_DATE: u8 = 1 << 4;
const ROOT_JSON: u8 = 1 << 5;

const METH_IS_ARRAY: u8 = 1 << 0;
const METH_IS: u8 = 1 << 1;
const METH_IS_NAN: u8 = 1 << 2;
const METH_IS_FINITE: u8 = 1 << 3;
const METH_IS_INTEGER: u8 = 1 << 4;
const METH_IS_SAFE_INTEGER: u8 = 1 << 5;
const METH_NOW: u8 = 1 << 6;
const METH_STRINGIFY: u8 = 1 << 7;

/// Pass-wide memo of `FuncId`s reachable via `Const::MethodRef` inside nested
/// `ConstPool` aggregates (`ArrayLiteral`, `ObjectLiteral`), evaluated
/// iteratively with an explicit workstack and cycle guard (`#104`).
#[derive(Default)]
pub(super) struct ConstMethodRefMemo {
    cache: HashMap<ConstId, Box<[FuncId]>>,
}

impl ConstMethodRefMemo {
    pub(super) fn get(&mut self, module: &Module, root_cid: ConstId) -> &[FuncId] {
        self.cache.entry(root_cid).or_insert_with(|| {
            let mut out: Vec<FuncId> = Vec::new();
            let mut seen_cids: HashSet<ConstId> = HashSet::new();
            let mut stack: Vec<ConstId> = vec![root_cid];
            while let Some(cid) = stack.pop() {
                if !seen_cids.insert(cid) {
                    continue;
                }
                match module.consts.get(cid) {
                    Some(Const::MethodRef { func: mfid, .. }) => {
                        if !out.contains(mfid) {
                            out.push(*mfid);
                        }
                    }
                    Some(Const::ArrayLiteral(items)) => {
                        for &ic in items.iter().rev() {
                            stack.push(ic);
                        }
                    }
                    Some(Const::ObjectLiteral { keys, values }) => {
                        for &vc in values.iter().rev() {
                            stack.push(vc);
                        }
                        for &kc in keys.iter().rev() {
                            stack.push(kc);
                        }
                    }
                    _ => {}
                }
            }
            out.into_boxed_slice()
        })
    }
}

fn builtin_root_bit(name: &str) -> Option<u8> {
    match name {
        "Boolean" => Some(ROOT_BOOLEAN),
        "Array" => Some(ROOT_ARRAY),
        "Object" => Some(ROOT_OBJECT),
        "Number" => Some(ROOT_NUMBER),
        "Date" => Some(ROOT_DATE),
        "JSON" => Some(ROOT_JSON),
        _ => None,
    }
}

fn builtin_method_bit(name: &str) -> Option<u8> {
    match name {
        "isArray" => Some(METH_IS_ARRAY),
        "is" => Some(METH_IS),
        "isNaN" => Some(METH_IS_NAN),
        "isFinite" => Some(METH_IS_FINITE),
        "isInteger" => Some(METH_IS_INTEGER),
        "isSafeInteger" => Some(METH_IS_SAFE_INTEGER),
        "now" => Some(METH_NOW),
        "stringify" => Some(METH_STRINGIFY),
        _ => None,
    }
}

fn is_global_this_inst_val(module: &Module, val: ValueId) -> bool {
    let root = peel_movs(module, val);
    matches!(
        module.value(root).and_then(|v| match v.def {
            ValueDef::Inst(iid) => module.inst(iid).map(|i| &i.op),
            _ => None,
        }),
        Some(Op::LoadGlobalObject)
    )
}

fn is_fresh_user_alloc(module: &Module, val: ValueId) -> bool {
    let root = peel_movs(module, val);
    matches!(
        module.value(root).and_then(|v| match v.def {
            ValueDef::Inst(iid) => module.inst(iid).map(|i| &i.op),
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
}

fn direct_builtin_root_bit(module: &Module, iid: InstId) -> Option<u8> {
    match module.inst(iid).map(|i| &i.op)? {
        Op::TryGetGlobal { name, .. } => module.sym.resolve(*name).and_then(builtin_root_bit),
        Op::LoadProp { object, name } if is_global_this_inst_val(module, *object) => {
            module.sym.resolve(*name).and_then(builtin_root_bit)
        }
        Op::LoadPropDyn { object, key } if is_global_this_inst_val(module, *object) => {
            const_string_sym(module, *key)
                .and_then(|s| module.sym.resolve(s))
                .and_then(builtin_root_bit)
        }
        _ => None,
    }
}

fn may_reach_builtin_roots(module: &Module, val: ValueId) -> u8 {
    let mut mask = 0u8;
    let mut stack = vec![val];
    let mut visited = HashSet::new();
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur) {
            continue;
        }
        let Some(ValueDef::Inst(iid)) = module.value(cur).map(|v| v.def) else {
            continue;
        };
        match module.inst(iid).map(|i| &i.op) {
            Some(Op::Mov { src }) => stack.push(*src),
            Some(Op::Phi { entries }) => {
                for &(_, inc) in entries {
                    stack.push(inc);
                }
            }
            _ => {
                if let Some(bit) = direct_builtin_root_bit(module, iid) {
                    mask |= bit;
                }
            }
        }
    }
    mask
}

fn must_be_single_builtin_root(module: &Module, val: ValueId, expected_bit: u8) -> bool {
    let mut stack = vec![val];
    let mut visited = HashSet::new();
    let mut saw_leaf = false;
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur) {
            continue;
        }
        let Some(ValueDef::Inst(iid)) = module.value(cur).map(|v| v.def) else {
            return false;
        };
        match module.inst(iid).map(|i| &i.op) {
            Some(Op::Mov { src }) => stack.push(*src),
            Some(Op::Phi { entries }) => {
                if entries.is_empty() {
                    return false;
                }
                for &(_, inc) in entries {
                    if inc != cur {
                        stack.push(inc);
                    }
                }
            }
            _ if direct_builtin_root_bit(module, iid) == Some(expected_bit) => {
                saw_leaf = true;
            }
            _ => return false,
        }
    }
    saw_leaf
}

/// Precomputed whole-module shadowing summary for pure primitive ECMAScript
/// builtins (`Boolean`, `Array.isArray`, `Object.is`,
/// `Number.{isNaN,isFinite,isInteger,isSafeInteger}`, `Date.now`) and 1-arg
/// `JSON.stringify` (`#98`).
#[derive(Clone, Copy, Default)]
pub(super) struct PureBuiltinGuard {
    all_shadowed: bool,
    shadowed_roots: u8,
    shadowed_methods: u8,
    pub(super) has_proxy_mention: bool,
}

impl PureBuiltinGuard {
    pub(super) fn build(
        module: &Module,
        written_globals: &BTreeSet<Sym>,
        global_dyn_written: bool,
    ) -> Self {
        let mut all_shadowed = global_dyn_written;
        let mut shadowed_roots = 0u8;
        let mut shadowed_methods = 0u8;
        let mut has_proxy_mention = global_dyn_written;
        for &sym in written_globals {
            if let Some(s) = module.sym.resolve(sym) {
                if let Some(rbit) = builtin_root_bit(s) {
                    shadowed_roots |= rbit;
                }
                if s == "Proxy" {
                    has_proxy_mention = true;
                }
            }
        }
        if all_shadowed {
            return Self {
                all_shadowed,
                shadowed_roots,
                shadowed_methods,
                has_proxy_mention: true,
            };
        }
        for fd in &module.functions {
            if fd.is_external {
                continue;
            }
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::TryGetGlobal { name, .. } => {
                            if module.sym.resolve(*name) == Some("Proxy") {
                                has_proxy_mention = true;
                            }
                        }
                        Op::LoadProp { object, name }
                            if is_global_this_inst_val(module, *object)
                                && module.sym.resolve(*name) == Some("Proxy") =>
                        {
                            has_proxy_mention = true;
                        }
                        Op::LoadPropDyn { object, key }
                            if is_global_this_inst_val(module, *object) =>
                        {
                            if const_string_sym(module, *key)
                                .and_then(|s| module.sym.resolve(s))
                                .is_none_or(|s| s == "Proxy")
                            {
                                has_proxy_mention = true;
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
                            if is_global_this_inst_val(module, *object) {
                                if let Some(rbit) =
                                    module.sym.resolve(*name).and_then(builtin_root_bit)
                                {
                                    shadowed_roots |= rbit;
                                }
                            } else if !is_fresh_user_alloc(module, *object)
                                && !definitely_not_callable(module, *value)
                                && let Some(mbit) =
                                    module.sym.resolve(*name).and_then(builtin_method_bit)
                            {
                                shadowed_methods |= mbit;
                            }
                        }
                        Op::DefineMethod { object, name, .. } => {
                            if is_global_this_inst_val(module, *object) {
                                if let Some(rbit) =
                                    module.sym.resolve(*name).and_then(builtin_root_bit)
                                {
                                    shadowed_roots |= rbit;
                                }
                            } else if !is_fresh_user_alloc(module, *object)
                                && let Some(mbit) =
                                    module.sym.resolve(*name).and_then(builtin_method_bit)
                            {
                                shadowed_methods |= mbit;
                            }
                        }
                        Op::StorePropDyn { object, key, value }
                        | Op::StoreOwnPropDyn {
                            object, key, value, ..
                        } => {
                            if is_global_this_inst_val(module, *object) {
                                all_shadowed = true;
                            } else if !is_fresh_user_alloc(module, *object) {
                                if let Some(ksym) = const_string_sym(module, *key) {
                                    if !definitely_not_callable(module, *value)
                                        && let Some(mbit) =
                                            module.sym.resolve(ksym).and_then(builtin_method_bit)
                                    {
                                        shadowed_methods |= mbit;
                                    }
                                } else {
                                    shadowed_roots |= may_reach_builtin_roots(module, *object);
                                }
                            }
                        }
                        Op::DefineGetterSetterByValue { obj, key, .. }
                        | Op::DeleteProp { object: obj, key } => {
                            if is_global_this_inst_val(module, *obj) {
                                all_shadowed = true;
                            } else if !is_fresh_user_alloc(module, *obj) {
                                if let Some(ksym) = const_string_sym(module, *key) {
                                    if let Some(mbit) =
                                        module.sym.resolve(ksym).and_then(builtin_method_bit)
                                    {
                                        shadowed_methods |= mbit;
                                    }
                                } else {
                                    shadowed_roots |= may_reach_builtin_roots(module, *obj);
                                }
                            }
                        }
                        Op::StorePropIdx { object, .. }
                        | Op::StoreOwnPropIdx { object, .. }
                        | Op::CopyDataProps { dst: object, .. }
                        | Op::SetObjectWithProto { obj: object, .. } => {
                            if is_global_this_inst_val(module, *object) {
                                all_shadowed = true;
                            } else {
                                shadowed_roots |= may_reach_builtin_roots(module, *object);
                            }
                        }
                        Op::Call {
                            callee, this, args, ..
                        } => {
                            let pcal = peel_movs(module, *callee);
                            let Some(ValueDef::Inst(ciid)) = module.value(pcal).map(|v| v.def)
                            else {
                                continue;
                            };
                            let Some(Op::LoadProp { name, .. }) = module.inst(ciid).map(|i| &i.op)
                            else {
                                continue;
                            };
                            match module.sym.resolve(*name) {
                                Some("defineProperty" | "set") => {
                                    if let Some(&target) = args.first() {
                                        if is_global_this_inst_val(module, target) {
                                            all_shadowed = true;
                                        } else if !is_fresh_user_alloc(module, target) {
                                            if let Some(&k) = args.get(1)
                                                && let Some(ksym) = const_string_sym(module, k)
                                            {
                                                if let Some(mbit) = module
                                                    .sym
                                                    .resolve(ksym)
                                                    .and_then(builtin_method_bit)
                                                {
                                                    shadowed_methods |= mbit;
                                                }
                                            } else {
                                                shadowed_roots |=
                                                    may_reach_builtin_roots(module, target);
                                            }
                                        }
                                    }
                                }
                                Some("defineProperties" | "setPrototypeOf" | "assign") => {
                                    if let Some(&target) = args.first() {
                                        if is_global_this_inst_val(module, target) {
                                            all_shadowed = true;
                                        } else {
                                            shadowed_roots |=
                                                may_reach_builtin_roots(module, target);
                                        }
                                    }
                                }
                                Some("__defineGetter__" | "__defineSetter__") => {
                                    if let Some(recv) = *this {
                                        if is_global_this_inst_val(module, recv) {
                                            all_shadowed = true;
                                        } else if !is_fresh_user_alloc(module, recv) {
                                            if let Some(&k) = args.first()
                                                && let Some(ksym) = const_string_sym(module, k)
                                            {
                                                if let Some(mbit) = module
                                                    .sym
                                                    .resolve(ksym)
                                                    .and_then(builtin_method_bit)
                                                {
                                                    shadowed_methods |= mbit;
                                                }
                                            } else {
                                                shadowed_roots |=
                                                    may_reach_builtin_roots(module, recv);
                                            }
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        Self {
            all_shadowed,
            shadowed_roots,
            shadowed_methods,
            has_proxy_mention: has_proxy_mention || all_shadowed,
        }
    }
}

/// Whether internal ES module exports are sealed against external callers:
/// `true` iff whole-module `OhosHarness` mode (`roots_is_none && explicit_harness.is_some()`)
/// synthesized at least one component `New` allocation on a multi-record ESM bundle.
pub(super) fn compute_seal_internal_esm_exports(
    module: &Module,
    links: &ModuleLinkTable,
    explicit_harness: Option<FuncId>,
    roots_is_none: bool,
) -> bool {
    if !roots_is_none || !links.has_multi_record_esm() {
        return false;
    }
    let Some(hfunc) = explicit_harness else {
        return false;
    };
    let Some(hfd) = module.func(hfunc) else {
        return false;
    };
    hfd.blocks.iter().any(|&b| {
        module.block(b).is_some_and(|bb| {
            bb.insts.iter().any(|&iid| {
                matches!(
                    module.inst(iid).map(|i| &i.op),
                    Some(Op::Call {
                        kind: CallKind::New | CallKind::NewSpread,
                        ..
                    })
                )
            })
        })
    })
}

impl<'m> Pta<'m> {
    /// Seed initial whole-module `(func, PackedCtx::NONE)` activations when
    /// `self.demand_base_ctx` is enabled (`config.harness_func == Some(hfunc)`).
    pub(super) fn seed_demand_whole_module_roots(&mut self, hfunc: FuncId, had_sliced_scans: bool) {
        let mut harness_direct_callees: HashSet<FuncId> = HashSet::new();
        if let Some(hfd) = self.module.func(hfunc) {
            for &b in &hfd.blocks {
                if let Some(bb) = self.module.block(b) {
                    for &iid in &bb.insts {
                        for &callee in self.base.callees_of_call_at(iid) {
                            harness_direct_callees.insert(callee);
                        }
                    }
                }
            }
        }
        self.activate(hfunc, PackedCtx::NONE);
        for &init_fid in self.links.init_order() {
            if !harness_direct_callees.contains(&init_fid) {
                self.activate(init_fid, PackedCtx::NONE);
            }
        }
        for (fi, fd) in self.module.functions.iter().enumerate() {
            if matches!(
                self.module.sym.resolve(fd.name),
                Some("func_main_0" | "<cctor>")
            ) {
                let fid = FuncId::new(fi as u32);
                if !harness_direct_callees.contains(&fid) {
                    self.activate(fid, PackedCtx::NONE);
                }
            }
        }

        if had_sliced_scans {
            self.replay_demand_escapes_after_promotion(hfunc);
        }
    }

    fn replay_demand_escapes_after_promotion(&mut self, hfunc: FuncId) {
        let prev_scanned: Vec<(FuncId, PackedCtx)> = self.scanned.iter().copied().collect();
        for (func, ctx) in prev_scanned {
            let is_harness = func == hfunc;
            let Some(blocks) = self.module.func(func).map(|fd| fd.blocks.clone()) else {
                continue;
            };
            for b in blocks {
                let Some(insts) = self.module.block(b).map(|bb| bb.insts.clone()) else {
                    continue;
                };
                for iid in insts {
                    if let Some(op) = self.module.inst(iid).map(|i| i.op.clone()) {
                        self.scan_demand_escape_inst(func, iid, ctx, is_harness, &op);
                    }
                }
            }
        }
        let mut mod_escapes: Vec<Obj> = Vec::new();
        for raw_pid in 0..self.graph.ptr_len() {
            let pid = super::graph::PtrId(raw_pid as u32);
            if self.graph.pts_is_empty_id(pid) {
                continue;
            }
            match self.graph.ptr(pid) {
                Ptr::Global(_) | Ptr::GlobalDynamic | Ptr::UnknownLexVar(_, _, _) => {
                    self.graph.push_pts_objs_id(pid, &mut mod_escapes);
                }
                Ptr::ModuleVar(cid, slot) => {
                    if !self.seal_internal_esm_exports
                        || self
                            .links
                            .is_module_slot_dynamically_imported(ModuleSlotRef {
                                class_id: cid,
                                slot,
                            })
                    {
                        self.graph.push_pts_objs_id(pid, &mut mod_escapes);
                    }
                }
                _ => {}
            }
        }
        for o in mod_escapes {
            self.activate_escaped_obj_deferred(o);
        }
        for grp in StorageCanaryGroup::ALL {
            if self.mega_storage_tainted[grp.idx()] {
                self.activate_mega_canary_deferred(grp);
            }
        }
        let prev_tainted: Vec<(InstId, PackedCtx)> = self.tainted_calls.iter().copied().collect();
        for (call, caller_ctx) in prev_tainted {
            self.activate_incomplete_call_targets(call, caller_ctx);
        }
        self.drain_fires();
    }

    /// Activate known base/PTA targets of an incomplete or partial call site at
    /// `PackedCtx::NONE` when running in demand-driven base-context mode.
    pub(super) fn activate_incomplete_call_targets(&mut self, call: InstId, caller_ctx: PackedCtx) {
        if !self.demand_base_ctx {
            return;
        }
        let is_super = matches!(
            self.module.inst(call).map(|i| &i.op),
            Some(Op::Call { kind, .. }) if is_super_call_kind(*kind)
        );
        let caller_fn = self
            .base
            .edge_at(call)
            .map(|e| e.caller)
            .or_else(|| self.links.inst_func(self.module, call));
        for &bc in self.base.callees_of_call_at(call) {
            if is_super && Some(bc) == caller_fn {
                continue;
            }
            if caller_ctx.is_none()
                && self.root_keep.is_none()
                && caller_fn.is_some_and(|cf| {
                    self.this_filter.is_protected_from_unrecorded_this_dispatch(
                        self.module,
                        cf,
                        call,
                        bc,
                    )
                })
            {
                continue;
            }
            self.activate(bc, PackedCtx::NONE);
        }
        if let Some(pta_callees) = self.call_targets.get(&(call, caller_ctx)).cloned() {
            for pc in pta_callees {
                self.activate(pc, PackedCtx::NONE);
            }
        }
    }

    /// Record attached getter/setter `FuncId`s on `loc` and activate them at
    /// `PackedCtx::NONE` if `loc` has already escaped.
    pub(super) fn note_loc_accessor_funcs(
        &mut self,
        loc: ObjLoc,
        getter: Option<FuncId>,
        setter: Option<FuncId>,
    ) {
        let already_escaped = self.demand_base_ctx && self.activation_escaped_locs.contains(&loc);
        for f in [getter, setter].into_iter().flatten() {
            let list = self.loc_accessor_funcs.entry(loc).or_default();
            if !list.contains(&f) {
                list.push(f);
            }
            if already_escaped {
                self.activate(f, PackedCtx::NONE);
            }
        }
    }

    /// Transitively mark `first_obj` and its public field objects host-tainted
    /// (`tainted_locs`) using an explicit workstack without recursion, and
    /// trigger `PackedCtx::NONE` callable activation when `demand_base_ctx` is set.
    pub(super) fn taint_escaped_obj_deferred(&mut self, first_obj: Obj) {
        if self.demand_base_ctx {
            self.activate_escaped_obj_deferred(first_obj);
        }
        let mut stack = vec![first_obj];
        while let Some(o) = stack.pop() {
            if matches!(
                o,
                Obj::Site {
                    site,
                    callable,
                    keyed: false,
                    ..
                } if callable.is_some()
                    && (self.class_sites.contains(&site)
                        || matches!(
                            self.module.inst(site).map(|i| &i.op),
                            Some(Op::Call {
                                kind: CallKind::New | CallKind::NewSpread,
                                ..
                            })
                        ))
            ) {
                continue;
            }
            match o.loc() {
                Some(loc) => {
                    if let Some(grp) = self.mega_canary_group(loc) {
                        self.enqueue_taint_mega_canary_into_stack(grp, &mut stack);
                        continue;
                    }
                    if !self.tainted_locs.insert(loc) {
                        continue;
                    }
                    self.drain_filter_this_wild_waiters(loc);
                    for slot in [Slot::Index, Slot::Dynamic] {
                        self.add_fact(Ptr::Field(loc, slot), Obj::Unknown);
                        let rearm = self.note_bucket_rearms(loc, slot);
                        for (rid, ro) in rearm.into_iter().rev() {
                            self.fire_stack.push(FireStep::Fire(rid, ro));
                        }
                    }
                    let mut field_slots: Vec<Slot> = self
                        .buckets
                        .get(&loc)
                        .map(|b| {
                            b.iter()
                                .copied()
                                .filter(|s| !matches!(s, Slot::Private(_)))
                                .collect()
                        })
                        .unwrap_or_default();
                    if self.wrapper_locs.contains(&loc) {
                        field_slots.push(Slot::ArkUiWrapperVal);
                    }
                    for slot in field_slots {
                        self.graph.push_pts_objs(Ptr::Field(loc, slot), &mut stack);
                    }
                }
                None => {
                    if matches!(o, Obj::GlobalThis) {
                        self.add_fact(Ptr::GlobalDynamic, Obj::Unknown);
                    }
                }
            }
        }
    }

    /// Transitively activate callables, classes, accessors, and public fields of
    /// `first_obj` at `PackedCtx::NONE` without polluting `tainted_locs` or
    /// seeding `Obj::Unknown` into `Slot::Index` / `Slot::Dynamic`.
    pub(super) fn activate_escaped_obj_deferred(&mut self, first_obj: Obj) {
        if !self.demand_base_ctx {
            return;
        }
        let mut stack = vec![first_obj];
        while let Some(o) = stack.pop() {
            // Must run BEFORE `activation_escaped_locs.insert(loc)` because pooled
            // `MethodRef` objects on the same literal/class share `ObjLoc::Site(iid, NONE)`.
            if let Obj::Site {
                site,
                ctx,
                callable,
                keyed,
            } = o
            {
                if let Some(cfid) = callable.to_opt() {
                    self.activate(cfid, PackedCtx::NONE);
                }
                if keyed
                    && self.class_sites.contains(&site)
                    && self.escaped_class_sites.insert((site, ctx))
                {
                    if let Some(Op::DefineClass(cls) | Op::DefineSendableClass(cls)) =
                        self.module.inst(site).map(|i| &i.op)
                    {
                        let ctor = cls.ctor;
                        let members = cls.members;
                        self.activate(ctor, PackedCtx::NONE);
                        let mfids = self.const_method_refs.get(self.module, members).to_vec();
                        for mfid in mfids {
                            self.activate(mfid, PackedCtx::NONE);
                        }
                    }
                    let accs: Vec<(Option<FuncId>, Option<FuncId>)> = self
                        .arkui
                        .accessors_of_class(site)
                        .iter()
                        .map(|a| (a.getter, a.setter))
                        .collect();
                    for (gf, sf) in accs {
                        if let Some(g) = gf {
                            self.activate(g, PackedCtx::NONE);
                        }
                        if let Some(s) = sf {
                            self.activate(s, PackedCtx::NONE);
                        }
                    }
                    stack.push(Obj::Proto(ObjLoc::ClassProto(site, ctx)));
                }
            }

            if matches!(
                o,
                Obj::Site {
                    site,
                    callable,
                    keyed: false,
                    ..
                } if callable.is_some()
                    && (self.class_sites.contains(&site)
                        || matches!(
                            self.module.inst(site).map(|i| &i.op),
                            Some(Op::Call {
                                kind: CallKind::New | CallKind::NewSpread,
                                ..
                            })
                        ))
            ) {
                continue;
            }
            let Some(loc) = o.loc() else {
                continue;
            };
            if let Some(grp) = self.mega_canary_group(loc) {
                self.enqueue_activate_mega_canary_into_stack(grp, &mut stack);
                continue;
            }
            if !self.activation_escaped_locs.insert(loc) {
                continue;
            }
            if let Some(afids) = self.loc_accessor_funcs.get(&loc).cloned() {
                for afid in afids {
                    self.activate(afid, PackedCtx::NONE);
                }
            }
            if let Some(cls_sites) = self.inst_classes.get(&loc).cloned() {
                for cls_site in cls_sites {
                    let mut cur = cls_site;
                    let mut depth = 0usize;
                    while depth < 32 {
                        depth += 1;
                        let accs: Vec<(Option<FuncId>, Option<FuncId>)> = self
                            .arkui
                            .accessors_of_class(cur)
                            .iter()
                            .map(|a| (a.getter, a.setter))
                            .collect();
                        for (gf, sf) in accs {
                            if let Some(g) = gf {
                                self.activate(g, PackedCtx::NONE);
                            }
                            if let Some(s) = sf {
                                self.activate(s, PackedCtx::NONE);
                            }
                        }
                        match self.class_super_sites.get(&cur).copied() {
                            Some(sup) => cur = sup,
                            None => break,
                        }
                    }
                }
            }

            let mut field_slots: Vec<Slot> = self
                .buckets
                .get(&loc)
                .map(|b| {
                    b.iter()
                        .copied()
                        .filter(|s| !matches!(s, Slot::Private(_)))
                        .collect()
                })
                .unwrap_or_default();
            if self.wrapper_locs.contains(&loc) {
                field_slots.push(Slot::ArkUiWrapperVal);
            }
            for slot in field_slots {
                self.graph.push_pts_objs(Ptr::Field(loc, slot), &mut stack);
            }
        }
    }

    /// Register per-instruction demand-escape handlers during `Pta::scan` when
    /// `self.demand_base_ctx` is active.
    pub(super) fn scan_demand_escape_inst(
        &mut self,
        func: FuncId,
        iid: InstId,
        ctx: PackedCtx,
        is_harness: bool,
        op: &Op,
    ) {
        let local = |v: ValueId| Ptr::Local(v, ctx);
        match op {
            Op::DefineClass(cls) | Op::DefineSendableClass(cls) => {
                let mfids = self
                    .const_method_refs
                    .get(self.module, cls.members)
                    .to_vec();
                for mfid in mfids {
                    if self.module.func(mfid).is_some_and(|mfd| {
                        matches!(mfd.kind, FunctionKind::Getter | FunctionKind::Setter)
                    }) && self
                        .arkui
                        .bridges_of_class(iid)
                        .iter()
                        .all(|b| b.getter != mfid && b.setter != Some(mfid))
                    {
                        self.activate(mfid, PackedCtx::NONE);
                    }
                }
            }
            Op::DefineGetterSetterByValue {
                obj,
                getter,
                setter,
                ..
            } => {
                let gf = PackedFunc::from_opt(callable_body(self.module, *getter));
                let sf = PackedFunc::from_opt(callable_body(self.module, *setter));
                if self.arkui.is_sealed_accessor_attach(iid) {
                    self.register(
                        local(*obj),
                        Handler::ActivateSealedAccessorIfOpen {
                            getter_ptr: local(*getter),
                            setter_ptr: local(*setter),
                            getter_fn: gf,
                            setter_fn: sf,
                        },
                    );
                } else {
                    for &v in [getter, setter] {
                        self.register(local(v), Handler::ActivateEscaped);
                    }
                    if let Some(g) = gf.to_opt() {
                        self.activate(g, PackedCtx::NONE);
                    }
                    if let Some(s) = sf.to_opt() {
                        self.activate(s, PackedCtx::NONE);
                    }
                }
            }
            Op::Call { args, kind, .. }
                if is_super_call_kind(*kind)
                    && self.external_super_ctors.contains(&func)
                    && *kind != CallKind::SuperForwardAllArgs =>
            {
                for &a in args {
                    self.register(local(a), Handler::ActivateEscaped);
                }
            }
            Op::Throw { value }
            | Op::NotifyConcurrentResult { value }
            | Op::SuspendGenerator { value, .. }
            | Op::CreateIterResultObj { value, .. }
            | Op::Await { value }
            | Op::AwaitUncaught { value, .. }
            | Op::AsyncResolve { value, .. }
            | Op::AsyncReject { value, .. }
            | Op::AsyncGeneratorResolve { value, .. }
            | Op::AsyncGeneratorReject { value, .. } => {
                self.register(local(*value), Handler::ActivateEscaped);
            }
            Op::Return { value: Some(rv) } if ctx.is_none() && !is_harness => {
                self.register(local(*rv), Handler::ActivateEscaped);
            }
            _ => {}
        }
    }

    /// Whether `Op::Call { callee, kind, args }` invokes one of the 8 unshadowed
    /// pure-primitive ECMAScript builtins (`Boolean`, `Array.isArray`,
    /// `Object.is`, `Number.{isNaN,isFinite,isInteger,isSafeInteger}`,
    /// `Date.now()`) that never invoke user getters/`valueOf`/`toString`/Proxy
    /// traps, never retain or mutate `this` or `args`, and always return a
    /// non-object primitive (`#98`).
    pub(super) fn is_unshadowed_pure_primitive_call(
        &self,
        callee: ValueId,
        kind: CallKind,
        args_len: usize,
    ) -> bool {
        if !matches!(kind, CallKind::Direct | CallKind::Dynamic)
            || self.global_dyn_written
            || self.pure_builtins.all_shadowed
        {
            return false;
        }
        if (self.pure_builtins.shadowed_roots & ROOT_BOOLEAN) == 0
            && must_be_single_builtin_root(self.module, callee, ROOT_BOOLEAN)
        {
            return true;
        }
        let cal_root = peel_movs(self.module, callee);
        let Some(ValueDef::Inst(load_iid)) = self.module.value(cal_root).map(|v| v.def) else {
            return false;
        };
        let (recv, method_sym) = match self.module.inst(load_iid).map(|i| &i.op) {
            Some(Op::LoadProp { object, name }) => (*object, *name),
            Some(Op::LoadPropDyn { object, key }) => {
                let Some(sym) = const_string_sym(self.module, *key) else {
                    return false;
                };
                (*object, sym)
            }
            _ => return false,
        };
        let (rbit, mbit, need_zero_args) = match self.module.sym.resolve(method_sym) {
            Some("isArray") => (ROOT_ARRAY, METH_IS_ARRAY, false),
            Some("is") => (ROOT_OBJECT, METH_IS, false),
            Some("isNaN") => (ROOT_NUMBER, METH_IS_NAN, false),
            Some("isFinite") => (ROOT_NUMBER, METH_IS_FINITE, false),
            Some("isInteger") => (ROOT_NUMBER, METH_IS_INTEGER, false),
            Some("isSafeInteger") => (ROOT_NUMBER, METH_IS_SAFE_INTEGER, false),
            Some("now") => (ROOT_DATE, METH_NOW, true),
            _ => return false,
        };
        if need_zero_args && args_len != 0 {
            return false;
        }
        (self.pure_builtins.shadowed_roots & rbit) == 0
            && (self.pure_builtins.shadowed_methods & mbit) == 0
            && must_be_single_builtin_root(self.module, recv, rbit)
    }

    /// Recognize unshadowed `0`- or `1`-arg `JSON.stringify(arg0)` during `scan`:
    /// `JSON.stringify` returns a primitive string (or `undefined`) and never
    /// retains `arg0` in host memory (`tainted_locs`), while soundly invoking any
    /// `toJSON` methods or own property getters reachable on `arg0`.
    pub(super) fn try_scan_unshadowed_json_stringify(
        &mut self,
        iid: InstId,
        ctx: PackedCtx,
        callee: ValueId,
        kind: CallKind,
        args: &[ValueId],
    ) -> bool {
        if !matches!(kind, CallKind::Direct | CallKind::Dynamic)
            || args.len() > 1
            || self.global_dyn_written
            || self.pure_builtins.all_shadowed
            || (self.pure_builtins.shadowed_roots & ROOT_JSON) != 0
            || (self.pure_builtins.shadowed_methods & METH_STRINGIFY) != 0
        {
            return false;
        }
        let cal_root = peel_movs(self.module, callee);
        let Some(ValueDef::Inst(load_iid)) = self.module.value(cal_root).map(|v| v.def) else {
            return false;
        };
        let (recv, method_sym) = match self.module.inst(load_iid).map(|i| &i.op) {
            Some(Op::LoadProp { object, name }) => (*object, *name),
            Some(Op::LoadPropDyn { object, key }) => {
                let Some(sym) = const_string_sym(self.module, *key) else {
                    return false;
                };
                (*object, sym)
            }
            _ => return false,
        };
        if self.module.sym.resolve(method_sym) != Some("stringify")
            || !must_be_single_builtin_root(self.module, recv, ROOT_JSON)
        {
            return false;
        }
        if let Some(&arg0) = args.first() {
            self.register(
                Ptr::Local(arg0, ctx),
                Handler::JsonStringifyVal {
                    call_site: iid,
                    caller_ctx: ctx,
                },
            );
        }
        true
    }

    fn may_be_proxy_obj(&self, o: Obj, loc: ObjLoc) -> bool {
        let Obj::Site { site, .. } = o else {
            return false;
        };
        if self.local_storage_locs.contains(&loc)
            || self.wrapper_locs.contains(&loc)
            || self.arkui.is_storage_api_call(site)
            || !self.inst_classes.get(&loc).is_none_or(BTreeSet::is_empty)
        {
            return false;
        }
        !matches!(
            self.module.inst(site).map(|i| &i.op),
            Some(
                Op::AllocObject { .. }
                    | Op::AllocArray { .. }
                    | Op::AllocClosure { .. }
                    | Op::DefineFunc { .. }
                    | Op::DefineClass(_)
                    | Op::DefineSendableClass(_)
                    | Op::CreateObjectWithExcludedKeys { .. }
                    | Op::GetUnmappedArgs
                    | Op::CopyRestArgs { .. }
            )
        )
    }

    /// Conservative linear check for whether a `"toJSON"` method/getter or own
    /// property getter `fid` can be soundly activated at `PackedCtx::COLLAPSED`
    /// with `this = Obj::Unknown` without traversing `mega_storage_locs`.
    fn func_is_stringify_hook_safe_without_recv(
        module: &Module,
        fid: FuncId,
        is_to_json_getter: bool,
    ) -> bool {
        let Some(fd) = module.func(fid) else {
            return false;
        };
        if fd.is_external || fd.blocks.is_empty() {
            return false;
        }
        let mut this_seeds: HashSet<ValueId> = HashSet::new();
        match frame_slots_of(module, fid) {
            Some(slots) if fd.params.len() >= slots.implicit_count() => {
                if let Some(this_idx) = slots.this_index() {
                    this_seeds.insert(fd.params[this_idx]);
                }
            }
            _ => {
                this_seeds.extend(fd.params.iter().copied());
            }
        }

        let mut uses_of: HashMap<ValueId, Vec<InstId>> = HashMap::new();
        let mut reads_this = false;
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else {
                return false;
            };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    return false;
                };
                if is_to_json_getter
                    && let Op::Return { value: Some(rv) } = &inst.op
                    && !definitely_not_callable(module, *rv)
                {
                    return false;
                }
                if !this_seeds.is_empty() {
                    inst.op.for_each_operand(|ov| {
                        if this_seeds.contains(&ov) {
                            reads_this = true;
                        }
                        uses_of.entry(ov).or_default().push(iid);
                    });
                }
            }
        }
        if !reads_this {
            return true;
        }

        let mut this_derived = this_seeds.clone();
        let mut stack: Vec<ValueId> = this_seeds.into_iter().collect();
        while let Some(v) = stack.pop() {
            if let Some(users) = uses_of.get(&v) {
                for &uiid in users {
                    if let Some(res) = module.inst(uiid).and_then(|i| i.result)
                        && !is_definitely_pure_primitive_val(module, res)
                        && this_derived.insert(res)
                    {
                        stack.push(res);
                    }
                }
            }
        }

        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else {
                return false;
            };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    return false;
                };
                match &inst.op {
                    Op::StoreProp { .. }
                    | Op::StoreOwnPropName { .. }
                    | Op::StorePropIdx { .. }
                    | Op::StoreOwnPropIdx { .. }
                    | Op::StorePropDyn { .. }
                    | Op::StoreOwnPropDyn { .. }
                    | Op::StoreSuper { .. }
                    | Op::StorePrivate { .. }
                    | Op::DefinePrivate { .. }
                    | Op::DefineMethod { .. }
                    | Op::DefineGetterSetterByValue { .. }
                    | Op::CopyDataProps { .. }
                    | Op::SetObjectWithProto { .. }
                    | Op::DeleteProp { .. }
                    | Op::StoreGlobal { .. }
                    | Op::StoreGlobalRecord { .. }
                    | Op::TryStoreGlobal { .. }
                    | Op::StoreModuleVar { .. }
                    | Op::PutLexVar { .. }
                    | Op::Call { .. }
                    | Op::Throw { .. }
                    | Op::Await { .. }
                    | Op::AwaitUncaught { .. }
                    | Op::SuspendGenerator { .. }
                    | Op::CreateIterResultObj { .. }
                    | Op::AsyncResolve { .. }
                    | Op::AsyncReject { .. }
                    | Op::AsyncGeneratorResolve { .. }
                    | Op::AsyncGeneratorReject { .. }
                    | Op::NotifyConcurrentResult { .. } => return false,
                    Op::Return { value: Some(rv) } if this_derived.contains(rv) => return false,
                    _ => {}
                }
            }
        }
        true
    }

    fn scan_func_stringify_hooks_only(&mut self, func: FuncId) -> (Vec<FuncId>, bool) {
        if !self.stringify_scanned_funcs.insert(func) {
            return (Vec::new(), false);
        }
        let Some(fd) = self.module.func(func) else {
            return (Vec::new(), false);
        };
        if fd.is_external || fd.blocks.is_empty() {
            return (Vec::new(), false);
        }
        let blocks = fd.blocks.clone();
        let mut newly_added: Vec<FuncId> = Vec::new();
        let mut became_hazardous = false;

        let add_hook = |this: &mut Self,
                        hfid: FuncId,
                        is_tj_getter: bool,
                        newly_added: &mut Vec<FuncId>,
                        became_hazardous: &mut bool| {
            let mut recheck = this.stringify_hook_funcs.insert(hfid);
            if is_tj_getter && this.stringify_to_json_getter_funcs.insert(hfid) {
                recheck = true;
            }
            if recheck {
                let tj_get = this.stringify_to_json_getter_funcs.contains(&hfid);
                if !Self::func_is_stringify_hook_safe_without_recv(this.module, hfid, tj_get) {
                    this.stringify_has_static_open_hazard = true;
                    *became_hazardous = true;
                } else {
                    newly_added.push(hfid);
                }
            }
        };

        for b in blocks {
            let Some(insts) = self.module.block(b).map(|bb| bb.insts.clone()) else {
                continue;
            };
            for iid in insts {
                let Some(op) = self.module.inst(iid).map(|i| i.op.clone()) else {
                    continue;
                };
                match &op {
                    Op::AllocObject { shape } => {
                        let mut c_stack = vec![*shape];
                        let mut c_seen = HashSet::new();
                        while let Some(cid) = c_stack.pop() {
                            if !c_seen.insert(cid) {
                                continue;
                            }
                            match self.module.consts.get(cid).cloned() {
                                Some(Const::ObjectLiteral { keys, values }) => {
                                    for (k_cid, v_cid) in keys.into_iter().zip(values) {
                                        let (k_is_tj, k_non_str) =
                                            match self.module.consts.get(k_cid) {
                                                Some(Const::String(sym)) => {
                                                    (self.to_json_syms.contains(sym), false)
                                                }
                                                _ => (false, true),
                                            };
                                        if let Some(&Const::MethodRef { func: mfid, kind }) =
                                            self.module.consts.get(v_cid)
                                        {
                                            let is_getter = kind == LitMethodKind::Getter
                                                || matches!(
                                                    self.module.func(mfid).map(|f| f.kind),
                                                    Some(FunctionKind::Getter)
                                                );
                                            if is_getter || k_is_tj || k_non_str {
                                                add_hook(
                                                    self,
                                                    mfid,
                                                    is_getter && (k_is_tj || k_non_str),
                                                    &mut newly_added,
                                                    &mut became_hazardous,
                                                );
                                            }
                                        }
                                        c_stack.push(v_cid);
                                        c_stack.push(k_cid);
                                    }
                                }
                                Some(Const::ArrayLiteral(items)) => {
                                    for ic in items {
                                        c_stack.push(ic);
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    Op::DefineClass(cls) | Op::DefineSendableClass(cls) => {
                        let methods = class_named_methods(self.module, cls);
                        for (sym, mfid, _is_static, _is_acc) in methods {
                            if self.to_json_syms.contains(&sym) {
                                let is_getter = matches!(
                                    self.module.func(mfid).map(|f| f.kind),
                                    Some(FunctionKind::Getter)
                                );
                                add_hook(
                                    self,
                                    mfid,
                                    is_getter,
                                    &mut newly_added,
                                    &mut became_hazardous,
                                );
                            }
                        }
                        let accs: Vec<(Sym, bool, Option<FuncId>)> = self
                            .arkui
                            .accessors_of_class(iid)
                            .iter()
                            .map(|a| (a.prop, a.is_static, a.getter))
                            .collect();
                        for (prop, is_static, getter) in accs {
                            if let Some(gfid) = getter {
                                let is_tj = self.to_json_syms.contains(&prop);
                                if is_tj || is_static {
                                    add_hook(
                                        self,
                                        gfid,
                                        is_tj,
                                        &mut newly_added,
                                        &mut became_hazardous,
                                    );
                                }
                            }
                        }
                    }
                    Op::StoreProp { name, value, .. }
                    | Op::StoreOwnPropName { name, value, .. }
                    | Op::StoreSuper {
                        key: SuperKey::Name(name),
                        value,
                        ..
                    } => {
                        if self.to_json_syms.contains(name) {
                            if let Some(mfid) = callable_body(self.module, *value) {
                                add_hook(
                                    self,
                                    mfid,
                                    false,
                                    &mut newly_added,
                                    &mut became_hazardous,
                                );
                            } else if !definitely_not_callable(self.module, *value) {
                                self.stringify_has_static_open_hazard = true;
                                became_hazardous = true;
                            }
                        }
                    }
                    Op::StorePropDyn { key, value, .. }
                    | Op::StoreOwnPropDyn { key, value, .. } => {
                        if let Some(ksym) = const_string_sym(self.module, *key)
                            && self.to_json_syms.contains(&ksym)
                        {
                            if let Some(mfid) = callable_body(self.module, *value) {
                                add_hook(
                                    self,
                                    mfid,
                                    false,
                                    &mut newly_added,
                                    &mut became_hazardous,
                                );
                            } else if !definitely_not_callable(self.module, *value) {
                                self.stringify_has_static_open_hazard = true;
                                became_hazardous = true;
                            }
                        }
                    }
                    Op::StoreSuper {
                        key: SuperKey::Dynamic(_),
                        value,
                        ..
                    } => {
                        if !definitely_not_callable(self.module, *value) {
                            self.stringify_has_static_open_hazard = true;
                            became_hazardous = true;
                        }
                    }
                    Op::DefineMethod {
                        name, func: mval, ..
                    } => {
                        if self.to_json_syms.contains(name) {
                            if let Some(mfid) = callable_body(self.module, *mval) {
                                add_hook(
                                    self,
                                    mfid,
                                    false,
                                    &mut newly_added,
                                    &mut became_hazardous,
                                );
                            } else {
                                self.stringify_has_static_open_hazard = true;
                                became_hazardous = true;
                            }
                        }
                    }
                    Op::DefineGetterSetterByValue { key, getter, .. } => {
                        let k_sym = const_string_sym(self.module, *key);
                        let is_tj = k_sym.is_none_or(|s| self.to_json_syms.contains(&s));
                        if !self.arkui.is_sealed_accessor_attach(iid) || is_tj {
                            if let Some(gfid) = callable_body(self.module, *getter) {
                                add_hook(
                                    self,
                                    gfid,
                                    is_tj,
                                    &mut newly_added,
                                    &mut became_hazardous,
                                );
                            } else if !definitely_not_callable(self.module, *getter) {
                                self.stringify_has_static_open_hazard = true;
                                became_hazardous = true;
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        (newly_added, became_hazardous)
    }

    fn activate_stringify_hook_without_recv_deferred(
        &mut self,
        group: StorageCanaryGroup,
        call_site: InstId,
        stringify_hid: u32,
        fid: FuncId,
    ) {
        let Some(fd) = self.module.func(fid) else {
            return;
        };
        if fd.is_external || fd.blocks.is_empty() {
            self.taint_mega_canary_deferred(group);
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
            if !self.is_base_slice_allowed(fid) && !self.try_record_dyn_hop(fid, next_hop) {
                self.hop_cut_fires
                    .insert((stringify_hid, Obj::Proto(group.top_loc(false))));
                self.taint_mega_canary_deferred(group);
                return;
            }
        }
        let params = fd.params.clone();
        self.activate(fid, PackedCtx::COLLAPSED);
        for p in params {
            self.add_fact(Ptr::Local(p, PackedCtx::COLLAPSED), Obj::Unknown);
        }
    }

    /// Record stringify hooks inside `func` upon its first scan, catching up any
    /// already-active mega-channel `JSON.stringify` sites.
    pub(super) fn note_scanned_func_stringify_hooks(&mut self, func: FuncId) {
        let (newly_added, became_hazardous) = self.scan_func_stringify_hooks_only(func);
        if !became_hazardous && newly_added.is_empty() {
            return;
        }
        let mut need_drain = false;
        for grp in StorageCanaryGroup::ALL {
            let Some((call_site, hid)) = self.mega_stringify_active[grp.idx()] else {
                continue;
            };
            if self.stringify_has_static_open_hazard {
                self.taint_mega_canary_deferred(grp);
                need_drain = true;
            } else {
                for &hfid in &newly_added {
                    self.activate_stringify_hook_without_recv_deferred(grp, call_site, hid, hfid);
                    need_drain = true;
                }
            }
        }
        if need_drain {
            self.drain_fires();
        }
    }

    /// Record a callable `cfid` stored into `Ptr::Field(_, Slot::Dynamic)` so
    /// mega-channel `JSON.stringify` checks and activates dynamic `"toJSON"` candidates.
    pub(super) fn note_dyn_slot_callable_deferred(&mut self, cfid: FuncId) {
        if !self.dyn_slot_callables.insert(cfid) {
            return;
        }
        let safe = Self::func_is_stringify_hook_safe_without_recv(self.module, cfid, false);
        if !safe {
            self.stringify_has_static_open_hazard = true;
        }
        for grp in StorageCanaryGroup::ALL {
            let Some((call_site, hid)) = self.mega_stringify_active[grp.idx()] else {
                continue;
            };
            if self.stringify_has_static_open_hazard {
                self.taint_mega_canary_deferred(grp);
            } else {
                self.activate_stringify_hook_without_recv_deferred(grp, call_site, hid, cfid);
            }
        }
    }

    fn fire_mega_stringify_canary(
        &mut self,
        id: u32,
        call_site: InstId,
        group: StorageCanaryGroup,
    ) {
        if self.mega_stringify_active[group.idx()].is_none() {
            self.mega_stringify_active[group.idx()] = Some((call_site, id));
        }
        if self.root_keep.is_some() && !self.stringify_sliced_all_checked {
            self.stringify_sliced_all_checked = true;
            let n_funcs = self.module.functions.len();
            for fi in 0..n_funcs {
                let _ = self.scan_func_stringify_hooks_only(FuncId::new(fi as u32));
            }
        }
        if self.stringify_has_static_open_hazard {
            self.taint_mega_canary_deferred(group);
            return;
        }
        let hooks: Vec<FuncId> = self
            .stringify_hook_funcs
            .iter()
            .chain(self.dyn_slot_callables.iter())
            .copied()
            .collect();
        for fid in hooks {
            if !Self::func_is_stringify_hook_safe_without_recv(
                self.module,
                fid,
                self.stringify_to_json_getter_funcs.contains(&fid),
            ) {
                self.stringify_has_static_open_hazard = true;
                self.taint_mega_canary_deferred(group);
                return;
            }
            self.activate_stringify_hook_without_recv_deferred(group, call_site, id, fid);
        }
    }

    /// Fire `Handler::JsonStringifyVal` on `o` inside `drain_fires` (zero recursion;
    /// cycle-guarded globally per `JSON.stringify` call site via `self.fired`).
    pub(super) fn fire_json_stringify_val(
        &mut self,
        id: u32,
        call_site: InstId,
        caller_ctx: PackedCtx,
        o: Obj,
    ) {
        if matches!(
            o,
            Obj::Site {
                site,
                callable,
                keyed: false,
                ..
            } if callable.is_some()
                && (self.class_sites.contains(&site)
                    || matches!(
                        self.module.inst(site).map(|i| &i.op),
                        Some(Op::Call {
                            kind: CallKind::New | CallKind::NewSpread,
                            ..
                        })
                    ))
        ) {
            return;
        }
        let Some(loc) = o.loc() else {
            return;
        };
        if let Some(grp) = self.mega_canary_group(loc) {
            self.fire_mega_stringify_canary(id, call_site, grp);
            return;
        }
        if self.pure_builtins.has_proxy_mention && self.may_be_proxy_obj(o, loc) {
            self.taint_escaped_obj_deferred(o);
            return;
        }
        self.dyn_loads_by_obj
            .entry(loc)
            .or_default()
            .insert((id, o));

        // 1. `GetV(o, "toJSON")`: own/prototype/static `toJSON` getters and data methods.
        let wire_tj_handlers = self.stringify_to_json_wired.insert((id, loc));
        let tj_syms = self.to_json_syms.clone();
        for tj_sym in tj_syms {
            let mut tj_getters: BTreeSet<FuncId> = BTreeSet::new();
            if let Some(&(Some(gfid), _)) = self.loc_accessors.get(&(loc, tj_sym)) {
                tj_getters.insert(gfid);
            } else if let Some(sites) = self.inst_classes.get(&loc).cloned() {
                for cls_site in sites {
                    if let Some(Err((Some(gfid), _))) =
                        self.resolve_class_inst_prop(cls_site, tj_sym)
                    {
                        tj_getters.insert(gfid);
                    }
                }
            } else if let Some((Some(gfid), _)) = self.static_accessor_for_class_loc(loc, tj_sym) {
                tj_getters.insert(gfid);
            }
            for gfid in tj_getters {
                self.invoke_stringify_getter_for_to_json(id, call_site, caller_ctx, gfid, o);
            }
            if wire_tj_handlers {
                self.register_deferred(
                    Ptr::Field(loc, Slot::Named(tj_sym)),
                    Handler::JsonStringifyToJson {
                        call_site,
                        caller_ctx,
                        recv_obj: o,
                        stringify_hid: id,
                    },
                );
            }
        }
        if self
            .buckets
            .get(&loc)
            .is_some_and(|b| b.contains(&Slot::Dynamic))
            && self.stringify_dyn_to_json_wired.insert((id, loc))
        {
            self.register_deferred(
                Ptr::Field(loc, Slot::Dynamic),
                Handler::JsonStringifyToJson {
                    call_site,
                    caller_ctx,
                    recv_obj: o,
                    stringify_hid: id,
                },
            );
        }

        // Per ECMA-262 `SerializeJSONProperty`: if `IsCallable(value)` is `true`,
        // `JSON.stringify` returns `undefined` without enumerating own properties.
        if matches!(o, Obj::Site { callable, .. } if callable.is_some()) {
            return;
        }

        // 2. Own enumerable getters attached to `loc`.
        let mut own_getters: BTreeSet<(Sym, FuncId)> = BTreeSet::new();
        for (&(acc_loc, prop), &(getter_opt, _)) in &self.loc_accessors {
            if acc_loc == loc
                && let Some(gfid) = getter_opt
            {
                own_getters.insert((prop, gfid));
            }
        }
        for (_prop, gfid) in own_getters {
            self.invoke_stringify_own_getter(id, gfid, o);
        }

        // 3. Public own data fields (plus reactive wrapper slot if `loc` is a wrapper).
        let mut slots: Vec<Slot> = self
            .buckets
            .get(&loc)
            .map(|b| {
                b.iter()
                    .copied()
                    .filter(|s| !matches!(s, Slot::Private(_) | Slot::ArkUiWrapperVal))
                    .collect()
            })
            .unwrap_or_default();
        if self.wrapper_locs.contains(&loc) {
            slots.push(Slot::ArkUiWrapperVal);
        }
        for slot in slots {
            self.attach_existing_handler_deferred(id, Ptr::Field(loc, slot));
        }
    }

    fn invoke_stringify_getter_for_to_json(
        &mut self,
        handler_id: u32,
        call_site: InstId,
        caller_ctx: PackedCtx,
        gfid: FuncId,
        recv_obj: Obj,
    ) {
        let Some(fd) = self.module.func(gfid) else {
            return;
        };
        if fd.is_external || fd.blocks.is_empty() {
            self.taint_escaped_obj_deferred(recv_obj);
            return;
        }
        if self.root_keep.is_some()
            && !self.is_base_slice_allowed(gfid)
            && !self.try_record_dyn_hop(gfid, 1)
        {
            self.hop_cut_fires.insert((handler_id, recv_obj));
            self.taint_escaped_obj_deferred(recv_obj);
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
            self.register_deferred(
                Ptr::Local(rv, g_ctx),
                Handler::JsonStringifyToJson {
                    call_site,
                    caller_ctx,
                    recv_obj,
                    stringify_hid: handler_id,
                },
            );
        }
    }

    fn invoke_stringify_own_getter(&mut self, stringify_hid: u32, gfid: FuncId, recv_obj: Obj) {
        let Some(fd) = self.module.func(gfid) else {
            return;
        };
        if fd.is_external || fd.blocks.is_empty() {
            self.taint_escaped_obj_deferred(recv_obj);
            return;
        }
        if self.root_keep.is_some()
            && !self.is_base_slice_allowed(gfid)
            && !self.try_record_dyn_hop(gfid, 1)
        {
            self.hop_cut_fires.insert((stringify_hid, recv_obj));
            self.taint_escaped_obj_deferred(recv_obj);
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
            self.attach_existing_handler_deferred(stringify_hid, Ptr::Local(rv, g_ctx));
        }
    }

    /// Fire `Handler::JsonStringifyToJson` when a value arrives on `recv_obj.toJSON`.
    pub(super) fn fire_json_stringify_to_json(
        &mut self,
        id: u32,
        call_site: InstId,
        _caller_ctx: PackedCtx,
        recv_obj: Obj,
        stringify_hid: u32,
        fn_obj: Obj,
    ) {
        match fn_obj {
            Obj::Unknown => {
                self.taint_escaped_obj_deferred(recv_obj);
            }
            Obj::Site { callable, .. } if callable.is_some() => {
                let Some(callee) = callable.to_opt() else {
                    return;
                };
                let Some(fd) = self.module.func(callee) else {
                    return;
                };
                if fd.is_external || fd.blocks.is_empty() {
                    self.taint_escaped_obj_deferred(recv_obj);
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
                    if !self.is_base_slice_allowed(callee)
                        && !self.try_record_dyn_hop(callee, next_hop)
                    {
                        self.hop_cut_fires.insert((id, fn_obj));
                        self.taint_escaped_obj_deferred(recv_obj);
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
                self.activate(callee, callee_ctx);
                match frame_slots_of(self.module, callee) {
                    Some(slots) if callee_params.len() >= slots.implicit_count() => {
                        if slots.func {
                            self.add_fact(Ptr::Local(callee_params[0], callee_ctx), fn_obj);
                        }
                        if let Some(this_idx) = slots.this_index() {
                            self.add_fact(
                                Ptr::Local(callee_params[this_idx], callee_ctx),
                                recv_obj,
                            );
                        }
                    }
                    _ => {
                        for &p in &callee_params {
                            self.add_fact(Ptr::Local(p, callee_ctx), recv_obj);
                        }
                    }
                }
                let returns = self.returns_of_func(callee);
                for rv in returns {
                    self.attach_existing_handler_deferred(
                        stringify_hid,
                        Ptr::Local(rv, callee_ctx),
                    );
                }
            }
            _ => {}
        }
    }
}
