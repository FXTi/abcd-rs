//! Builtin, ArkUI `ViewPU` / `ViewV2` SDK, `@Watch`, and `SubscriberManager`
//! non-mutating / non-escaping call classification for [`super::sealing`].

use std::collections::HashSet;

use abcd_ir::{CallKind, FuncId, InstId, Module, Op, Sym, ValueDef, ValueId};

use super::eval::is_fresh_plain_alloc_val;
use crate::callgraph::CallGraph;
use crate::callgraph::arkui_state::{ArkUiPropertyIndex, ViewRenderCall};
use crate::dataflow::callable::definitely_not_callable;
use crate::dataflow::heap::peel_movs;
use crate::dataflow::ifds::CallGraphOracle;

/// Whether `call_iid` is a modeled ArkUI SDK / `ViewPU` / `ViewV2` / `SubscriberManager`
/// call that does not escape receiver or argument instances to host mutators
/// (excluding dynamic-key `initParam` / `updateParam` with potentially callable values).
pub(super) fn is_non_mutating_arkui_call(
    module: &Module,
    arkui: &ArkUiPropertyIndex,
    call_iid: InstId,
) -> bool {
    if let Some(psc) = arkui.view_param_sync_call(call_iid) {
        return psc.prop.is_some() || definitely_not_callable(module, psc.value);
    }
    if arkui.wrapper_call(call_iid).is_some()
        || arkui.provide_call(call_iid).is_some()
        || arkui.get_raw_object_arg(call_iid).is_some()
        || arkui.is_root_registration_call(call_iid)
        || arkui.animate_to_call(call_iid).is_some()
        || arkui.lazy_foreach_call(call_iid).is_some()
        || arkui.is_polyfill_reflect_set(call_iid)
        || arkui.declare_watch_call(call_iid).is_some()
        || arkui.view_render_call(call_iid).is_some()
        || arkui.is_view_this_bookkeeping_call(call_iid)
        || arkui.is_view_cand_bookkeeping_call(call_iid)
        || arkui.is_subscriber_manager_get_call(call_iid)
        || arkui.sdk_super_method_call(call_iid).is_some()
        || arkui.is_storage_api_call(call_iid)
    {
        return true;
    }
    is_subscriber_manager_stub_noop_call(module, arkui, call_iid)
}

/// Whether `call_iid` is `SubscriberManager.Get().delete(...)` or `.id__(...)`.
pub(super) fn is_subscriber_manager_stub_noop_call(
    module: &Module,
    arkui: &ArkUiPropertyIndex,
    call_iid: InstId,
) -> bool {
    let Some(Op::Call {
        callee,
        this,
        kind: CallKind::Direct | CallKind::Dynamic,
        ..
    }) = module.inst(call_iid).map(|i| &i.op)
    else {
        return false;
    };
    let pcal = peel_movs(module, *callee);
    let Some(ValueDef::Inst(load_iid)) = module.value(pcal).map(|v| v.def) else {
        return false;
    };
    let Some(Op::LoadProp { object, name }) = module.inst(load_iid).map(|i| &i.op) else {
        return false;
    };
    if !arkui.is_subscriber_manager_noop_sym(*name) {
        return false;
    }
    let recv = peel_movs(module, *object);
    if !this.is_none_or(|t| peel_movs(module, t) == recv) {
        return false;
    }
    matches!(
        module.value(recv).map(|v| v.def),
        Some(ValueDef::Inst(sm_iid)) if arkui.is_subscriber_manager_get_call(sm_iid)
    )
}

/// Whether `v` (`val_cls` class constructor value) at `call_iid` is passed solely
/// as `args[1]` (`ViewClass`) of a modeled `this.observeComponentCreation*` call.
pub(super) fn is_safe_view_render_class_arg(
    module: &Module,
    arkui: &ArkUiPropertyIndex,
    call_iid: InstId,
    v: ValueId,
) -> bool {
    let Some(ViewRenderCall::ObserveComponent {
        view_class: Some(vc),
        ..
    }) = arkui.view_render_call(call_iid)
    else {
        return false;
    };
    let Some(Op::Call {
        callee, this, args, ..
    }) = module.inst(call_iid).map(|i| &i.op)
    else {
        return false;
    };
    *vc == v
        && *callee != v
        && *this != Some(v)
        && args.iter().enumerate().all(|(i, &av)| av != v || i == 1)
}

/// Whether `ov` at `call_iid` is the bound `this.<watchCb>` callback operand of
/// `this.declareWatch(prop, this.onChanged)` (invoked with `this = component`,
/// never torn off with an unbound `this`).
pub(super) fn is_bound_declare_watch_cb_operand(
    module: &Module,
    arkui: &ArkUiPropertyIndex,
    call_iid: InstId,
    ov: ValueId,
) -> bool {
    let Some(dc) = arkui.declare_watch_call(call_iid) else {
        return false;
    };
    if peel_movs(module, ov) != peel_movs(module, dc.cb) {
        return false;
    }
    let pov = peel_movs(module, ov);
    let Some(ValueDef::Inst(load_iid)) = module.value(pov).map(|v| v.def) else {
        return false;
    };
    let Some(Op::LoadProp { object, .. }) = module.inst(load_iid).map(|i| &i.op) else {
        return false;
    };
    peel_movs(module, *object) == peel_movs(module, dc.recv)
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks unshadowed global builtin callee shape and call-site operands without allocation"
)]
pub(super) fn is_non_mutating_clean_builtin_call(
    module: &Module,
    global_written_syms: &HashSet<Sym>,
    shadowed_clean_builtin_props: &HashSet<Sym>,
    has_dyn_global_store: bool,
    peeled_callee: ValueId,
    kind: CallKind,
    args_len: usize,
    rv_aliases: &HashSet<ValueId>,
    raw_callee: ValueId,
) -> bool {
    if has_dyn_global_store
        || !matches!(kind, CallKind::Direct | CallKind::Dynamic)
        || rv_aliases.contains(&raw_callee)
        || rv_aliases.contains(&peeled_callee)
    {
        return false;
    }
    let Some(ValueDef::Inst(ciid)) = module.value(peeled_callee).map(|v| v.def) else {
        return false;
    };
    match module.inst(ciid).map(|i| &i.op) {
        Some(Op::TryGetGlobal { name: gname, .. }) => {
            !global_written_syms.contains(gname) && module.sym.resolve(*gname) == Some("Boolean")
        }
        Some(Op::LoadProp { object, name }) => {
            let pobj = peel_movs(module, *object);
            let Some(ValueDef::Inst(oiid)) = module.value(pobj).map(|v| v.def) else {
                return false;
            };
            if matches!(module.inst(oiid).map(|i| &i.op), Some(Op::LoadGlobalObject)) {
                return !global_written_syms.contains(name)
                    && module.sym.resolve(*name) == Some("Boolean");
            }
            if shadowed_clean_builtin_props.contains(name) {
                return false;
            }
            let Some(method_name) = module.sym.resolve(*name) else {
                return false;
            };
            let root_sym = match module.inst(oiid).map(|i| &i.op) {
                Some(Op::TryGetGlobal { name: gname, .. }) => *gname,
                Some(Op::LoadProp {
                    object: gobj,
                    name: gname,
                }) => {
                    let pg = peel_movs(module, *gobj);
                    if !matches!(
                        module.value(pg).and_then(|v| match v.def {
                            ValueDef::Inst(gi) => module.inst(gi).map(|i| &i.op),
                            _ => None,
                        }),
                        Some(Op::LoadGlobalObject)
                    ) {
                        return false;
                    }
                    *gname
                }
                _ => return false,
            };
            if global_written_syms.contains(&root_sym) {
                return false;
            }
            match module.sym.resolve(root_sym) {
                Some("console") => {
                    matches!(method_name, "log" | "info" | "warn" | "error" | "debug")
                }
                Some("JSON") => method_name == "stringify",
                Some("Object") => matches!(
                    method_name,
                    "keys" | "values" | "entries" | "is" | "hasOwn" | "getOwnPropertyNames"
                ),
                Some("Array") => method_name == "isArray",
                Some("Number") => matches!(
                    method_name,
                    "isNaN" | "isFinite" | "isInteger" | "isSafeInteger"
                ),
                Some("Date") => method_name == "now" && args_len == 0,
                Some("ViewPU" | "View" | "ViewV2" | "BaseCustomDialog") => {
                    matches!(method_name, "create" | "loadDocument")
                }
                Some("Context") => {
                    matches!(method_name, "animateTo" | "animateToImmediately") && args_len == 2
                }
                Some("LazyForEach") => method_name == "create" && args_len >= 4,
                Some("SubscriberManager") => method_name == "Get" && args_len == 0,
                Some("Math") => true,
                _ => false,
            }
        }
        _ => false,
    }
}

pub(super) fn func_escaped_as_val_for_ret(
    module: &Module,
    fid: FuncId,
    callgraph: &CallGraph,
) -> bool {
    callgraph.callers_of(fid).is_empty()
        && !matches!(
            module.func(fid).and_then(|fd| module.sym.resolve(fd.name)),
            Some("func_main_0" | "<cctor>")
        )
}

#[expect(
    clippy::too_many_arguments,
    reason = "borrows Pass-3 ArkUI and global/builtin shadowing state when checking caller result escape"
)]
pub(super) fn caller_escapes_call_result(
    module: &Module,
    arkui: &ArkUiPropertyIndex,
    callgraph: &CallGraph,
    global_written_syms: &HashSet<Sym>,
    shadowed_clean_builtin_props: &HashSet<Sym>,
    has_dyn_global_store: bool,
    caller_fn: FuncId,
    call_iid: InstId,
) -> bool {
    let Some(res_v) = module.inst(call_iid).and_then(|i| i.result) else {
        return false;
    };
    let Some(fd) = module.func(caller_fn) else {
        return true;
    };
    let mut aliases: HashSet<ValueId> = HashSet::from([res_v]);
    for &b in &fd.blocks {
        let Some(bb) = module.block(b) else { continue };
        for &iid in &bb.insts {
            if let Some(inst) = module.inst(iid)
                && let Some(r) = inst.result
            {
                let hit = match &inst.op {
                    Op::Mov { src } => aliases.contains(src),
                    Op::Phi { entries } => entries.iter().any(|(_, inc)| aliases.contains(inc)),
                    _ => false,
                };
                if hit {
                    aliases.insert(r);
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
            match &inst.op {
                Op::Call {
                    callee,
                    this,
                    args,
                    kind,
                } => {
                    if is_non_mutating_arkui_call(module, arkui, iid) {
                        continue;
                    }
                    let uses_res = aliases.contains(callee)
                        || this.is_some_and(|t| aliases.contains(&t))
                        || args.iter().any(|a| aliases.contains(a));
                    if uses_res
                        && (!callgraph
                            .edge_at(iid)
                            .is_some_and(|e| e.resolution_complete)
                            || callgraph.callees_of_call_at(iid).is_empty())
                        && !is_non_mutating_clean_builtin_call(
                            module,
                            global_written_syms,
                            shadowed_clean_builtin_props,
                            has_dyn_global_store,
                            peel_movs(module, *callee),
                            *kind,
                            args.len(),
                            &aliases,
                            *callee,
                        )
                    {
                        return true;
                    }
                }
                Op::StoreProp { object, value, .. }
                | Op::StoreOwnPropName { object, value, .. }
                | Op::StorePropIdx { object, value, .. }
                | Op::StoreOwnPropIdx { object, value, .. }
                | Op::StorePropDyn { object, value, .. }
                | Op::StoreOwnPropDyn { object, value, .. }
                    if aliases.contains(value) && !is_fresh_plain_alloc_val(module, *object) =>
                {
                    return true;
                }
                _ => {}
            }
        }
    }
    false
}
