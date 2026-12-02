//! Whole-module PTA-backed mutator target collection for Pass 3 `class_inst_sealed`
//! in [`super::sealing`] (`#97`, `#104`).

use std::collections::{HashSet, VecDeque};

use erek_ir::op::SuperKey;
use erek_ir::{CallKind, FuncId, InstId, Module, Op, Sym, ValueDef, ValueId};

use super::ClosedDispatchOracle;
use super::eval::{ClosedClassInfo, is_fresh_plain_alloc_val, is_object_or_reflect_global};
use crate::callgraph::CallGraph;
use crate::callgraph::reactive::ReactiveModelIndex;
use crate::dataflow::callable::{
    FuncBitSet, ParamBinding, classify_dyn_prop_key, definitely_not_callable, param_binding,
};
use crate::dataflow::heap::{FieldKey, peel_movs};
use crate::dataflow::ifds::CallGraphOracle;
use crate::module_link::{ModuleLinkTable, ModuleSlotRef};

/// Walk backward from `start_fn` along `callgraph.callers_of(...)` using an
/// explicit BFS queue (zero recursion) and mark every reachable constructor
/// (`ctor_owner`) or instance method (`method_owner == Some((cidx, false))`)
/// class for deferred instance unsealing.
///
/// Shares `cone_unsealed_funcs` across the whole `compute_pta_mutated_sites`
/// pass so overlapping caller cones across many dead functions run in
/// `O(V + E)` total work.
#[expect(
    clippy::too_many_arguments,
    reason = "borrows callgraph/link/owner slices and shared cycle-guard bitset"
)]
fn unseal_caller_cone_classes(
    start_fn: FuncId,
    callgraph: &CallGraph,
    links: &ModuleLinkTable,
    module: &Module,
    ctor_owner: &[Option<u32>],
    method_owner: &[Option<(u32, bool)>],
    cone_unsealed_funcs: &mut FuncBitSet,
    deferred_unseal_classes: &mut Vec<u32>,
) {
    if !cone_unsealed_funcs.set(start_fn.index()) {
        return;
    }
    let mut queue = VecDeque::from([start_fn]);
    while let Some(f) = queue.pop_front() {
        let fi = f.index();
        if let Some(cidx) = ctor_owner.get(fi).copied().flatten() {
            deferred_unseal_classes.push(cidx);
        }
        if let Some((cidx, false)) = method_owner.get(fi).copied().flatten() {
            deferred_unseal_classes.push(cidx);
        }
        for &ciid in callgraph.callers_of(f) {
            if let Some(cf) = links.inst_func(module, ciid)
                && cone_unsealed_funcs.set(cf.index())
            {
                queue.push_back(cf);
            }
        }
    }
}

pub(super) fn is_proxy_callee(module: &Module, object: ValueId, name: Sym) -> bool {
    let po = peel_movs(module, object);
    let Some(ValueDef::Inst(oiid)) = module.value(po).map(|v| v.def) else {
        return false;
    };
    match (module.inst(oiid).map(|i| &i.op), module.sym.resolve(name)) {
        (Some(Op::LoadGlobalObject), Some("Proxy")) => true,
        (Some(Op::TryGetGlobal { name: gname, .. }), Some("revocable")) => {
            module.sym.resolve(*gname) == Some("Proxy")
        }
        (
            Some(Op::LoadProp {
                object: gobj,
                name: gname,
            }),
            Some("revocable"),
        ) => {
            module.sym.resolve(*gname) == Some("Proxy")
                && matches!(
                    module
                        .value(peel_movs(module, *gobj))
                        .and_then(|v| match v.def {
                            ValueDef::Inst(gi) => module.inst(gi).map(|i| &i.op),
                            _ => None,
                        }),
                    Some(Op::LoadGlobalObject)
                )
        }
        _ => false,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "borrows Pass-3 structural tables to compute whole-module PTA mutator targets"
)]
pub(super) fn compute_pta_mutated_sites(
    module: &Module,
    links: &ModuleLinkTable,
    reactive: &ReactiveModelIndex,
    callgraph: &CallGraph,
    oracle: &dyn ClosedDispatchOracle,
    class_attach_insts: &HashSet<InstId>,
    this_param_of: &[Option<ValueId>],
    ctor_owner: &[Option<u32>],
    method_owner: &[Option<(u32, bool)>],
    func_sync_returns: &[Vec<ValueId>],
    classes: &mut [ClosedClassInfo],
) -> Option<HashSet<InstId>> {
    oracle.site_may_escape_to_host(InstId::new(0))?;

    let n_funcs = module.functions.len();
    let mut func_known_valid = vec![false; n_funcs];
    for (fi, fd) in module.functions.iter().enumerate() {
        if fd.is_external || fd.blocks.is_empty() {
            continue;
        }
        let probe_val = fd.params.first().copied().or_else(|| {
            fd.blocks.iter().find_map(|&b| {
                module
                    .block(b)?
                    .insts
                    .iter()
                    .find_map(|&iid| module.inst(iid)?.result)
            })
        });
        if let Some(pv) = probe_val {
            func_known_valid[fi] = oracle
                .known_sites_ignoring_unknown(pv, InstId::new(0))
                .is_some();
        }
    }

    let mut mutator_targets: Vec<(FuncId, InstId, ValueId)> = Vec::new();
    let mut spread_mutator_args: Vec<(FuncId, InstId, ValueId)> = Vec::new();
    for (fi, fd) in module.functions.iter().enumerate() {
        if fd.blocks.is_empty() {
            continue;
        }
        let fid = FuncId::new(fi as u32);
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                if class_attach_insts.contains(&iid) || reactive.is_polyfill_reflect_set(iid) {
                    continue;
                }
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::StoreProp { object, name, .. }
                    | Op::StoreOwnPropName { object, name, .. }
                    | Op::DefineMethod { object, name, .. } => {
                        if module.sym.resolve(*name) == Some("__proto__")
                            && !is_fresh_plain_alloc_val(module, *object)
                        {
                            mutator_targets.push((fid, iid, *object));
                        }
                    }
                    Op::StorePropDyn { object, key, value }
                    | Op::StoreOwnPropDyn {
                        object, key, value, ..
                    } => {
                        let fk = classify_dyn_prop_key(module, *key);
                        let proto_write = matches!(
                            fk,
                            FieldKey::Named(name) if module.sym.resolve(name) == Some("__proto__")
                        );
                        if !is_fresh_plain_alloc_val(module, *object)
                            && (proto_write
                                || (fk == FieldKey::AnyDynamic
                                    && !definitely_not_callable(module, *value)))
                        {
                            mutator_targets.push((fid, iid, *object));
                        }
                    }
                    Op::StoreSuper {
                        key: SuperKey::Dynamic(_),
                        this_value,
                        value,
                    } => {
                        if !definitely_not_callable(module, *value) {
                            mutator_targets.push((fid, iid, *this_value));
                        }
                    }
                    Op::CopyDataProps { dst, .. }
                    | Op::DefineGetterSetterByValue { obj: dst, .. }
                    | Op::SetObjectWithProto { obj: dst, .. } => {
                        if !is_fresh_plain_alloc_val(module, *dst) {
                            mutator_targets.push((fid, iid, *dst));
                        }
                    }
                    Op::Call {
                        callee,
                        this,
                        args,
                        kind,
                    } => {
                        if let Some(psc) = reactive.view_param_sync_call(iid) {
                            if psc.prop.is_none()
                                && !definitely_not_callable(module, psc.value)
                                && !is_fresh_plain_alloc_val(module, psc.recv)
                            {
                                mutator_targets.push((fid, iid, psc.recv));
                            }
                            continue;
                        }
                        let pcal = peel_movs(module, *callee);
                        let Some(ValueDef::Inst(ciid)) = module.value(pcal).map(|v| v.def) else {
                            continue;
                        };
                        let is_first_arg_mutator = match module.inst(ciid).map(|i| &i.op) {
                            Some(Op::LoadProp { name, .. })
                                if matches!(
                                    module.sym.resolve(*name),
                                    Some("defineProperty" | "defineProperties" | "setPrototypeOf")
                                ) =>
                            {
                                true
                            }
                            Some(Op::LoadProp { object, name })
                                if matches!(module.sym.resolve(*name), Some("assign" | "set"))
                                    && is_object_or_reflect_global(module, *object) =>
                            {
                                true
                            }
                            Some(Op::LoadProp { object, name })
                                if is_proxy_callee(module, *object, *name) =>
                            {
                                true
                            }
                            Some(Op::TryGetGlobal { name, .. })
                                if module.sym.resolve(*name) == Some("Proxy") =>
                            {
                                true
                            }
                            _ => false,
                        };
                        if is_first_arg_mutator {
                            if args.is_empty() {
                                continue;
                            }
                            if matches!(kind, CallKind::Apply | CallKind::NewSpread) {
                                spread_mutator_args.push((fid, iid, args[0]));
                                continue;
                            }
                            if !is_fresh_plain_alloc_val(module, args[0]) {
                                mutator_targets.push((fid, iid, args[0]));
                            }
                            continue;
                        }
                        if let Some(Op::LoadProp { name, .. }) = module.inst(ciid).map(|i| &i.op)
                            && matches!(
                                module.sym.resolve(*name),
                                Some("__defineGetter__" | "__defineSetter__")
                            )
                        {
                            let Some(recv) = *this else {
                                continue;
                            };
                            if !is_fresh_plain_alloc_val(module, recv) {
                                mutator_targets.push((fid, iid, recv));
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    let mut pta_mutated_sites: HashSet<InstId> = HashSet::new();
    let mut deferred_unseal_classes: Vec<u32> = Vec::new();
    let mut cone_unsealed_funcs = FuncBitSet::new(n_funcs);
    let mut seen_spread_containers: HashSet<InstId> = HashSet::new();

    // Expand `CallKind::Apply` / `CallKind::NewSpread` mutators (e.g. TypeScript's
    // `__assign` helper `Object.assign.apply(this, arguments)`):
    // - In `PtaSolver`, these calls go through `tainted_calls`, marking all element
    //   objects in `tainted_locs` (`site_may_escape_to_host == Some(true)`).
    // - If `sfid` was not scanned by PTA, unseal its backward caller cone.
    // - If `sfid` was scanned, also trace `GetUnmappedArgs` / `CopyRestArgs` /
    //   `AllocArray` element origins as defense-in-depth (covering `LifecycleHarness`
    //   component `New` sites and uncalled methods calling scanned `__assign`).
    while let Some((sfid, siid, arr_val)) = spread_mutator_args.pop() {
        let Some(arr_sites) = oracle.known_sites_ignoring_unknown(arr_val, siid) else {
            unseal_caller_cone_classes(
                sfid,
                callgraph,
                links,
                module,
                ctor_owner,
                method_owner,
                &mut cone_unsealed_funcs,
                &mut deferred_unseal_classes,
            );
            continue;
        };
        for arr_site in arr_sites.iter() {
            if !seen_spread_containers.insert(arr_site) {
                continue;
            }
            let Some(afn) = links.inst_func(module, arr_site) else {
                continue;
            };
            match module.inst(arr_site).map(|i| &i.op) {
                Some(Op::GetUnmappedArgs | Op::CopyRestArgs { .. }) => {
                    let skip = match module.inst(arr_site).map(|i| &i.op) {
                        Some(Op::CopyRestArgs { start_index }) => *start_index as usize,
                        _ => 0,
                    };
                    for &ciid in callgraph.callers_of(afn) {
                        let Some(cf) = links.inst_func(module, ciid) else {
                            continue;
                        };
                        match module.inst(ciid).map(|i| &i.op) {
                            Some(Op::Call {
                                args: cargs,
                                kind: CallKind::Direct | CallKind::Dynamic | CallKind::New,
                                ..
                            }) => {
                                if let Some(&arg0) = cargs.get(skip)
                                    && !is_fresh_plain_alloc_val(module, arg0)
                                {
                                    mutator_targets.push((cf, ciid, arg0));
                                }
                            }
                            Some(Op::Call {
                                args: cargs,
                                kind: CallKind::Apply | CallKind::NewSpread | CallKind::SuperSpread,
                                ..
                            }) if skip == 0 => {
                                if let Some(&nested_arr) = cargs.first() {
                                    spread_mutator_args.push((cf, ciid, nested_arr));
                                }
                            }
                            _ => {
                                if !func_known_valid.get(cf.index()).copied().unwrap_or(false) {
                                    unseal_caller_cone_classes(
                                        cf,
                                        callgraph,
                                        links,
                                        module,
                                        ctor_owner,
                                        method_owner,
                                        &mut cone_unsealed_funcs,
                                        &mut deferred_unseal_classes,
                                    );
                                }
                            }
                        }
                    }
                }
                Some(Op::AllocArray { .. }) => {
                    let Some(arr_res) = module.inst(arr_site).and_then(|i| i.result) else {
                        continue;
                    };
                    let Some(afd) = module.func(afn) else {
                        continue;
                    };
                    for &ab in &afd.blocks {
                        let Some(abb) = module.block(ab) else {
                            continue;
                        };
                        for &st_iid in &abb.insts {
                            let Some(st_inst) = module.inst(st_iid) else {
                                continue;
                            };
                            match &st_inst.op {
                                Op::StorePropIdx { object, value, .. }
                                | Op::StoreOwnPropIdx { object, value, .. }
                                | Op::StorePropDyn { object, value, .. }
                                | Op::StoreOwnPropDyn { object, value, .. }
                                    if peel_movs(module, *object) == arr_res =>
                                {
                                    if !is_fresh_plain_alloc_val(module, *value) {
                                        mutator_targets.push((afn, st_iid, *value));
                                    }
                                }
                                Op::ArraySpread { dst, src, .. }
                                    if peel_movs(module, *dst) == arr_res =>
                                {
                                    spread_mutator_args.push((afn, st_iid, *src));
                                }
                                Op::Call {
                                    this: Some(t),
                                    args: cargs,
                                    ..
                                } if peel_movs(module, *t) == arr_res => {
                                    for &ca in cargs {
                                        if !is_fresh_plain_alloc_val(module, ca) {
                                            mutator_targets.push((afn, st_iid, ca));
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    let mut trace_stack: Vec<(FuncId, ValueId)> = Vec::new();
    let mut trace_seen: HashSet<(FuncId, ValueId)> = HashSet::new();

    for (mut_fn, mut_iid, target_val) in mutator_targets {
        trace_stack.clear();
        trace_seen.clear();

        if let Some(sites) = oracle.known_sites_ignoring_unknown(target_val, mut_iid) {
            pta_mutated_sites.extend(sites.iter());
            // Also bridge any unscanned dead callers (e.g. an uncalled `onActive()`
            // invoking a scanned `merge(this, evil)` helper) without touching scanned callers.
            let callers = callgraph.callers_of(mut_fn);
            if callers.iter().all(|&ciid| {
                links
                    .inst_func(module, ciid)
                    .is_none_or(|cf| func_known_valid.get(cf.index()).copied().unwrap_or(false))
            }) {
                continue;
            }
            let pv = peel_movs(module, target_val);
            let mapped_arg = match module.value(pv).map(|v| v.def) {
                Some(ValueDef::Param(pi)) => match param_binding(module, mut_fn) {
                    ParamBinding::Precise { formal_base, .. } => {
                        (pi as usize).checked_sub(formal_base)
                    }
                    ParamBinding::OverApproxAll => None,
                },
                _ => None,
            };
            for &ciid in callers {
                let Some(cf) = links.inst_func(module, ciid) else {
                    continue;
                };
                if func_known_valid.get(cf.index()).copied().unwrap_or(false) {
                    continue;
                }
                match (mapped_arg, module.inst(ciid).map(|i| &i.op)) {
                    (
                        Some(arg_idx),
                        Some(Op::Call {
                            args,
                            kind: CallKind::Direct | CallKind::Dynamic | CallKind::New,
                            ..
                        }),
                    ) => {
                        if let Some(&av) = args.get(arg_idx) {
                            trace_stack.push((cf, av));
                        }
                    }
                    _ => {
                        unseal_caller_cone_classes(
                            cf,
                            callgraph,
                            links,
                            module,
                            ctor_owner,
                            method_owner,
                            &mut cone_unsealed_funcs,
                            &mut deferred_unseal_classes,
                        );
                    }
                }
            }
            if trace_stack.is_empty() {
                continue;
            }
        } else {
            // `mut_fn` was not scanned by whole-module PTA (dead/uncalled function in
            // `LifecycleHarness` mode): trace local/interprocedural origins to catch uncalled
            // methods like `onActive()`, falling back to `unseal_caller_cone_classes`.
            trace_stack.push((mut_fn, target_val));
        }

        while let Some((cur_fn, cur_val)) = trace_stack.pop() {
            let pv = peel_movs(module, cur_val);
            if !trace_seen.insert((cur_fn, pv)) {
                continue;
            }
            if trace_seen.len() > 64 {
                unseal_caller_cone_classes(
                    cur_fn,
                    callgraph,
                    links,
                    module,
                    ctor_owner,
                    method_owner,
                    &mut cone_unsealed_funcs,
                    &mut deferred_unseal_classes,
                );
                while let Some((rem_fn, _)) = trace_stack.pop() {
                    unseal_caller_cone_classes(
                        rem_fn,
                        callgraph,
                        links,
                        module,
                        ctor_owner,
                        method_owner,
                        &mut cone_unsealed_funcs,
                        &mut deferred_unseal_classes,
                    );
                }
                break;
            }
            if let Some(sites) = oracle.known_sites_ignoring_unknown(pv, mut_iid) {
                pta_mutated_sites.extend(sites.iter());
                continue;
            }
            match module.value(pv).map(|v| v.def) {
                None | Some(ValueDef::Const(_)) => {}
                Some(ValueDef::ExceptionParam(_)) => {
                    unseal_caller_cone_classes(
                        cur_fn,
                        callgraph,
                        links,
                        module,
                        ctor_owner,
                        method_owner,
                        &mut cone_unsealed_funcs,
                        &mut deferred_unseal_classes,
                    );
                }
                Some(ValueDef::Param(pi)) => {
                    if this_param_of.get(cur_fn.index()).copied().flatten() == Some(pv) {
                        if let Some(cidx) = ctor_owner.get(cur_fn.index()).copied().flatten() {
                            deferred_unseal_classes.push(cidx);
                            continue;
                        }
                        if let Some((cidx, false)) =
                            method_owner.get(cur_fn.index()).copied().flatten()
                        {
                            deferred_unseal_classes.push(cidx);
                            continue;
                        }
                    }
                    let callers = callgraph.callers_of(cur_fn);
                    if callers.is_empty() {
                        continue;
                    }
                    let ParamBinding::Precise { formal_base, .. } = param_binding(module, cur_fn)
                    else {
                        unseal_caller_cone_classes(
                            cur_fn,
                            callgraph,
                            links,
                            module,
                            ctor_owner,
                            method_owner,
                            &mut cone_unsealed_funcs,
                            &mut deferred_unseal_classes,
                        );
                        continue;
                    };
                    let Some(arg_idx) = (pi as usize).checked_sub(formal_base) else {
                        unseal_caller_cone_classes(
                            cur_fn,
                            callgraph,
                            links,
                            module,
                            ctor_owner,
                            method_owner,
                            &mut cone_unsealed_funcs,
                            &mut deferred_unseal_classes,
                        );
                        continue;
                    };
                    for &ciid in callers {
                        let Some(cf) = links.inst_func(module, ciid) else {
                            continue;
                        };
                        match module.inst(ciid).map(|i| &i.op) {
                            Some(Op::Call {
                                args,
                                kind: CallKind::Direct | CallKind::Dynamic | CallKind::New,
                                ..
                            }) => {
                                if let Some(&av) = args.get(arg_idx) {
                                    trace_stack.push((cf, av));
                                }
                            }
                            _ => {
                                unseal_caller_cone_classes(
                                    cf,
                                    callgraph,
                                    links,
                                    module,
                                    ctor_owner,
                                    method_owner,
                                    &mut cone_unsealed_funcs,
                                    &mut deferred_unseal_classes,
                                );
                            }
                        }
                    }
                }
                Some(ValueDef::Inst(viid)) => match module.inst(viid).map(|i| &i.op) {
                    Some(Op::Phi { entries }) => {
                        for &(_, inc) in entries {
                            trace_stack.push((cur_fn, inc));
                        }
                    }
                    Some(Op::Call {
                        kind: CallKind::New | CallKind::NewSpread,
                        ..
                    }) => {
                        pta_mutated_sites.insert(viid);
                    }
                    Some(
                        Op::AllocObject { .. }
                        | Op::AllocArray { .. }
                        | Op::CreateObjectWithExcludedKeys { .. }
                        | Op::LoadConst(_),
                    ) => {}
                    Some(Op::Call { .. })
                        if callgraph
                            .edge_at(viid)
                            .is_some_and(|e| e.resolution_complete) =>
                    {
                        for &cf in callgraph.callees_of_call_at(viid) {
                            if let Some(rets) = func_sync_returns.get(cf.index()) {
                                for &rv in rets {
                                    trace_stack.push((cf, rv));
                                }
                            }
                        }
                    }
                    Some(Op::LoadModuleVar { index, kind }) => {
                        if let Some(fcid) = links.func_class(cur_fn) {
                            if kind.is_local() {
                                let sr = ModuleSlotRef {
                                    class_id: fcid,
                                    slot: *index,
                                };
                                for &(sf, sv) in links.stored_values(sr) {
                                    trace_stack.push((sf, sv));
                                }
                            } else if let Some(ext) = links.external_load(fcid, *index)
                                && !ext.unresolved_external
                            {
                                for &sr in &ext.slots {
                                    for &(sf, sv) in links.stored_values(sr) {
                                        trace_stack.push((sf, sv));
                                    }
                                }
                            } else {
                                unseal_caller_cone_classes(
                                    cur_fn,
                                    callgraph,
                                    links,
                                    module,
                                    ctor_owner,
                                    method_owner,
                                    &mut cone_unsealed_funcs,
                                    &mut deferred_unseal_classes,
                                );
                            }
                        } else {
                            unseal_caller_cone_classes(
                                cur_fn,
                                callgraph,
                                links,
                                module,
                                ctor_owner,
                                method_owner,
                                &mut cone_unsealed_funcs,
                                &mut deferred_unseal_classes,
                            );
                        }
                    }
                    _ => {
                        unseal_caller_cone_classes(
                            cur_fn,
                            callgraph,
                            links,
                            module,
                            ctor_owner,
                            method_owner,
                            &mut cone_unsealed_funcs,
                            &mut deferred_unseal_classes,
                        );
                    }
                },
            }
        }
    }

    for cidx in deferred_unseal_classes {
        if let Some(cls) = classes.get_mut(cidx as usize) {
            cls.class_inst_sealed = false;
        }
    }

    Some(pta_mutated_sites)
}
