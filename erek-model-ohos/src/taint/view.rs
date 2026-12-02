//! ArkUI `ViewPU` / `View` / `ViewV2` / `BaseCustomDialog` `@Watch`, declarative
//! render closures, `LazyForEach`, `Context.animateTo`, `ViewV2` `@Param` sync,
//! and pure SDK bookkeeping call population (`ADR-26` §3).

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use erek_analysis::dataflow::const_string_sym;
use erek_analysis::dataflow::heap::{AllocSiteSet, FieldKey, peel_movs};
use erek_analysis::dataflow::ifds::CallGraphOracle;
use erek_ir::{CallKind, FuncId, InstId, Module, Op, ValueDef, ValueId};
use erek_taint::platform::ReactiveTaintViewCtx;
use erek_taint::reactive::{
    DeclareWatchInfo, ForEachUpdateInfo, LAZY_BRIDGE_VAL_TAG, LazyIterCreateInfo, LazyIterPopInfo,
    ParamSyncCallInfo, ReactiveTaintIndex, RenderClosureInfo, RenderClosureKind,
};

use super::hierarchy::{
    LocalViewHierarchy, is_modeled_sdk_view_method_name, is_view_bookkeeping_method_name,
};
use super::lazy_datasource::{has_closure_arg_at, resolve_lazy_datasource_get_data};
use super::ohos_sdk::{is_ohos_lifecycle_method_name, is_sdk_storage_ident};

#[inline]
fn is_global_object(module: &Module, v: ValueId) -> bool {
    let root = peel_movs(module, v);
    let Some(ValueDef::Inst(iid)) = module.value(root).map(|val| val.def) else {
        return false;
    };
    matches!(module.inst(iid).map(|i| &i.op), Some(Op::LoadGlobalObject))
}

pub(super) fn populate_ohos_view_edges(
    ctx: &ReactiveTaintViewCtx<'_, '_>,
    index: &mut ReactiveTaintIndex,
    edges: &mut BTreeMap<InstId, Vec<FuncId>>,
) {
    let module = ctx.module();
    let view_hier = LocalViewHierarchy::build(ctx);

    let mut synthetic_idx = 0u32;
    let mut lazy_creates: HashMap<InstId, LazyIterCreateInfo> = HashMap::new();
    let mut lazy_pops: HashMap<InstId, LazyIterPopInfo> = HashMap::new();
    let mut lazy_pop_uses: HashMap<InstId, Vec<ValueId>> = HashMap::new();
    let mut synthetic_lazy_bridge_end: HashMap<ValueId, InstId> = HashMap::new();
    let mut view_create_calls: HashSet<InstId> = HashSet::new();
    let mut animate_to_calls: HashMap<InstId, Vec<FuncId>> = HashMap::new();
    let mut declare_watch_calls: HashMap<InstId, DeclareWatchInfo> = HashMap::new();
    let mut render_closure_calls: HashMap<InstId, RenderClosureInfo> = HashMap::new();
    let mut foreach_update_calls: HashMap<InstId, ForEachUpdateInfo> = HashMap::new();
    let mut param_sync_calls: HashMap<InstId, ParamSyncCallInfo> = HashMap::new();
    let mut sdk_super_ctor_calls: HashMap<InstId, Option<ValueId>> = HashMap::new();
    let mut bookkeeping_noop_calls = std::mem::take(&mut index.bookkeeping_noop_calls);
    bookkeeping_noop_calls.retain(|&iid| !ctx.call_has_body_callee(iid));

    let is_fresh_user_obj = |v: ValueId| -> bool {
        let pv = peel_movs(module, v);
        matches!(
            module.value(pv).and_then(|val| match val.def {
                ValueDef::Inst(oi) => module.inst(oi).map(|i| &i.op),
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
    };

    let mut shadowed_create = false;
    let mut shadowed_animate_to = false;
    let mut shadowed_animate_to_imm = false;
    let mut shadowed_sub_mgr = false;
    for (fi, fd) in module.functions.iter().enumerate() {
        let fid = FuncId::new(fi as u32);
        if Some(fid) == ctx.harness_func() || fd.blocks.is_empty() {
            continue;
        }
        let f_cid = ctx.links().func_class(fid).unwrap_or(fd.class_id);
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::StoreProp { object, name, .. }
                    | Op::StoreOwnPropName { object, name, .. }
                    | Op::DefineMethod { object, name, .. } => {
                        if !is_fresh_user_obj(*object) && !is_global_object(module, *object) {
                            match module.sym.resolve(*name) {
                                Some("create" | "pop") => shadowed_create = true,
                                Some("animateTo") => shadowed_animate_to = true,
                                Some("animateToImmediately") => shadowed_animate_to_imm = true,
                                Some("Get") => shadowed_sub_mgr = true,
                                _ => {}
                            }
                        }
                    }
                    Op::StorePropDyn { object, .. }
                    | Op::StoreOwnPropDyn { object, .. }
                    | Op::StorePropIdx { object, .. }
                    | Op::StoreOwnPropIdx { object, .. } => {
                        match is_sdk_storage_ident(
                            module,
                            ctx.links(),
                            ctx.global_stores(),
                            f_cid,
                            *object,
                        ) {
                            Some(
                                "LazyForEach" | "ViewPU" | "ViewV2" | "View" | "BaseCustomDialog",
                            ) => shadowed_create = true,
                            Some("Context") => {
                                shadowed_animate_to = true;
                                shadowed_animate_to_imm = true;
                            }
                            Some("SubscriberManager") => shadowed_sub_mgr = true,
                            _ => {}
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    let insert_gap_callees =
        |edges: &mut BTreeMap<InstId, Vec<FuncId>>, call_iid: InstId, funcs: &[FuncId]| {
            if funcs.is_empty() {
                return;
            }
            let entry = edges.entry(call_iid).or_default();
            for &f in funcs {
                if !entry.contains(&f) {
                    entry.push(f);
                }
            }
            entry.sort();
        };

    let resolve_view_cb_or_method =
        |cls_site: InstId, recv_this: ValueId, cb_val: ValueId, call_iid: InstId| -> Vec<FuncId> {
            let mut cbs: BTreeSet<FuncId> = BTreeSet::new();
            {
                let oracle = ctx.oracle();
                for f in erek_taint::gap::resolve_callback_funcs(module, &oracle, cb_val, call_iid)
                {
                    cbs.insert(f);
                }
            }
            let mut stack = vec![cb_val];
            let mut seen: Vec<ValueId> = Vec::new();
            while let Some(cur) = stack.pop() {
                let pv = peel_movs(module, cur);
                if seen.contains(&pv) || seen.len() >= 16 {
                    continue;
                }
                seen.push(pv);
                let Some(ValueDef::Inst(diid)) = module.value(pv).map(|v| v.def) else {
                    continue;
                };
                let Some(dinst) = module.inst(diid) else {
                    continue;
                };
                match &dinst.op {
                    Op::Phi { entries } => {
                        for (_, inc) in entries {
                            stack.push(*inc);
                        }
                    }
                    Op::LoadProp {
                        object: cb_recv,
                        name: msym,
                    } => {
                        if peel_movs(module, *cb_recv) == peel_movs(module, recv_this)
                            || ctx.local_alias_evidence(*cb_recv, recv_this, call_iid)
                        {
                            for f in view_hier.resolve_view_method_targets(cls_site, *msym) {
                                cbs.insert(f);
                            }
                        }
                    }
                    Op::LoadPropDyn {
                        object: cb_recv,
                        key,
                    } => {
                        if let Some(msym) = const_string_sym(module, *key)
                            && (peel_movs(module, *cb_recv) == peel_movs(module, recv_this)
                                || ctx.local_alias_evidence(*cb_recv, recv_this, call_iid))
                        {
                            for f in view_hier.resolve_view_method_targets(cls_site, msym) {
                                cbs.insert(f);
                            }
                        }
                    }
                    _ => {}
                }
            }
            for &f in ctx.callgraph().callees_of_call_at(call_iid) {
                if module
                    .func(f)
                    .is_some_and(|cfd| !cfd.is_external && !cfd.blocks.is_empty())
                {
                    cbs.insert(f);
                }
            }
            cbs.into_iter().collect()
        };

    for (fi, fd) in module.functions.iter().enumerate() {
        let fid = FuncId::new(fi as u32);
        if Some(fid) == ctx.harness_func() || fd.blocks.is_empty() {
            continue;
        }
        let f_cid = ctx.links().func_class(fid).unwrap_or(fd.class_id);
        let view_cls_opt = view_hier.view_func_class_site.get(&fid).copied();
        let mut open_creates: Vec<InstId> = Vec::new();
        let mut paired: HashMap<InstId, InstId> = HashMap::new();
        let mut fn_creates: Vec<InstId> = Vec::new();
        let mut sub_mgr_vals: HashSet<ValueId> = HashSet::new();

        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::Mov { src } => {
                        if sub_mgr_vals.contains(src)
                            && let Some(r) = inst.result
                        {
                            sub_mgr_vals.insert(r);
                        }
                        continue;
                    }
                    Op::Phi { entries } => {
                        if !entries.is_empty()
                            && entries.iter().all(|(_, inc)| sub_mgr_vals.contains(inc))
                            && let Some(r) = inst.result
                        {
                            sub_mgr_vals.insert(r);
                        }
                        continue;
                    }
                    _ => {}
                }
                if let Op::Call {
                    callee,
                    this,
                    kind:
                        kind @ (CallKind::Super
                        | CallKind::SuperSpread
                        | CallKind::SuperForwardAllArgs
                        | CallKind::SuperArrow),
                    ..
                } = &inst.op
                    && !ctx.call_has_body_callee(iid)
                    && let Some(ctor_fid) =
                        view_hier.is_direct_sdk_super_ctor_call(module, fid, *kind, *callee)
                {
                    let own_this = this.or_else(|| ctx.ctor_this_of(ctor_fid));
                    if let Some(ot) = own_this {
                        let uses = lazy_pop_uses.entry(iid).or_default();
                        if !uses.contains(&ot) {
                            uses.push(ot);
                        }
                    }
                    bookkeeping_noop_calls.insert(iid);
                    sdk_super_ctor_calls.insert(iid, own_this);
                    continue;
                }
                if let Op::Call {
                    callee,
                    this,
                    args,
                    kind: CallKind::Direct | CallKind::Dynamic,
                } = &inst.op
                    && !ctx.call_has_body_callee(iid)
                {
                    let pcal = peel_movs(module, *callee);
                    if let Some(ValueDef::Inst(load_iid)) = module.value(pcal).map(|v| v.def)
                        && let Some(Op::LoadSuper {
                            key: erek_ir::op::SuperKey::Name(method_sym),
                            this_value,
                        }) = module.inst(load_iid).map(|i| &i.op)
                        && this
                            .is_none_or(|t| peel_movs(module, t) == peel_movs(module, *this_value))
                        && let Some(&cls_site) = view_hier.sdk_func_class_site.get(&fid)
                        && !view_hier.ambiguous_sdk_funcs.contains(&fid)
                        && (view_hier.is_view_class_site(cls_site)
                            || module
                                .sym
                                .resolve(*method_sym)
                                .is_some_and(is_ohos_lifecycle_method_name))
                        && view_hier.is_sdk_this_at(ctx, fid, iid, *this_value)
                        && !view_hier
                            .is_method_defined_in_strict_superclasses(cls_site, *method_sym)
                        && !has_closure_arg_at(ctx, iid, args)
                    {
                        bookkeeping_noop_calls.insert(iid);
                        continue;
                    }
                }
                let Op::Call {
                    callee,
                    this,
                    args,
                    kind: CallKind::Direct | CallKind::Dynamic,
                } = &inst.op
                else {
                    continue;
                };

                let pcal = peel_movs(module, *callee);
                let Some(ValueDef::Inst(load_iid)) = module.value(pcal).map(|v| v.def) else {
                    continue;
                };
                let Some(Op::LoadProp {
                    object: raw_recv,
                    name: method_sym,
                }) = module.inst(load_iid).map(|i| &i.op)
                else {
                    continue;
                };
                let recv_obj = peel_movs(module, *raw_recv);
                if this.is_some_and(|t| peel_movs(module, t) != recv_obj) {
                    continue;
                }
                let Some(mname) = module.sym.resolve(*method_sym) else {
                    continue;
                };

                // 1) `SubscriberManager.Get()` & `SubscriberManager.Get().delete(...)`.
                if !shadowed_sub_mgr && !ctx.call_has_body_callee(iid) {
                    if mname == "Get"
                        && args.is_empty()
                        && is_sdk_storage_ident(
                            module,
                            ctx.links(),
                            ctx.global_stores(),
                            f_cid,
                            recv_obj,
                        ) == Some("SubscriberManager")
                    {
                        bookkeeping_noop_calls.insert(iid);
                        if let Some(r) = inst.result {
                            sub_mgr_vals.insert(r);
                        }
                        continue;
                    }
                    if mname == "delete"
                        && (sub_mgr_vals.contains(raw_recv) || sub_mgr_vals.contains(&recv_obj))
                    {
                        bookkeeping_noop_calls.insert(iid);
                        continue;
                    }
                }

                // 2) Reactive wrapper `.purgeDependencyOnElmtId(...)` / `.aboutToBeDeleted()`.
                if matches!(mname, "purgeDependencyOnElmtId" | "aboutToBeDeleted")
                    && !ctx.call_has_body_callee(iid)
                {
                    let is_wrapper = index.wrapper_val_sites.contains(&recv_obj)
                        || match module.value(recv_obj).map(|v| v.def) {
                            Some(ValueDef::Inst(riid)) => {
                                index.wrapper_sites.contains(&riid)
                                    || ctx
                                        .reactive_model()
                                        .is_some_and(|pi| pi.wrapper_kind(riid).is_some())
                                    || matches!(
                                        module.inst(riid).map(|i| &i.op),
                                        Some(Op::LoadProp {
                                            object: w_owner,
                                            name: rprop,
                                        }) if index.backing_props.contains(rprop)
                                            || (view_cls_opt.is_some_and(|cs| {
                                                view_hier.is_view_this_at(ctx, fid, iid, *w_owner)
                                                    && !view_hier
                                                        .is_method_overridden_in_hierarchy(cs, *rprop)
                                            }) && module
                                                .sym
                                                .resolve(*rprop)
                                                .is_some_and(|s| s.starts_with("__") && s.len() > 2))
                                    )
                            }
                            _ => false,
                        }
                        || {
                            let ks = ctx.oracle().known_sites_at(recv_obj, iid);
                            !ks.is_empty() && ks.iter().all(|s| index.wrapper_sites.contains(&s))
                        };
                    if is_wrapper {
                        bookkeeping_noop_calls.insert(iid);
                        continue;
                    }
                }

                // 3) `ViewPU` / `ViewV2` / `View` / `BaseCustomDialog` instance calls on `this`.
                if let Some(cls_site) = view_cls_opt
                    && is_modeled_sdk_view_method_name(mname)
                    && view_hier.is_view_this_at(ctx, fid, iid, recv_obj)
                    && !view_hier.is_method_overridden_in_hierarchy(cls_site, *method_sym)
                {
                    match mname {
                        "declareWatch" if args.len() >= 2 => {
                            let mut watch_funcs =
                                resolve_view_cb_or_method(cls_site, recv_obj, args[1], iid);
                            if watch_funcs.is_empty()
                                && let Some(msym) = const_string_sym(module, args[1])
                            {
                                watch_funcs = view_hier.resolve_view_method_targets(cls_site, msym);
                            }
                            insert_gap_callees(edges, iid, &watch_funcs);
                            declare_watch_calls.insert(
                                iid,
                                DeclareWatchInfo {
                                    recv_this: this.unwrap_or(*raw_recv),
                                    prop_arg: args[0],
                                    watch_funcs,
                                },
                            );
                            continue;
                        }
                        "observeComponentCreation" | "observeComponentCreation2"
                            if !args.is_empty() =>
                        {
                            let cb_funcs =
                                resolve_view_cb_or_method(cls_site, recv_obj, args[0], iid);
                            insert_gap_callees(edges, iid, &cb_funcs);
                            render_closure_calls.insert(
                                iid,
                                RenderClosureInfo {
                                    kind: RenderClosureKind::ObserveComponent,
                                    cb_funcs,
                                },
                            );
                            continue;
                        }
                        "ifElseBranchUpdateFunction" if args.len() >= 2 => {
                            let cb_funcs =
                                resolve_view_cb_or_method(cls_site, recv_obj, args[1], iid);
                            insert_gap_callees(edges, iid, &cb_funcs);
                            render_closure_calls.insert(
                                iid,
                                RenderClosureInfo {
                                    kind: RenderClosureKind::IfElseBranch,
                                    cb_funcs,
                                },
                            );
                            continue;
                        }
                        "forEachUpdateFunction" if args.len() >= 3 => {
                            let mut gen_set: BTreeSet<FuncId> = BTreeSet::new();
                            for f in resolve_view_cb_or_method(cls_site, recv_obj, args[2], iid) {
                                gen_set.insert(f);
                            }
                            if let Some(&kg_v) = args.get(3) {
                                for f in resolve_view_cb_or_method(cls_site, recv_obj, kg_v, iid) {
                                    gen_set.insert(f);
                                }
                            }
                            let gen_funcs: Vec<FuncId> = gen_set.into_iter().collect();
                            insert_gap_callees(edges, iid, &gen_funcs);
                            foreach_update_calls.insert(
                                iid,
                                ForEachUpdateInfo {
                                    arr: args[1],
                                    gen_funcs,
                                },
                            );
                            continue;
                        }
                        "initParam" | "updateParam"
                            if args.len() >= 2 && !ctx.call_has_body_callee(iid) =>
                        {
                            let key = match const_string_sym(module, args[0]) {
                                Some(sym) => FieldKey::Named(sym),
                                None => FieldKey::AnyDynamic,
                            };
                            param_sync_calls.insert(
                                iid,
                                ParamSyncCallInfo {
                                    recv_this: this.unwrap_or(*raw_recv),
                                    key,
                                    val: args[1],
                                },
                            );
                            continue;
                        }
                        _ if is_view_bookkeeping_method_name(mname)
                            && !ctx.call_has_body_callee(iid) =>
                        {
                            bookkeeping_noop_calls.insert(iid);
                            continue;
                        }
                        _ => {}
                    }
                }

                // 4) Global/imported `View*.create`, `Context.animateTo*`, `LazyForEach.create/pop`.
                let ident =
                    is_sdk_storage_ident(module, ctx.links(), ctx.global_stores(), f_cid, recv_obj);
                match (ident, mname) {
                    (Some("ViewPU" | "ViewV2" | "View" | "BaseCustomDialog"), "create")
                        if !shadowed_create && args.len() == 1 =>
                    {
                        view_create_calls.insert(iid);
                    }
                    (Some("Context"), "animateTo" | "animateToImmediately")
                        if args.len() >= 2
                            && ((mname == "animateTo" && !shadowed_animate_to)
                                || (mname == "animateToImmediately"
                                    && !shadowed_animate_to_imm)) =>
                    {
                        let mut cbs: BTreeSet<FuncId> = BTreeSet::new();
                        {
                            let oracle = ctx.oracle();
                            for f in erek_taint::gap::resolve_callback_funcs(
                                module, &oracle, args[1], iid,
                            ) {
                                cbs.insert(f);
                            }
                        }
                        for f in
                            ctx.resolve_local_object_prop_callbacks(fid, args[0], "onFinish", iid)
                        {
                            cbs.insert(f);
                        }
                        for &f in ctx.callgraph().callees_of_call_at(iid) {
                            if module
                                .func(f)
                                .is_some_and(|cfd| !cfd.is_external && !cfd.blocks.is_empty())
                            {
                                cbs.insert(f);
                            }
                        }
                        let cb_vec: Vec<FuncId> = cbs.into_iter().collect();
                        insert_gap_callees(edges, iid, &cb_vec);
                        animate_to_calls.insert(iid, cb_vec);
                    }
                    (Some("LazyForEach"), "create") if !shadowed_create && args.len() >= 4 => {
                        fn_creates.push(iid);
                        open_creates.push(iid);
                    }
                    (Some("LazyForEach"), "pop") if !shadowed_create && args.is_empty() => {
                        if let Some(ciid) = open_creates.pop() {
                            paired.insert(ciid, iid);
                        }
                    }
                    _ => {}
                }
            }
        }

        for create_iid in fn_creates {
            let Some(c_inst) = module.inst(create_iid) else {
                continue;
            };
            let Op::Call { args, .. } = &c_inst.op else {
                continue;
            };
            let ds_val = args[2];
            let mut gen_set: BTreeSet<FuncId> = BTreeSet::new();
            {
                let oracle = ctx.oracle();
                for &gv in &args[3..] {
                    for gf in
                        erek_taint::gap::resolve_callback_funcs(module, &oracle, gv, create_iid)
                    {
                        gen_set.insert(gf);
                    }
                }
            }
            let get_data_funcs = resolve_lazy_datasource_get_data(
                ctx,
                f_cid,
                create_iid,
                ds_val,
                &gen_set,
                &view_hier.ctor_to_class_site,
            );
            for &gdf in &get_data_funcs {
                gen_set.remove(&gdf);
            }
            let gen_funcs: Vec<FuncId> = gen_set.into_iter().collect();
            let paired_pop = paired.get(&create_iid).copied();

            let mut get_data_ret_sites = AllocSiteSet::new();
            if paired_pop.is_none() {
                let oracle = ctx.oracle();
                for &gdf in &get_data_funcs {
                    if let Some(gfd) = module.func(gdf) {
                        for &gb in &gfd.blocks {
                            let Some(gbb) = module.block(gb) else {
                                continue;
                            };
                            for &giid in &gbb.insts {
                                if let Some(Op::Return { value: Some(rv) }) =
                                    module.inst(giid).map(|i| &i.op)
                                {
                                    get_data_ret_sites
                                        .union_with(&oracle.site_info_at(*rv, giid).sites);
                                    get_data_ret_sites
                                        .union_with(&oracle.known_sites_at(*rv, giid));
                                }
                            }
                        }
                    }
                }
            }

            let bridge_val = if let Some(pop_iid) = paired_pop {
                let bv = match c_inst.result {
                    Some(rv) => {
                        let uses = lazy_pop_uses.entry(pop_iid).or_default();
                        if !uses.contains(&rv) {
                            uses.push(rv);
                        }
                        rv
                    }
                    None => {
                        let sv = ValueId::new(LAZY_BRIDGE_VAL_TAG | (synthetic_idx & 0xFFFE));
                        synthetic_idx = synthetic_idx.saturating_add(1);
                        synthetic_lazy_bridge_end.insert(sv, pop_iid);
                        sv
                    }
                };
                if get_data_funcs.is_empty() {
                    let uses = lazy_pop_uses.entry(pop_iid).or_default();
                    if !uses.contains(&ds_val) {
                        uses.push(ds_val);
                    }
                }
                insert_gap_callees(edges, pop_iid, &gen_funcs);
                lazy_pops.insert(
                    pop_iid,
                    LazyIterPopInfo {
                        bridge_val: bv,
                        data_source: ds_val,
                        has_resolved_get_data: !get_data_funcs.is_empty(),
                        gen_funcs: gen_funcs.clone(),
                    },
                );
                Some(bv)
            } else {
                None
            };

            let unpaired_gen_funcs = if paired_pop.is_none() {
                gen_funcs
            } else {
                Vec::new()
            };
            if !get_data_funcs.is_empty() || !unpaired_gen_funcs.is_empty() {
                let c_entry = edges.entry(create_iid).or_default();
                for &f in get_data_funcs.iter().chain(unpaired_gen_funcs.iter()) {
                    if !c_entry.contains(&f) {
                        c_entry.push(f);
                    }
                }
                c_entry.sort();
            }
            lazy_creates.insert(
                create_iid,
                LazyIterCreateInfo {
                    data_source: ds_val,
                    get_data_funcs,
                    unpaired_gen_funcs,
                    get_data_ret_sites,
                    paired_pop,
                    bridge_val,
                },
            );
        }
    }

    index.lazy_creates = lazy_creates;
    index.lazy_pops = lazy_pops;
    index.lazy_pop_uses = lazy_pop_uses;
    index.synthetic_lazy_bridge_end = synthetic_lazy_bridge_end;
    index.view_create_calls = view_create_calls;
    index.animate_to_calls = animate_to_calls;
    index.declare_watch_calls = declare_watch_calls;
    index.render_closure_calls = render_closure_calls;
    index.foreach_update_calls = foreach_update_calls;
    index.param_sync_calls = param_sync_calls;
    index.sdk_super_ctor_calls = sdk_super_ctor_calls;
    index.bookkeeping_noop_calls = bookkeeping_noop_calls;
}
