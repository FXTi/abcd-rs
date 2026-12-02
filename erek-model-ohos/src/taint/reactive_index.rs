//! Pass 1 of OpenHarmony [`ReactiveTaintIndex`] construction: wrapper, `@Provide`/`@Consume`,
//! `AppStorage`/`LocalStorage`, and `ObservedObject.GetRawObject` harvesting.

use std::collections::{BTreeMap, HashMap, HashSet};

use erek_analysis::callgraph::reactive::{ChannelDomain, ReactiveWrapperKind};
use erek_analysis::dataflow::heap::peel_movs;
use erek_ir::{CallKind, FuncId, InstId, Op, Sym, ValueDef, ValueId};
use erek_taint::platform::ReactiveTaintBuildCtx;
use erek_taint::reactive::{
    CONTEXT_ANY_SYM, ChannelHandleInfo, HandlePropStore, ReactiveTaintIndex, channel_sym,
    channel_sym_or_any, context_sym,
};

use super::ohos_sdk::{
    is_nullish_val, is_observed_get_raw_object, is_plausible_view_this_recv, is_sdk_storage_ident,
    is_storage_bookkeeping_method_name, member_call_recv_and_name,
};
use super::reactive_props::associate_reactive_props_and_readers;
use super::storage::{LocalStoragePreScan, collect_local_storage_and_shadowing};

pub(super) struct HarvestedPass1 {
    pub(super) idx: ReactiveTaintIndex,
    pub(super) pre_scan: LocalStoragePreScan,
    pub(super) confirmed_channel_has_calls: HashSet<InstId>,
    pub(super) wrapper_sites: HashSet<InstId>,
    pub(super) wrapper_init_args: HashMap<InstId, ValueId>,
    pub(super) provide_calls: HashMap<InstId, (Sym, ValueId)>,
    pub(super) channel_read_calls: HashMap<InstId, Sym>,
    pub(super) channel_write_calls: HashMap<InstId, Vec<(Sym, ValueId)>>,
    pub(super) confirmed_storage_writes: HashMap<InstId, ChannelDomain>,
    pub(super) confirmed_storage_reads: HashMap<InstId, ChannelDomain>,
    pub(super) channel_value_operands: Vec<(Sym, InstId, ValueId)>,
    pub(super) providers_by_psym: BTreeMap<Sym, Vec<(InstId, ValueId)>>,
    pub(super) get_raw_object_calls: HashMap<InstId, ValueId>,
    pub(super) readable_wrapper_vals: HashMap<ValueId, Vec<Sym>>,
    pub(super) writable_wrapper_vals: HashMap<ValueId, Vec<Sym>>,
    pub(super) wrapper_val_sites: HashSet<ValueId>,
    pub(super) synched_two_way_inits: Vec<(InstId, ValueId)>,
    pub(super) synched_two_way_by_site: HashMap<InstId, ValueId>,
    pub(super) synched_two_way_val_map: HashMap<ValueId, (InstId, ValueId)>,
    pub(super) bookkeeping_noop_calls: HashSet<InstId>,
    pub(super) local_storage_new_calls: HashSet<InstId>,
    pub(super) local_storage_new_inits: HashMap<InstId, ValueId>,
    pub(super) wrapper_channel_read_cands: Vec<(FuncId, InstId, Option<ValueId>)>,
    pub(super) consume_provider_links: Vec<(InstId, InstId, ValueId)>,
    pub(super) val_handles: HashMap<ValueId, Vec<InstId>>,
    pub(super) handle_prop_stores: Vec<HandlePropStore>,
}

pub(super) fn build_ohos_reactive_taint(ctx: &ReactiveTaintBuildCtx<'_>) -> ReactiveTaintIndex {
    match harvest_pass1(ctx) {
        Ok(p1) => associate_reactive_props_and_readers(ctx, p1),
        Err(early) => early,
    }
}

#[expect(
    clippy::result_large_err,
    reason = "early exit returns empty ReactiveTaintIndex on cold plain-JS path"
)]
fn harvest_pass1(ctx: &ReactiveTaintBuildCtx<'_>) -> Result<HarvestedPass1, ReactiveTaintIndex> {
    let module = ctx.module;
    let links = ctx.links;
    let static_lex_env = ctx.static_lex_env;
    let prop_idx = ctx.reactive_model;
    let oracle = ctx.oracle;
    let global_stores = ctx.global_stores;

    let mut idx = ReactiveTaintIndex::from_reactive_model_bridges(module, prop_idx);
    let mut confirmed_channel_has_calls: HashSet<InstId> = HashSet::new();
    let mut pre_scan = collect_local_storage_and_shadowing(
        module,
        links,
        static_lex_env,
        prop_idx,
        &idx.func_class_sites,
        global_stores,
    );

    let mut wrapper_sites: HashSet<InstId> = HashSet::new();
    let mut wrapper_init_args: HashMap<InstId, ValueId> = HashMap::new();
    let mut consume_calls: HashMap<InstId, Sym> = HashMap::new();
    let mut provide_calls: HashMap<InstId, (Sym, ValueId)> = HashMap::new();
    let mut channel_read_calls: HashMap<InstId, Sym> = HashMap::new();
    let mut channel_write_calls: HashMap<InstId, Vec<(Sym, ValueId)>> = HashMap::new();
    let mut confirmed_storage_writes: HashMap<InstId, ChannelDomain> = HashMap::new();
    let mut confirmed_storage_reads: HashMap<InstId, ChannelDomain> = HashMap::new();
    let mut channel_value_operands: Vec<(Sym, InstId, ValueId)> = Vec::new();
    let mut providers_by_psym: BTreeMap<Sym, Vec<(InstId, ValueId)>> = BTreeMap::new();
    let mut all_providers: Vec<(InstId, ValueId)> = Vec::new();
    let mut get_raw_object_calls: HashMap<InstId, ValueId> = HashMap::new();
    let mut readable_wrapper_vals: HashMap<ValueId, Vec<Sym>> = HashMap::new();
    let mut writable_wrapper_vals: HashMap<ValueId, Vec<Sym>> = HashMap::new();
    let mut wrapper_val_sites: HashSet<ValueId> = HashSet::new();
    let mut synched_two_way_inits: Vec<(InstId, ValueId)> = Vec::new();
    let mut synched_two_way_by_site: HashMap<InstId, ValueId> = HashMap::new();
    let mut synched_two_way_val_map: HashMap<ValueId, (InstId, ValueId)> = HashMap::new();
    let mut storage_handles: HashMap<InstId, ChannelHandleInfo> = HashMap::new();
    let mut bookkeeping_noop_calls: HashSet<InstId> = HashSet::new();
    let local_storage_new_calls = if pre_scan.local_storage_shadowed {
        HashSet::new()
    } else {
        std::mem::take(&mut pre_scan.local_storage_new_calls)
    };
    let local_storage_new_inits = if pre_scan.local_storage_shadowed {
        HashMap::new()
    } else {
        std::mem::take(&mut pre_scan.local_storage_new_inits)
    };
    for &new_iid in &local_storage_new_calls {
        if !local_storage_new_inits.contains_key(&new_iid) {
            bookkeeping_noop_calls.insert(new_iid);
        }
    }
    if !local_storage_new_inits.is_empty() {
        let mut sorted_inits: Vec<(InstId, ValueId)> = local_storage_new_inits
            .iter()
            .map(|(&i, &v)| (i, v))
            .collect();
        sorted_inits.sort_by_key(|&(i, _)| i);
        for (new_iid, init_v) in sorted_inits {
            let p_init = peel_movs(module, init_v);
            if let Some(ValueDef::Inst(alloc_iid)) = module.value(p_init).map(|v| v.def)
                && matches!(
                    module.inst(alloc_iid).map(|i| &i.op),
                    Some(Op::AllocObject { .. })
                )
                && let Some(owner_f) = links.inst_func(module, alloc_iid)
                && let Some(ofd) = module.func(owner_f)
            {
                for &ob in &ofd.blocks {
                    let Some(obb) = module.block(ob) else {
                        continue;
                    };
                    for &oi in &obb.insts {
                        match module.inst(oi).map(|i| &i.op) {
                            Some(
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
                                },
                            ) if peel_movs(module, *object) == p_init => {
                                channel_value_operands.push((
                                    channel_sym(ChannelDomain::DOMAIN_1, *name),
                                    new_iid,
                                    *value,
                                ));
                            }
                            Some(
                                Op::StorePropDyn { object, key, value }
                                | Op::StoreOwnPropDyn {
                                    object, key, value, ..
                                },
                            ) if peel_movs(module, *object) == p_init => {
                                let ssym = channel_sym_or_any(
                                    ChannelDomain::DOMAIN_1,
                                    prop_idx.resolve_const_string_sym(module, *key),
                                );
                                channel_value_operands.push((ssym, new_iid, *value));
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
    }

    let push_sym_uniq = |map: &mut HashMap<ValueId, Vec<Sym>>, v: ValueId, s: Sym| {
        let list = map.entry(v).or_default();
        if !list.contains(&s) {
            list.push(s);
        }
    };

    // Pass 1: Harvest wrapper constructors, `@Provide` / `@Consume`, `AppStorage` /
    // `LocalStorage`, `@Link` (`SynchedTwoWay`), and `ObservedObject.GetRawObject`.
    let mut wrapper_channel_read_cands: Vec<(FuncId, InstId, Option<ValueId>)> = Vec::new();
    for (fi, fd) in module.functions.iter().enumerate() {
        if fd.blocks.is_empty() {
            continue;
        }
        let fid = FuncId::new(fi as u32);
        let f_cid = links.func_class(fid).unwrap_or(fd.class_id);
        let is_view_fn = prop_idx.is_view_related_func(fid);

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
                        if let Some(wkind) = prop_idx.wrapper_kind(iid) {
                            wrapper_sites.insert(iid);
                            if let Some(res) = inst.result {
                                wrapper_val_sites.insert(res);
                            }
                            match wkind {
                                ReactiveWrapperKind::ObservedLocal
                                | ReactiveWrapperKind::SynchedOneWay
                                | ReactiveWrapperKind::SynchedObjectLink => {
                                    if let Some(&init_v) = args.first() {
                                        wrapper_init_args.insert(iid, init_v);
                                    }
                                }
                                ReactiveWrapperKind::SynchedTwoWay => {
                                    if let Some(&init_v) = args.first() {
                                        wrapper_init_args.insert(iid, init_v);
                                        synched_two_way_inits.push((iid, init_v));
                                        synched_two_way_by_site.insert(iid, init_v);
                                        if let Some(res) = inst.result {
                                            synched_two_way_val_map.insert(res, (iid, init_v));
                                        }
                                    }
                                }
                                ReactiveWrapperKind::ContextConsume { alias } => {
                                    let psym = context_sym(alias);
                                    consume_calls.insert(iid, psym);
                                    channel_read_calls.insert(iid, psym);
                                    wrapper_channel_read_cands.push((fid, iid, inst.result));
                                    if let Some(res) = inst.result {
                                        push_sym_uniq(&mut readable_wrapper_vals, res, psym);
                                        push_sym_uniq(&mut writable_wrapper_vals, res, psym);
                                    }
                                }
                                ReactiveWrapperKind::ChannelBacked => {
                                    let r_and_n = member_call_recv_and_name(module, *callee, *this);
                                    if is_view_fn
                                        && let Some((recv_obj, "initializeConsume")) = r_and_n
                                        && is_plausible_view_this_recv(module, recv_obj)
                                    {
                                        let alias_opt = args.first().and_then(|&a0| {
                                            if is_nullish_val(module, a0) {
                                                args.get(1).and_then(|&a1| {
                                                    prop_idx.resolve_const_string_sym(module, a1)
                                                })
                                            } else {
                                                prop_idx.resolve_const_string_sym(module, a0)
                                            }
                                        });
                                        let psym = alias_opt.map_or(CONTEXT_ANY_SYM, context_sym);
                                        consume_calls.insert(iid, psym);
                                        channel_read_calls.insert(iid, psym);
                                        wrapper_channel_read_cands.push((fid, iid, inst.result));
                                        if let Some(res) = inst.result {
                                            push_sym_uniq(&mut readable_wrapper_vals, res, psym);
                                            push_sym_uniq(&mut writable_wrapper_vals, res, psym);
                                        }
                                    } else {
                                        let mname = r_and_n.map(|(_, n)| n);
                                        let ch = match r_and_n {
                                            Some((
                                                _,
                                                "createLocalStorageLink" | "createLocalStorageProp",
                                            )) => ChannelDomain::DOMAIN_1,
                                            Some((
                                                _,
                                                "createStorageLink" | "createStorageProp",
                                            )) => ChannelDomain::DOMAIN_0,
                                            Some((recv_obj, _))
                                                if is_sdk_storage_ident(
                                                    module,
                                                    links,
                                                    global_stores,
                                                    f_cid,
                                                    recv_obj,
                                                ) == Some("LocalStorage")
                                                    || pre_scan.is_local_storage_instance_at(
                                                        oracle, recv_obj, iid,
                                                    ) =>
                                            {
                                                ChannelDomain::DOMAIN_1
                                            }
                                            _ => ChannelDomain::DOMAIN_0,
                                        };
                                        let is_two_way_link = matches!(
                                            mname,
                                            Some(
                                                "createStorageLink"
                                                    | "createLocalStorageLink"
                                                    | "link"
                                                    | "Link"
                                                    | "ref"
                                                    | "Ref"
                                                    | "setAndLink"
                                                    | "SetAndLink"
                                            )
                                        );
                                        let has_default_arg = !matches!(
                                            mname,
                                            Some("link" | "Link" | "ref" | "Ref" | "prop" | "Prop")
                                        );
                                        let ssym = channel_sym_or_any(
                                            ch,
                                            args.first().and_then(|&kv| {
                                                prop_idx.resolve_const_string_sym(module, kv)
                                            }),
                                        );
                                        storage_handles.insert(
                                            iid,
                                            ChannelHandleInfo {
                                                channel_sym: ssym,
                                                is_two_way: is_two_way_link,
                                            },
                                        );
                                        channel_read_calls.insert(iid, ssym);
                                        wrapper_channel_read_cands.push((fid, iid, inst.result));
                                        if has_default_arg && let Some(&init_v) = args.get(1) {
                                            wrapper_init_args.insert(iid, init_v);
                                            channel_write_calls
                                                .entry(iid)
                                                .or_default()
                                                .push((ssym, init_v));
                                            channel_value_operands.push((ssym, iid, init_v));
                                        }
                                        if let Some(res) = inst.result {
                                            push_sym_uniq(&mut readable_wrapper_vals, res, ssym);
                                            if is_two_way_link {
                                                push_sym_uniq(
                                                    &mut writable_wrapper_vals,
                                                    res,
                                                    ssym,
                                                );
                                            }
                                        }
                                    }
                                }
                            }
                            continue;
                        }

                        if matches!(kind, CallKind::Direct | CallKind::Dynamic) {
                            if is_view_fn
                                && args.len() >= 2
                                && let Some((recv_obj, "addProvidedVar")) =
                                    member_call_recv_and_name(module, *callee, *this)
                                && is_plausible_view_this_recv(module, recv_obj)
                            {
                                let psym = prop_idx
                                    .resolve_const_string_sym(module, args[0])
                                    .map_or(CONTEXT_ANY_SYM, context_sym);
                                provide_calls.insert(iid, (psym, args[1]));
                                let p_arg = peel_movs(module, args[1]);
                                if wrapper_val_sites.contains(&p_arg) {
                                    if let Some(ValueDef::Inst(wiid)) =
                                        module.value(p_arg).map(|v| v.def)
                                        && let Some(&init_v) = wrapper_init_args.get(&wiid)
                                    {
                                        channel_write_calls
                                            .entry(iid)
                                            .or_default()
                                            .push((psym, init_v));
                                        channel_value_operands.push((psym, wiid, init_v));
                                    }
                                    channel_write_calls
                                        .entry(iid)
                                        .or_default()
                                        .push((psym, args[1]));
                                } else {
                                    channel_write_calls
                                        .entry(iid)
                                        .or_default()
                                        .push((psym, args[1]));
                                    let is_backing_load = matches!(
                                        module.value(p_arg).and_then(|v| match v.def {
                                            ValueDef::Inst(li) => module.inst(li).map(|i| &i.op),
                                            _ => None,
                                        }),
                                        Some(Op::LoadProp { name, .. })
                                            if idx.backing_props.contains(name)
                                    );
                                    if !is_backing_load {
                                        channel_value_operands.push((psym, iid, args[1]));
                                    }
                                }
                                providers_by_psym
                                    .entry(psym)
                                    .or_default()
                                    .push((iid, args[1]));
                                all_providers.push((iid, args[1]));
                                continue;
                            }

                            if args.len() == 1
                                && is_observed_get_raw_object(
                                    module,
                                    links,
                                    global_stores,
                                    f_cid,
                                    *callee,
                                )
                            {
                                get_raw_object_calls.insert(iid, args[0]);
                                continue;
                            }

                            if let Some((recv_obj, mname)) =
                                member_call_recv_and_name(module, *callee, *this)
                            {
                                let recv_channel = match is_sdk_storage_ident(
                                    module,
                                    links,
                                    global_stores,
                                    f_cid,
                                    recv_obj,
                                ) {
                                    Some("AppStorage") if !pre_scan.app_storage_shadowed => {
                                        Some(ChannelDomain::DOMAIN_0)
                                    }
                                    Some("LocalStorage") if !pre_scan.local_storage_shadowed => {
                                        Some(ChannelDomain::DOMAIN_1)
                                    }
                                    _ if pre_scan
                                        .is_local_storage_instance_at(oracle, recv_obj, iid) =>
                                    {
                                        Some(ChannelDomain::DOMAIN_1)
                                    }
                                    _ => None,
                                };
                                if let Some(ch) = recv_channel {
                                    if is_storage_bookkeeping_method_name(mname) {
                                        bookkeeping_noop_calls.insert(iid);
                                        if matches!(mname, "has" | "Has" | "hasProp" | "HasProp") {
                                            confirmed_channel_has_calls.insert(iid);
                                        }
                                    } else {
                                        match mname {
                                            "setOrCreate" | "SetOrCreate" | "set" | "Set" => {
                                                if args.len() >= 2 {
                                                    let ssym = channel_sym_or_any(
                                                        ch,
                                                        prop_idx.resolve_const_string_sym(
                                                            module, args[0],
                                                        ),
                                                    );
                                                    confirmed_storage_writes.insert(iid, ch);
                                                    channel_write_calls
                                                        .entry(iid)
                                                        .or_default()
                                                        .push((ssym, args[1]));
                                                    channel_value_operands
                                                        .push((ssym, iid, args[1]));
                                                } else {
                                                    bookkeeping_noop_calls.insert(iid);
                                                }
                                            }
                                            "get" | "Get" => {
                                                if !args.is_empty() {
                                                    let ssym = channel_sym_or_any(
                                                        ch,
                                                        prop_idx.resolve_const_string_sym(
                                                            module, args[0],
                                                        ),
                                                    );
                                                    confirmed_storage_reads.insert(iid, ch);
                                                    channel_read_calls.insert(iid, ssym);
                                                } else {
                                                    bookkeeping_noop_calls.insert(iid);
                                                }
                                            }
                                            "link" | "Link" | "ref" | "Ref" | "prop" | "Prop"
                                            | "setAndLink" | "SetAndLink" | "setAndProp"
                                            | "SetAndProp" => {
                                                if !args.is_empty() {
                                                    let is_two_way = matches!(
                                                        mname,
                                                        "link"
                                                            | "Link"
                                                            | "ref"
                                                            | "Ref"
                                                            | "setAndLink"
                                                            | "SetAndLink"
                                                    );
                                                    let ssym = channel_sym_or_any(
                                                        ch,
                                                        prop_idx.resolve_const_string_sym(
                                                            module, args[0],
                                                        ),
                                                    );
                                                    wrapper_sites.insert(iid);
                                                    storage_handles.insert(
                                                        iid,
                                                        ChannelHandleInfo {
                                                            channel_sym: ssym,
                                                            is_two_way,
                                                        },
                                                    );
                                                    channel_read_calls.insert(iid, ssym);
                                                    wrapper_channel_read_cands.push((
                                                        fid,
                                                        iid,
                                                        inst.result,
                                                    ));
                                                    if matches!(
                                                        mname,
                                                        "setAndLink"
                                                            | "SetAndLink"
                                                            | "setAndProp"
                                                            | "SetAndProp"
                                                    ) && let Some(&init_v) = args.get(1)
                                                    {
                                                        wrapper_init_args.insert(iid, init_v);
                                                        channel_write_calls
                                                            .entry(iid)
                                                            .or_default()
                                                            .push((ssym, init_v));
                                                        channel_value_operands
                                                            .push((ssym, iid, init_v));
                                                    }
                                                    if let Some(res) = inst.result {
                                                        wrapper_val_sites.insert(res);
                                                        push_sym_uniq(
                                                            &mut readable_wrapper_vals,
                                                            res,
                                                            ssym,
                                                        );
                                                        if is_two_way {
                                                            push_sym_uniq(
                                                                &mut writable_wrapper_vals,
                                                                res,
                                                                ssym,
                                                            );
                                                        }
                                                    }
                                                } else {
                                                    bookkeeping_noop_calls.insert(iid);
                                                }
                                            }
                                            _ => {}
                                        }
                                    }
                                }
                            }
                        }
                    }
                    Op::StoreProp { name, value, .. }
                    | Op::StoreOwnPropName { name, value, .. } => {
                        let pv = peel_movs(module, *value);
                        if wrapper_val_sites.contains(&pv) {
                            idx.backing_props.insert(*name);
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    // Fast exit for plain non-ArkUI modules.
    if idx.bridged_peers.is_empty()
        && wrapper_sites.is_empty()
        && provide_calls.is_empty()
        && channel_read_calls.is_empty()
        && channel_write_calls.is_empty()
        && get_raw_object_calls.is_empty()
        && storage_handles.is_empty()
        && local_storage_new_calls.is_empty()
        && bookkeeping_noop_calls.is_empty()
    {
        idx.wrapper_sites = wrapper_sites;
        idx.wrapper_val_sites = wrapper_val_sites;
        return Err(idx);
    }

    let mut consume_provider_links: Vec<(InstId, InstId, ValueId)> = Vec::new();
    let dyn_providers = providers_by_psym
        .get(&CONTEXT_ANY_SYM)
        .map_or(&[][..], Vec::as_slice);
    for (&cons_iid, &psym) in &consume_calls {
        if psym == CONTEXT_ANY_SYM {
            for &(prov_iid, prov_val) in &all_providers {
                consume_provider_links.push((cons_iid, prov_iid, prov_val));
            }
        } else {
            if let Some(provs) = providers_by_psym.get(&psym) {
                for &(prov_iid, prov_val) in provs {
                    consume_provider_links.push((cons_iid, prov_iid, prov_val));
                }
            }
            for &(prov_iid, prov_val) in dyn_providers {
                consume_provider_links.push((cons_iid, prov_iid, prov_val));
            }
        }
    }
    consume_provider_links.sort_by_key(|&(c, p, v)| (c, p, v));
    consume_provider_links.dedup();

    idx.channel_handles = storage_handles;
    let (val_handles, handle_prop_stores) =
        idx.propagate_channel_handle_vals(module, links, static_lex_env);

    Ok(HarvestedPass1 {
        idx,
        pre_scan,
        confirmed_channel_has_calls,
        wrapper_sites,
        wrapper_init_args,
        provide_calls,
        channel_read_calls,
        channel_write_calls,
        confirmed_storage_writes,
        confirmed_storage_reads,
        channel_value_operands,
        providers_by_psym,
        get_raw_object_calls,
        readable_wrapper_vals,
        writable_wrapper_vals,
        wrapper_val_sites,
        synched_two_way_inits,
        synched_two_way_by_site,
        synched_two_way_val_map,
        bookkeeping_noop_calls,
        local_storage_new_calls,
        local_storage_new_inits,
        wrapper_channel_read_cands,
        consume_provider_links,
        val_handles,
        handle_prop_stores,
    })
}
