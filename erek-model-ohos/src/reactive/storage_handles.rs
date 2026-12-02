//! `AppStorage` / `LocalStorage` monkey-patch detection, `ViewPU` / `UIAbility`
//! `this` carrier tracking, and confirmed `LocalStorage` handle propagation.

use std::collections::{HashMap, HashSet};

use erek_analysis::callgraph::reactive::{ChannelApiCall, ChannelDomain, peel_callable_func};
use erek_analysis::dataflow::const_strings::{is_nullish_val, peel_movs_and_hole_checks};
use erek_analysis::dataflow::{is_definitely_pure_primitive_val, peel_movs};
use erek_analysis::module_link::ModuleSlotRef;
use erek_ir::{
    CallKind, ClassId, FuncId, FunctionKind, InstId, LexEnvKind, Op, Sym, ValueDef, ValueId,
};

use super::sdk::{SdkStorageCtx, SdkSuperResult};
use super::view_methods::{
    compute_view_this_vals, resolve_clean_sdk_ident, view_family_defines_member_in,
};

pub(super) struct PropagatedStorageHandles {
    pub(super) app_storage_shadowed: bool,
    pub(super) local_storage_shadowed: bool,
    pub(super) confirmed_ls_vals: HashSet<ValueId>,
    pub(super) view_this_vals: HashMap<ValueId, Vec<InstId>>,
    pub(super) class_sub_sites: HashMap<InstId, Vec<InstId>>,
}

pub(super) fn resolve_storage_global_with_carriers(
    ctx: &SdkStorageCtx<'_>,
    app_storage_explicitly_shadowed: bool,
    local_storage_explicitly_shadowed: bool,
    in_func: FuncId,
    v: ValueId,
) -> Option<&'static str> {
    let module = ctx.module;
    let links = ctx.links;
    let pv = peel_movs_and_hole_checks(module, v);
    if let Some(s) = ctx
        .sdk_ident_carriers
        .get(&v)
        .or_else(|| ctx.sdk_ident_carriers.get(&pv))
    {
        return match s.as_str() {
            "AppStorage" if !app_storage_explicitly_shadowed => Some("AppStorage"),
            "LocalStorage" if !local_storage_explicitly_shadowed => Some("LocalStorage"),
            _ => None,
        };
    }
    match resolve_clean_sdk_ident(
        module,
        links,
        ctx.explicit_global_written_syms,
        ctx.explicit_global_written_syms,
        in_func,
        v,
    )
    .as_deref()
    {
        Some("AppStorage") if !app_storage_explicitly_shadowed => Some("AppStorage"),
        Some("LocalStorage") if !local_storage_explicitly_shadowed => Some("LocalStorage"),
        _ => None,
    }
}

pub(super) fn propagate_storage_handles(
    ctx: &SdkStorageCtx<'_>,
    sup: &mut SdkSuperResult,
) -> PropagatedStorageHandles {
    let out = &mut sup.out;
    let app_storage_explicitly_shadowed = sup.app_storage_explicitly_shadowed;
    let local_storage_explicitly_shadowed = sup.local_storage_explicitly_shadowed;
    let open_proto_classes = &sup.open_proto_classes;
    let sdk_inst_func_owners = &sup.sdk_inst_func_owners;
    let non_sdk_func_owners = &sup.non_sdk_func_owners;
    let accessor_lookup = ctx.accessor_lookup;
    let module = ctx.module;
    let links = ctx.links;
    let lex_env = ctx.lex_env;
    let view_class_sites = ctx.view_class_sites;
    let view_related_funcs = ctx.view_related_funcs;
    let view_inst_func_owners = ctx.view_inst_func_owners;
    let class_super_site = ctx.class_super_site;
    let val_cls = ctx.val_cls;
    let own_non_bridge_inst_members = ctx.own_non_bridge_inst_members;
    let bridges_by_class_prop = ctx.bridges_by_class_prop;
    let carrier_insts = ctx.carrier_insts;
    let resolve_storage_global = |in_func: FuncId, v: ValueId| -> Option<&'static str> {
        resolve_storage_global_with_carriers(
            ctx,
            app_storage_explicitly_shadowed,
            local_storage_explicitly_shadowed,
            in_func,
            v,
        )
    };
    let mut app_storage_shadowed = app_storage_explicitly_shadowed;
    let mut local_storage_shadowed = local_storage_explicitly_shadowed;
    let mut local_storage_proto_vals: HashSet<ValueId> = HashSet::new();

    for (fi, fd) in module.functions.iter().enumerate() {
        if fd.blocks.is_empty() {
            continue;
        }
        let fid = FuncId::new(fi as u32);
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                if let Some(r) = inst.result {
                    match &inst.op {
                        Op::LoadProp { object, name }
                            if module.sym.resolve(*name) == Some("prototype")
                                && resolve_storage_global(fid, *object) == Some("LocalStorage") =>
                        {
                            local_storage_proto_vals.insert(r);
                        }
                        Op::Mov { src } if local_storage_proto_vals.contains(src) => {
                            local_storage_proto_vals.insert(r);
                        }
                        _ => {}
                    }
                }
                let mut check_escape = |ov: ValueId| {
                    let which = if local_storage_proto_vals.contains(&ov) {
                        Some("LocalStorageProto")
                    } else {
                        resolve_storage_global(fid, ov)
                    };
                    let Some(tag) = which else { return };
                    let safe = match &inst.op {
                        Op::Mov { .. }
                        | Op::Phi { .. }
                        | Op::ThrowUndefinedIfHole { .. }
                        | Op::ThrowUndefinedIfHoleWithName { .. }
                        | Op::Compare { .. }
                        | Op::UnaryOp { .. }
                        | Op::CondBranch { .. }
                        | Op::Branch { .. }
                        | Op::Switch(_)
                        | Op::PutLexVar { .. }
                        | Op::StoreModuleVar { .. } => true,
                        Op::LoadProp { object, name }
                            if *object == ov && tag != "LocalStorageProto" =>
                        {
                            module.sym.resolve(*name) != Some("__proto__")
                        }
                        Op::Call {
                            callee,
                            this,
                            args,
                            kind: CallKind::New,
                        } if tag == "LocalStorage" => {
                            *callee == ov && this.is_none_or(|t| t != ov) && !args.contains(&ov)
                        }
                        Op::Call {
                            callee,
                            this,
                            args,
                            kind: CallKind::Direct | CallKind::Dynamic,
                        } if tag != "LocalStorageProto" => {
                            *callee != ov && !args.contains(&ov) && this.is_none_or(|t| t == ov)
                        }
                        _ => false,
                    };
                    if !safe {
                        if tag == "AppStorage" {
                            app_storage_shadowed = true;
                        } else {
                            local_storage_shadowed = true;
                        }
                    }
                };
                inst.op.for_each_operand(&mut check_escape);
            }
        }
    }

    // 4. Track `this` carriers across both `ViewPU` (`view_class_sites`) and OHOS
    //    lifecycle SDK classes (`sdk_lifecycle_class_sites`: `UIAbility`, `*ExtensionAbility`, …)
    //    so `this.storage = undefined` + `this.storage = new LocalStorage()` is cleanly recognized.
    let mut class_sub_sites: HashMap<InstId, Vec<InstId>> = HashMap::new();
    for (&sub, &sup) in class_super_site {
        let list = class_sub_sites.entry(sup).or_default();
        if !list.contains(&sub) {
            list.push(sub);
        }
    }
    let view_this_vals = if !view_class_sites.is_empty() && !view_related_funcs.is_empty() {
        compute_view_this_vals(module, lex_env, view_related_funcs, view_inst_func_owners)
    } else {
        HashMap::new()
    };

    let mut clean_sdk_inst_owners: HashMap<FuncId, Vec<InstId>> = HashMap::new();
    for (&f, owners) in sdk_inst_func_owners {
        if !non_sdk_func_owners.contains(&f) {
            clean_sdk_inst_owners.insert(f, owners.clone());
        }
    }
    let mut sdk_related_funcs: HashSet<FuncId> = clean_sdk_inst_owners.keys().copied().collect();
    let mut sdk_fn_work: Vec<FuncId> = sdk_related_funcs.iter().copied().collect();
    while let Some(sf) = sdk_fn_work.pop() {
        let Some(sfd) = module.func(sf) else { continue };
        for &b in &sfd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                let inner_fid = match &inst.op {
                    Op::DefineFunc { body, .. } => Some(*body),
                    Op::AllocClosure { func }
                    | Op::CreateGenerator { func }
                    | Op::CreateAsyncGenerator { func } => peel_callable_func(module, *func),
                    _ => None,
                };
                if let Some(cfid) = inner_fid
                    && sdk_related_funcs.insert(cfid)
                {
                    sdk_fn_work.push(cfid);
                }
            }
        }
    }
    let sdk_this_vals = if !clean_sdk_inst_owners.is_empty() {
        compute_view_this_vals(module, lex_env, &sdk_related_funcs, &clean_sdk_inst_owners)
    } else {
        HashMap::new()
    };

    // Track `New(SdkClass)` instance values and identify SDK classes whose instances
    // escape to arbitrary external mutators.
    let mut sdk_inst_vals = sdk_this_vals.clone();
    let mut escaped_sdk_inst_classes: HashSet<InstId> = open_proto_classes.clone();
    for fd in &module.functions {
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                if let Op::Call {
                    callee,
                    kind: CallKind::New | CallKind::NewSpread,
                    ..
                } = &inst.op
                    && let Some(r) = inst.result
                {
                    let pcal = peel_movs(module, *callee);
                    if let Some(cs_list) = val_cls.get(callee).or_else(|| val_cls.get(&pcal)) {
                        let sdk_cs: Vec<InstId> = cs_list
                            .iter()
                            .copied()
                            .filter(|cs| {
                                view_class_sites.contains(cs)
                                    || out.sdk_lifecycle_class_sites.contains(cs)
                            })
                            .collect();
                        if !sdk_cs.is_empty() {
                            sdk_inst_vals.insert(r, sdk_cs);
                        }
                    }
                }
            }
        }
    }
    for _pass in 0..2 {
        for fd in &module.functions {
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    if let Some(inst) = module.inst(iid)
                        && let Some(r) = inst.result
                        && let Op::Mov { src } = &inst.op
                        && !sdk_inst_vals.contains_key(&r)
                        && let Some(cs_list) = sdk_inst_vals.get(src).cloned()
                    {
                        sdk_inst_vals.insert(r, cs_list);
                    }
                }
            }
        }
    }

    for fd in &module.functions {
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                inst.op.for_each_operand(|ov| {
                    if let Some(cs_list) = sdk_inst_vals.get(&ov) {
                        let safe = match &inst.op {
                            Op::Mov { .. }
                            | Op::Phi { .. }
                            | Op::ThrowUndefinedIfHole { .. }
                            | Op::ThrowUndefinedIfHoleWithName { .. }
                            | Op::ThrowIfNotObject { .. }
                            | Op::Compare { .. }
                            | Op::UnaryOp { .. }
                            | Op::BinaryOp { .. }
                            | Op::TestProp { .. }
                            | Op::CondBranch { .. }
                            | Op::Branch { .. }
                            | Op::Switch(_)
                            | Op::PutLexVar { .. } => true,
                            Op::Return { value: Some(rv) } if *rv == ov => {
                                fd.kind == FunctionKind::Constructor
                            }
                            Op::LoadProp { object, name } if *object == ov => {
                                module.sym.resolve(*name) != Some("__proto__")
                            }
                            Op::LoadSuper { this_value, .. } => *this_value == ov,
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
                            } if *object == ov && *value != ov => {
                                module.sym.resolve(*name) != Some("__proto__")
                            }
                            Op::DefineMethod {
                                object,
                                name,
                                func: mval,
                                ..
                            } if *object == ov && *mval != ov => {
                                module.sym.resolve(*name) != Some("__proto__")
                            }
                            Op::Call {
                                callee,
                                this,
                                args,
                                kind,
                            } => {
                                if matches!(
                                    kind,
                                    CallKind::Super
                                        | CallKind::SuperSpread
                                        | CallKind::SuperForwardAllArgs
                                ) {
                                    *callee != ov
                                        && (*kind == CallKind::SuperForwardAllArgs
                                            || !args.contains(&ov))
                                } else {
                                    *callee != ov && *this == Some(ov) && !args.contains(&ov)
                                }
                            }
                            _ => false,
                        };
                        if !safe {
                            for &cs in cs_list {
                                escaped_sdk_inst_classes.insert(cs);
                            }
                        }
                    }
                });
            }
        }
    }

    let family_all_sites = |start_site: InstId| -> Vec<InstId> {
        let mut sites = Vec::new();
        let mut cur = start_site;
        let mut up_vis = HashSet::new();
        while up_vis.len() < 64 && up_vis.insert(cur) {
            sites.push(cur);
            match class_super_site.get(&cur) {
                Some(&sup) => cur = sup,
                None => break,
            }
        }
        let mut stack = sites.clone();
        let mut dn_vis: HashSet<InstId> = sites.iter().copied().collect();
        while let Some(c) = stack.pop() {
            if let Some(subs) = class_sub_sites.get(&c) {
                for &sub in subs {
                    if dn_vis.len() < 128 && dn_vis.insert(sub) {
                        sites.push(sub);
                        stack.push(sub);
                    }
                }
            }
        }
        sites
    };

    // 5. Seed confirmed `LocalStorage` instance values (`LocalStorage.GetShared()`,
    //    `new LocalStorage(...)`, unshadowed `ViewPU` `this.__localStorage_` / `this.storage`)
    //    and propagate across clean SSA, lexical, module, and SDK class instance fields
    //    (skipping `is_nullish_val` initializers such as `this.storage = undefined`).
    let mut non_nullish_written_sdk_props: HashSet<(InstId, Sym)> = HashSet::new();
    for fd in &module.functions {
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                if let Op::StoreProp {
                    object,
                    name,
                    value,
                }
                | Op::StoreOwnPropName {
                    object,
                    name,
                    value,
                    ..
                } = &inst.op
                    && !is_nullish_val(module, *value)
                {
                    let pobj = peel_movs(module, *object);
                    if let Some(owners) = sdk_inst_vals
                        .get(object)
                        .or_else(|| sdk_inst_vals.get(&pobj))
                    {
                        for &cs in owners {
                            non_nullish_written_sdk_props.insert((cs, *name));
                        }
                    }
                } else if let Op::DefineMethod { object, name, .. } = &inst.op {
                    let pobj = peel_movs(module, *object);
                    if let Some(owners) = sdk_inst_vals
                        .get(object)
                        .or_else(|| sdk_inst_vals.get(&pobj))
                    {
                        for &cs in owners {
                            non_nullish_written_sdk_props.insert((cs, *name));
                        }
                    }
                }
            }
        }
    }

    let mut confirmed_ls_vals: HashSet<ValueId> = HashSet::new();
    let mut ls_base_seeds: HashSet<ValueId> = HashSet::new();
    let mut cand_sdk_prop_loads: Vec<(InstId, ValueId, Sym, Vec<InstId>)> = Vec::new();
    let mut sdk_prop_stores: Vec<(Vec<InstId>, Sym, ValueId, bool)> = Vec::new();
    let mut unmapped_lex_puts: HashSet<(ClassId, u8, u16)> = HashSet::new();

    for (fi, fd) in module.functions.iter().enumerate() {
        if fd.blocks.is_empty() {
            continue;
        }
        let fid = FuncId::new(fi as u32);
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::PutLexVar { slot, kind, .. } => {
                        if *kind == LexEnvKind::Patch || lex_env.env_ids_at(iid).is_empty() {
                            let ktag = match kind {
                                LexEnvKind::Plain => 0,
                                LexEnvKind::Sendable => 1,
                                LexEnvKind::Patch => 2,
                            };
                            unmapped_lex_puts.insert((fd.class_id, ktag, *slot));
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
                    } if !is_nullish_val(module, *value) => {
                        let pobj = peel_movs(module, *object);
                        if let Some(owners) = sdk_inst_vals
                            .get(object)
                            .or_else(|| sdk_inst_vals.get(&pobj))
                        {
                            sdk_prop_stores.push((owners.clone(), *name, *value, false));
                        }
                    }
                    Op::DefineMethod {
                        object,
                        name,
                        func: mval,
                        ..
                    } => {
                        let pobj = peel_movs(module, *object);
                        if let Some(owners) = sdk_inst_vals
                            .get(object)
                            .or_else(|| sdk_inst_vals.get(&pobj))
                        {
                            sdk_prop_stores.push((owners.clone(), *name, *mval, true));
                        }
                    }
                    Op::LoadProp { object, name } if !local_storage_shadowed => {
                        let recv = peel_movs(module, *object);
                        let is_builtin_view_ls = matches!(
                            module.sym.resolve(*name),
                            Some("__localStorage_" | "storage")
                        ) && view_this_vals
                            .get(object)
                            .or_else(|| view_this_vals.get(&recv))
                            .is_some_and(|owners| {
                                !owners.is_empty()
                                    && owners.iter().all(|&cs| {
                                        let fam = family_all_sites(cs);
                                        !view_family_defines_member_in(
                                            cs,
                                            *name,
                                            class_super_site,
                                            &class_sub_sites,
                                            own_non_bridge_inst_members,
                                            bridges_by_class_prop,
                                            accessor_lookup,
                                        ) && fam.iter().all(|&fcs| {
                                            !escaped_sdk_inst_classes.contains(&fcs)
                                                && !non_nullish_written_sdk_props
                                                    .contains(&(fcs, *name))
                                        })
                                    })
                            });
                        if is_builtin_view_ls {
                            out.view_local_storage_loads.insert(iid);
                            if let Some(r) = inst.result {
                                ls_base_seeds.insert(r);
                                confirmed_ls_vals.insert(r);
                            }
                        } else if let Some(r) = inst.result
                            && let Some(owners) = sdk_this_vals
                                .get(object)
                                .or_else(|| sdk_this_vals.get(&recv))
                            && !owners.is_empty()
                        {
                            cand_sdk_prop_loads.push((iid, r, *name, owners.clone()));
                        }
                    }
                    Op::Call {
                        callee,
                        args,
                        kind: CallKind::New,
                        ..
                    } if !local_storage_shadowed
                        && resolve_storage_global(fid, *callee) == Some("LocalStorage") =>
                    {
                        out.storage_api_calls.insert(
                            iid,
                            ChannelApiCall::NewHandle {
                                domain: ChannelDomain::DOMAIN_1,
                                init_obj: args.first().copied(),
                            },
                        );
                        if args.first().is_some_and(|&v| {
                            !is_nullish_val(module, v)
                                && !is_definitely_pure_primitive_val(module, v)
                        }) {
                            super::sdk::record_writer(out, ChannelDomain::DOMAIN_1, fid, None);
                        }
                        if let Some(r) = inst.result {
                            ls_base_seeds.insert(r);
                            confirmed_ls_vals.insert(r);
                        }
                    }
                    Op::Call {
                        callee,
                        this,
                        kind: CallKind::Direct | CallKind::Dynamic,
                        ..
                    } if !local_storage_shadowed => {
                        let pcal = peel_movs(module, *callee);
                        if let Some(ValueDef::Inst(liid)) = module.value(pcal).map(|v| v.def)
                            && let Some(Op::LoadProp { object, name }) =
                                module.inst(liid).map(|i| &i.op)
                            && matches!(module.sym.resolve(*name), Some("GetShared" | "getShared"))
                            && this
                                .is_none_or(|t| peel_movs(module, t) == peel_movs(module, *object))
                            && resolve_storage_global(fid, *object) == Some("LocalStorage")
                        {
                            out.storage_api_calls.insert(
                                iid,
                                ChannelApiCall::SharedHandle {
                                    domain: ChannelDomain::DOMAIN_1,
                                },
                            );
                            if let Some(r) = inst.result {
                                ls_base_seeds.insert(r);
                                confirmed_ls_vals.insert(r);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    if !confirmed_ls_vals.is_empty() {
        let mut ls_lex: HashMap<(u32, u16), (bool, bool)> = HashMap::new();
        let mut ls_mod: HashMap<ModuleSlotRef, (bool, bool)> = HashMap::new();
        let mut ls_sdk_prop: HashMap<(InstId, Sym), (bool, bool)> = HashMap::new();

        for _pass in 0..4 {
            ls_lex.clear();
            ls_mod.clear();
            ls_sdk_prop.clear();

            for &(ref owners, prop, val, force_bad) in &sdk_prop_stores {
                let is_ls = !force_bad
                    && (confirmed_ls_vals.contains(&val)
                        || confirmed_ls_vals.contains(&peel_movs(module, val)));
                for &cs in owners {
                    let entry = ls_sdk_prop.entry((cs, prop)).or_insert((false, false));
                    if is_ls {
                        entry.0 = true;
                    } else {
                        entry.1 = true;
                    }
                }
            }

            for &(class_id, iid) in carrier_insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::PutLexVar {
                        slot, value, kind, ..
                    } if *kind != LexEnvKind::Patch => {
                        if is_nullish_val(module, *value) {
                            continue;
                        }
                        let is_ls = confirmed_ls_vals.contains(value)
                            || confirmed_ls_vals.contains(&peel_movs(module, *value));
                        for &eid in lex_env.env_ids_at(iid) {
                            let entry = ls_lex.entry((eid, *slot)).or_insert((false, false));
                            if is_ls {
                                entry.0 = true;
                            } else {
                                entry.1 = true;
                            }
                        }
                    }
                    Op::StoreModuleVar { index, value } if links.has_multi_record_esm() => {
                        if is_nullish_val(module, *value) {
                            continue;
                        }
                        let is_ls = confirmed_ls_vals.contains(value)
                            || confirmed_ls_vals.contains(&peel_movs(module, *value));
                        let sr = ModuleSlotRef {
                            class_id,
                            slot: *index,
                        };
                        let entry = ls_mod.entry(sr).or_insert((false, false));
                        if is_ls {
                            entry.0 = true;
                        } else {
                            entry.1 = true;
                        }
                    }
                    _ => {}
                }
            }

            for &(_load_iid, r, prop, ref owners) in &cand_sdk_prop_loads {
                if ls_base_seeds.contains(&r) {
                    continue;
                }
                let ok = owners.iter().all(|&cs| {
                    if view_family_defines_member_in(
                        cs,
                        prop,
                        class_super_site,
                        &class_sub_sites,
                        own_non_bridge_inst_members,
                        bridges_by_class_prop,
                        accessor_lookup,
                    ) {
                        return false;
                    }
                    let fam = family_all_sites(cs);
                    let mut fam_has_ls = false;
                    for fcs in fam {
                        if escaped_sdk_inst_classes.contains(&fcs) {
                            return false;
                        }
                        if let Some(&(h_ls, h_bad)) = ls_sdk_prop.get(&(fcs, prop)) {
                            if h_bad {
                                return false;
                            }
                            fam_has_ls |= h_ls;
                        }
                    }
                    fam_has_ls
                });
                if ok {
                    confirmed_ls_vals.insert(r);
                } else {
                    confirmed_ls_vals.remove(&r);
                }
            }

            for &(class_id, iid) in carrier_insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::Mov { src }
                    | Op::ThrowUndefinedIfHole { value: src, .. }
                    | Op::ThrowUndefinedIfHoleWithName { value: src, .. } => {
                        if let Some(r) = inst.result
                            && !ls_base_seeds.contains(&r)
                        {
                            if confirmed_ls_vals.contains(src) {
                                confirmed_ls_vals.insert(r);
                            } else {
                                confirmed_ls_vals.remove(&r);
                            }
                        }
                    }
                    Op::Phi { entries } => {
                        if let Some(r) = inst.result
                            && !ls_base_seeds.contains(&r)
                        {
                            let has_ls = entries
                                .iter()
                                .any(|(_, inc)| confirmed_ls_vals.contains(inc));
                            let all_ok = !entries.is_empty()
                                && entries.iter().all(|(_, inc)| {
                                    is_nullish_val(module, *inc) || confirmed_ls_vals.contains(inc)
                                });
                            if has_ls && all_ok {
                                confirmed_ls_vals.insert(r);
                            } else {
                                confirmed_ls_vals.remove(&r);
                            }
                        }
                    }
                    Op::GetLexVar { slot, kind, .. } if *kind != LexEnvKind::Patch => {
                        if let Some(r) = inst.result
                            && !ls_base_seeds.contains(&r)
                        {
                            let ktag = match kind {
                                LexEnvKind::Plain => 0,
                                LexEnvKind::Sendable => 1,
                                LexEnvKind::Patch => 2,
                            };
                            let eids = lex_env.env_ids_at(iid);
                            let ok = !unmapped_lex_puts.contains(&(class_id, ktag, *slot))
                                && !eids.is_empty()
                                && eids.iter().all(|&eid| {
                                    ls_lex
                                        .get(&(eid, *slot))
                                        .is_some_and(|&(h_ls, h_bad)| h_ls && !h_bad)
                                });
                            if ok {
                                confirmed_ls_vals.insert(r);
                            } else {
                                confirmed_ls_vals.remove(&r);
                            }
                        }
                    }
                    Op::LoadModuleVar { index, kind } if links.has_multi_record_esm() => {
                        if let Some(r) = inst.result
                            && !ls_base_seeds.contains(&r)
                        {
                            let slots: Vec<ModuleSlotRef> = if kind.is_local() {
                                vec![ModuleSlotRef {
                                    class_id,
                                    slot: *index,
                                }]
                            } else if let Some(t) = links.external_load(class_id, *index)
                                && !t.unresolved_external
                                && t.namespace_classes.is_empty()
                            {
                                t.slots.clone()
                            } else {
                                Vec::new()
                            };
                            let ok = !slots.is_empty()
                                && slots.iter().all(|sr| {
                                    ls_mod.get(sr).is_some_and(|&(h_ls, h_bad)| h_ls && !h_bad)
                                });
                            if ok {
                                confirmed_ls_vals.insert(r);
                            } else {
                                confirmed_ls_vals.remove(&r);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    PropagatedStorageHandles {
        app_storage_shadowed,
        local_storage_shadowed,
        confirmed_ls_vals,
        view_this_vals,
        class_sub_sites,
    }
}
