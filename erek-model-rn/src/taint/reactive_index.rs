//! Phase-1 and Phase-2 [`ReactiveTaintIndex`] builders for React Native
//! (`DeviceEventEmitter` / `NativeEventEmitter` `DOMAIN_2`, `MMKV` `DOMAIN_3`,
//! and Metro/CJS callable export linking; `ADR-26` §3, `#110`).

use std::collections::{BTreeMap, BTreeSet};

use erek_analysis::callgraph::{CandChannelOp, ChannelApiCall, ChannelDomain};
use erek_analysis::dataflow::{const_string_sym, peel_movs};
use erek_ir::consts::Const;
use erek_ir::frame::FrameSlots;
use erek_ir::function::{Inst, ValueDef};
use erek_ir::id::{FuncId, InstId, Sym, ValueId};
use erek_ir::module::{Module, ModuleRecordKind};
use erek_ir::op::{CallKind, LexEnvKind, Op};
use erek_taint::gap::resolve_callback_funcs;
use erek_taint::platform::{ReactiveTaintBuildCtx, ReactiveTaintViewCtx};
use erek_taint::reactive::{DeclareWatchInfo, ReactiveTaintIndex, channel_sym_or_any};

use crate::lifecycle::resolve_rn_callee_name;
use crate::metro::{
    classify_interop_callee_in_class, const_string_from_val, peel_closure_func, sym_str,
};

/// Phase 1: construct the initial React Native [`ReactiveTaintIndex`] covering
/// `DeviceEventEmitter` / `NativeEventEmitter` (`DOMAIN_2`) and `MMKV`
/// (`DOMAIN_3`) channel reads/writes.
#[must_use]
pub(super) fn build_rn_reactive_taint(ctx: &ReactiveTaintBuildCtx<'_>) -> ReactiveTaintIndex {
    let mut idx = ReactiveTaintIndex::from_reactive_model_bridges(ctx.module, ctx.reactive_model);
    let mut mmkv_new_sites: BTreeSet<InstId> = BTreeSet::new();

    for (&iid, api) in &ctx.reactive_model.channel_api_calls {
        let Some(fid) = ctx.links.inst_func(ctx.module, iid) else {
            continue;
        };
        match *api {
            ChannelApiCall::Write { domain, key, value } => {
                register_channel_write(&mut idx, iid, domain, key, value);
            }
            ChannelApiCall::Read { domain, key } => {
                register_channel_read(&mut idx, iid, fid, domain, key);
            }
            ChannelApiCall::NewHandle {
                domain: ChannelDomain::Domain3,
                ..
            } => {
                mmkv_new_sites.insert(iid);
                idx.insert_scoped_handle_new(ChannelDomain::Domain3, iid);
                idx.bookkeeping_noop_calls.insert(iid);
            }
            ChannelApiCall::NewHandle { .. } | ChannelApiCall::SharedHandle { .. } => {
                idx.bookkeeping_noop_calls.insert(iid);
            }
            ChannelApiCall::Keys | ChannelApiCall::PrimitiveNoop => {
                idx.bookkeeping_noop_calls.insert(iid);
                if is_has_like_call(ctx.module, iid) {
                    idx.confirmed_channel_has_calls.insert(iid);
                }
            }
        }
    }

    if !mmkv_new_sites.is_empty() {
        for (&iid, cand) in &ctx.reactive_model.cand_channel_handle_calls {
            let hits_mmkv = ctx
                .oracle
                .may_sites_at(cand.recv, iid)
                .iter()
                .any(|s| mmkv_new_sites.contains(&s));
            if !hits_mmkv {
                continue;
            }
            match cand.op {
                CandChannelOp::Write { key, value } => {
                    register_channel_write(&mut idx, iid, cand.domain, key, value);
                }
                CandChannelOp::Read { key } => {
                    register_channel_read(&mut idx, iid, cand.func, cand.domain, key);
                }
                CandChannelOp::Keys | CandChannelOp::PrimitiveNoop => {
                    idx.bookkeeping_noop_calls.insert(iid);
                    if matches!(
                        sym_str(ctx.module, cand.method_sym),
                        "contains" | "has" | "listenerCount"
                    ) {
                        idx.confirmed_channel_has_calls.insert(iid);
                    }
                }
                CandChannelOp::Wrapper { .. } => {}
            }
        }
    }

    for dom in ChannelDomain::ALL {
        let reader_funcs = idx.dynamic_reader_funcs_mut(dom);
        reader_funcs.sort_unstable();
        reader_funcs.dedup();
    }
    idx.channel_global_readers.sort_unstable();
    idx.channel_global_readers.dedup();
    idx
}

fn register_channel_write(
    idx: &mut ReactiveTaintIndex,
    iid: InstId,
    domain: ChannelDomain,
    key: Option<Sym>,
    value: ValueId,
) {
    let csym = channel_sym_or_any(domain, key);
    idx.channel_write_calls
        .entry(iid)
        .or_default()
        .push((csym, value));
    idx.confirmed_channel_writes.insert(iid, domain);
    idx.channel_value_operands.push((csym, iid, value));
    idx.channel_writes_by_sym
        .entry(csym)
        .or_default()
        .push((iid, value));
    if key.is_none() {
        idx.set_dynamic_writer(domain);
    }
}

fn register_channel_read(
    idx: &mut ReactiveTaintIndex,
    iid: InstId,
    fid: FuncId,
    domain: ChannelDomain,
    key: Option<Sym>,
) {
    let csym = channel_sym_or_any(domain, key);
    idx.channel_read_calls.insert(iid, csym);
    idx.confirmed_channel_reads.insert(iid, domain);
    idx.channel_global_readers.push((csym, fid));
    if key.is_none() {
        idx.push_dynamic_reader(domain, fid);
    }
}

fn is_has_like_call(module: &Module, iid: InstId) -> bool {
    let Some(Op::Call { callee, .. }) = module.inst(iid).map(|i| &i.op) else {
        return false;
    };
    let root = peel_movs(module, *callee);
    let Some(ValueDef::Inst(liid)) = module.value(root).map(|v| v.def) else {
        return false;
    };
    let Some(Op::LoadProp { name, .. }) = module.inst(liid).map(|i| &i.op) else {
        return false;
    };
    matches!(sym_str(module, *name), "contains" | "has" | "listenerCount")
}

/// Phase 2: wire `DeviceEventEmitter.emit(event, payload)` -> matching
/// `DeviceEventEmitter.addListener(event, cb)` callbacks (`DeclareWatchInfo` +
/// `gap_edges`) and resolve cross-module Metro/CJS `RequireModule` callable exports.
pub(super) fn populate_rn_view_edges(
    ctx: &ReactiveTaintViewCtx<'_, '_>,
    index: &mut ReactiveTaintIndex,
    gap_edges: &mut BTreeMap<InstId, Vec<FuncId>>,
) {
    wire_device_event_emitter_edges(ctx, index, gap_edges);
    wire_cjs_require_callable_edges(ctx, gap_edges);
}

fn wire_device_event_emitter_edges(
    ctx: &ReactiveTaintViewCtx<'_, '_>,
    index: &mut ReactiveTaintIndex,
    gap_edges: &mut BTreeMap<InstId, Vec<FuncId>>,
) {
    let module = ctx.module();
    let links = ctx.links();
    let rm_opt = ctx.reactive_model();
    let oracle = ctx.oracle();

    let resolve_key = |kv: ValueId| -> Option<Sym> {
        const_string_sym(module, kv)
            .or_else(|| rm_opt.and_then(|rm| rm.const_strings.const_string_sym(module, kv)))
    };

    let mut listeners: Vec<(Option<Sym>, Vec<FuncId>)> = Vec::new();
    let mut emits: Vec<(InstId, Option<Sym>, ValueId, ValueId)> = Vec::new();

    for (fi, fd) in module.functions.iter().enumerate() {
        if fd.is_external || fd.blocks.is_empty() {
            continue;
        }
        let fid = FuncId::new(fi as u32);
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(Inst {
                    op:
                        Op::Call {
                            callee,
                            this,
                            args,
                            kind: CallKind::Direct | CallKind::Dynamic,
                        },
                    ..
                }) = module.inst(iid)
                else {
                    continue;
                };
                let Some(cname) = resolve_rn_callee_name(module, links, fid, *callee) else {
                    continue;
                };
                match cname.as_str() {
                    "DeviceEventEmitter.addListener"
                    | "RCTDeviceEventEmitter.addListener"
                    | "NativeEventEmitter.addListener"
                    | "EventEmitter.addListener" => {
                        if let (Some(&kv), Some(&cbv)) = (args.first(), args.get(1)) {
                            let cbs = resolve_callback_funcs(module, &oracle, cbv, iid);
                            if !cbs.is_empty() {
                                listeners.push((resolve_key(kv), cbs));
                            }
                        }
                    }
                    "DeviceEventEmitter.emit"
                    | "RCTDeviceEventEmitter.emit"
                    | "NativeEventEmitter.emit"
                    | "EventEmitter.emit" => {
                        if let (Some(&kv), Some(&payload)) = (args.first(), args.get(1)) {
                            let recv = this.unwrap_or(*callee);
                            emits.push((iid, resolve_key(kv), recv, payload));
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    if listeners.is_empty() || emits.is_empty() {
        return;
    }

    for (emit_iid, emit_key, recv, payload) in emits {
        let mut matched: BTreeSet<FuncId> = BTreeSet::new();
        for (listen_key, cbs) in &listeners {
            if emit_key.is_none() || listen_key.is_none() || emit_key == *listen_key {
                matched.extend(cbs.iter().copied());
            }
        }
        if matched.is_empty() {
            continue;
        }
        let watch_funcs: Vec<FuncId> = matched.into_iter().collect();
        let csym = channel_sym_or_any(ChannelDomain::DOMAIN_2, emit_key);
        for &cb_fid in &watch_funcs {
            index.channel_global_readers.push((csym, cb_fid));
        }
        merge_gap_callees(gap_edges, emit_iid, &watch_funcs);
        index.declare_watch_calls.insert(
            emit_iid,
            DeclareWatchInfo {
                recv_this: recv,
                prop_arg: payload,
                watch_funcs,
            },
        );
    }
    index.channel_global_readers.sort_unstable();
    index.channel_global_readers.dedup();
}

#[derive(Clone, Default)]
struct CjsCallableExports {
    direct: Vec<FuncId>,
    named: BTreeMap<String, Vec<FuncId>>,
}

fn wire_cjs_require_callable_edges(
    ctx: &ReactiveTaintViewCtx<'_, '_>,
    gap_edges: &mut BTreeMap<InstId, Vec<FuncId>>,
) {
    let module = ctx.module();
    let links = ctx.links();
    let lex_env = ctx.static_lex_env();
    let exports_by_entry = collect_cjs_callable_exports(module);
    if exports_by_entry.is_empty() {
        return;
    }

    let mut req_vals: BTreeMap<ValueId, Vec<FuncId>> = BTreeMap::new();
    let mut call_vals: BTreeMap<ValueId, Vec<FuncId>> = BTreeMap::new();
    let mut lex_reqs: BTreeMap<(u32, u16), Vec<FuncId>> = BTreeMap::new();
    let mut lex_calls: BTreeMap<(u32, u16), Vec<FuncId>> = BTreeMap::new();

    for (fi, fd) in module.functions.iter().enumerate() {
        if fd.is_external || fd.blocks.is_empty() {
            continue;
        }
        let fid = FuncId::new(fi as u32);
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                if let Some(Inst {
                    op: Op::RequireModule { specifier },
                    result: Some(res),
                    ..
                }) = module.inst(iid)
                {
                    let targets = links.resolve_require_module(module, Some(fid), *specifier);
                    if !targets.is_empty() {
                        let mut direct_fns = BTreeSet::new();
                        for &efid in &targets {
                            if let Some(ex) = exports_by_entry.get(&efid) {
                                direct_fns.extend(ex.direct.iter().copied());
                            }
                        }
                        req_vals.insert(*res, targets);
                        if !direct_fns.is_empty() {
                            call_vals.insert(*res, direct_fns.into_iter().collect());
                        }
                    }
                }
            }
        }
    }

    if req_vals.is_empty() {
        return;
    }

    for _pass in 0..3 {
        let mut changed = false;
        for fd in &module.functions {
            if fd.is_external || fd.blocks.is_empty() {
                continue;
            }
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::Mov { src } => {
                            if let Some(res) = inst.result {
                                if let Some(ts) = req_vals.get(src).cloned() {
                                    changed |= extend_unique(req_vals.entry(res).or_default(), &ts);
                                }
                                if let Some(cs) = call_vals.get(src).cloned() {
                                    changed |=
                                        extend_unique(call_vals.entry(res).or_default(), &cs);
                                }
                            }
                        }
                        Op::Phi { entries } => {
                            if let Some(res) = inst.result {
                                for (_, inc) in entries {
                                    if let Some(ts) = req_vals.get(inc).cloned() {
                                        changed |=
                                            extend_unique(req_vals.entry(res).or_default(), &ts);
                                    }
                                    if let Some(cs) = call_vals.get(inc).cloned() {
                                        changed |=
                                            extend_unique(call_vals.entry(res).or_default(), &cs);
                                    }
                                }
                            }
                        }
                        Op::PutLexVar {
                            slot, value, kind, ..
                        } if *kind != LexEnvKind::Patch => {
                            let pv = peel_movs(module, *value);
                            if let Some(ts) =
                                req_vals.get(value).or_else(|| req_vals.get(&pv)).cloned()
                            {
                                for &eid in lex_env.env_ids_at(iid) {
                                    changed |= extend_unique(
                                        lex_reqs.entry((eid, *slot)).or_default(),
                                        &ts,
                                    );
                                }
                            }
                            if let Some(cs) =
                                call_vals.get(value).or_else(|| call_vals.get(&pv)).cloned()
                            {
                                for &eid in lex_env.env_ids_at(iid) {
                                    changed |= extend_unique(
                                        lex_calls.entry((eid, *slot)).or_default(),
                                        &cs,
                                    );
                                }
                            }
                        }
                        Op::GetLexVar { slot, kind, .. } if *kind != LexEnvKind::Patch => {
                            if let Some(res) = inst.result {
                                for &eid in lex_env.env_ids_at(iid) {
                                    if let Some(ts) = lex_reqs.get(&(eid, *slot)).cloned() {
                                        changed |=
                                            extend_unique(req_vals.entry(res).or_default(), &ts);
                                    }
                                    if let Some(cs) = lex_calls.get(&(eid, *slot)).cloned() {
                                        changed |=
                                            extend_unique(call_vals.entry(res).or_default(), &cs);
                                    }
                                }
                            }
                        }
                        Op::LoadProp { object, name } => {
                            if let Some(res) = inst.result {
                                let po = peel_movs(module, *object);
                                if let Some(ts) =
                                    req_vals.get(object).or_else(|| req_vals.get(&po)).cloned()
                                {
                                    let prop = sym_str(module, *name);
                                    if prop == "default" {
                                        changed |=
                                            extend_unique(req_vals.entry(res).or_default(), &ts);
                                    }
                                    let mut prop_fns = Vec::new();
                                    for &efid in &ts {
                                        if let Some(ex) = exports_by_entry.get(&efid) {
                                            if let Some(fs) = ex.named.get(prop) {
                                                prop_fns.extend(fs.iter().copied());
                                            }
                                            if prop == "default" {
                                                prop_fns.extend(ex.direct.iter().copied());
                                            }
                                        }
                                    }
                                    if !prop_fns.is_empty() {
                                        changed |= extend_unique(
                                            call_vals.entry(res).or_default(),
                                            &prop_fns,
                                        );
                                    }
                                }
                            }
                        }
                        Op::LoadPropDyn { object, key } => {
                            if let Some(res) = inst.result
                                && let Some(prop) = const_string_from_val(module, *key)
                            {
                                let po = peel_movs(module, *object);
                                if let Some(ts) =
                                    req_vals.get(object).or_else(|| req_vals.get(&po)).cloned()
                                {
                                    if prop == "default" {
                                        changed |=
                                            extend_unique(req_vals.entry(res).or_default(), &ts);
                                    }
                                    let mut prop_fns = Vec::new();
                                    for &efid in &ts {
                                        if let Some(ex) = exports_by_entry.get(&efid) {
                                            if let Some(fs) = ex.named.get(&prop) {
                                                prop_fns.extend(fs.iter().copied());
                                            }
                                            if prop == "default" {
                                                prop_fns.extend(ex.direct.iter().copied());
                                            }
                                        }
                                    }
                                    if !prop_fns.is_empty() {
                                        changed |= extend_unique(
                                            call_vals.entry(res).or_default(),
                                            &prop_fns,
                                        );
                                    }
                                }
                            }
                        }
                        Op::Call {
                            callee,
                            args,
                            kind: CallKind::Direct | CallKind::Dynamic,
                            ..
                        } if args.len() == 1
                            && classify_interop_callee_in_class(
                                module,
                                Some(fd.class_id),
                                *callee,
                            )
                            .is_some() =>
                        {
                            if let Some(res) = inst.result {
                                let arg0 = args[0];
                                let pa0 = peel_movs(module, arg0);
                                if let Some(ts) =
                                    req_vals.get(&arg0).or_else(|| req_vals.get(&pa0)).cloned()
                                {
                                    changed |= extend_unique(req_vals.entry(res).or_default(), &ts);
                                }
                                if let Some(cs) = call_vals
                                    .get(&arg0)
                                    .or_else(|| call_vals.get(&pa0))
                                    .cloned()
                                {
                                    changed |=
                                        extend_unique(call_vals.entry(res).or_default(), &cs);
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    for fd in &module.functions {
        if fd.is_external || fd.blocks.is_empty() {
            continue;
        }
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                if ctx.call_has_body_callee(iid) {
                    continue;
                }
                if let Some(Inst {
                    op:
                        Op::Call {
                            callee,
                            kind: CallKind::Direct | CallKind::Dynamic,
                            ..
                        },
                    ..
                }) = module.inst(iid)
                {
                    let pc = peel_movs(module, *callee);
                    if let Some(targets) = call_vals.get(callee).or_else(|| call_vals.get(&pc)) {
                        merge_gap_callees(gap_edges, iid, targets);
                    }
                }
            }
        }
    }
}

fn collect_cjs_callable_exports(module: &Module) -> BTreeMap<FuncId, CjsCallableExports> {
    let mut out: BTreeMap<FuncId, CjsCallableExports> = BTreeMap::new();
    for rec in &module.module_records {
        if !matches!(
            rec.kind,
            ModuleRecordKind::Metro { .. } | ModuleRecordKind::Cjs { .. }
        ) {
            continue;
        }
        let Some(efid) = rec.entry_func else { continue };
        let Some(fd) = module.func(efid) else {
            continue;
        };
        if fd.is_external || fd.blocks.is_empty() {
            continue;
        }

        let h = FrameSlots::of(module, fd).formal_offset();
        let formal_count = fd.params.len().saturating_sub(h);
        let mut module_vals: BTreeSet<ValueId> = BTreeSet::new();
        let mut exports_vals: BTreeSet<ValueId> = BTreeSet::new();
        if formal_count >= 6 {
            if let Some(&mv) = fd.params.get(h + 4) {
                module_vals.insert(mv);
            }
            if let Some(&ev) = fd.params.get(h + 5) {
                exports_vals.insert(ev);
            }
        } else if formal_count >= 3 {
            if let Some(&ev) = fd.params.get(h) {
                exports_vals.insert(ev);
            }
            if let Some(&mv) = fd.params.get(h + 2) {
                module_vals.insert(mv);
            }
        }

        let mut exp_info = CjsCallableExports::default();
        let mut export_bag_objs: BTreeSet<ValueId> = BTreeSet::new();

        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::LoadProp { object, name } if sym_str(module, *name) == "exports" => {
                        let po = peel_movs(module, *object);
                        if (module_vals.contains(object) || module_vals.contains(&po))
                            && let Some(res) = inst.result
                        {
                            exports_vals.insert(res);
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
                    }
                    | Op::DefineMethod {
                        object,
                        name,
                        func: value,
                        ..
                    } => {
                        let po = peel_movs(module, *object);
                        let prop = sym_str(module, *name);
                        if prop == "exports"
                            && (module_vals.contains(object) || module_vals.contains(&po))
                        {
                            record_exported_bag_or_fn(
                                module,
                                *value,
                                &mut exp_info,
                                &mut export_bag_objs,
                            );
                        } else if (exports_vals.contains(object)
                            || exports_vals.contains(&po)
                            || export_bag_objs.contains(&po))
                            && let Some(fn_fid) = peel_valid_func(module, *value)
                        {
                            let _ = extend_unique(
                                exp_info.named.entry(prop.to_owned()).or_default(),
                                &[fn_fid],
                            );
                        }
                    }
                    Op::Return { value: Some(rv) } => {
                        record_exported_bag_or_fn(module, *rv, &mut exp_info, &mut export_bag_objs);
                    }
                    _ => {}
                }
            }
        }

        if !exp_info.direct.is_empty() || !exp_info.named.is_empty() {
            out.insert(efid, exp_info);
        }
    }
    out
}

fn record_exported_bag_or_fn(
    module: &Module,
    val: ValueId,
    exp_info: &mut CjsCallableExports,
    export_bag_objs: &mut BTreeSet<ValueId>,
) {
    if let Some(fn_fid) = peel_valid_func(module, val) {
        let _ = extend_unique(&mut exp_info.direct, &[fn_fid]);
        return;
    }
    let root = peel_movs(module, val);
    export_bag_objs.insert(root);
    if let Some(ValueDef::Inst(iid)) = module.value(root).map(|v| v.def)
        && let Some(Op::AllocObject { shape }) = module.inst(iid).map(|i| &i.op)
        && let Some(Const::ObjectLiteral { keys, values }) = module.consts.get(*shape)
    {
        for (&kc, &vc) in keys.iter().zip(values.iter()) {
            if let (Some(Const::String(ks)), Some(Const::MethodRef { func, .. })) =
                (module.consts.get(kc), module.consts.get(vc))
                && module
                    .func(*func)
                    .is_some_and(|f| !f.is_external && !f.blocks.is_empty())
            {
                let k = sym_str(module, *ks);
                if !k.is_empty() {
                    let _ =
                        extend_unique(exp_info.named.entry(k.to_owned()).or_default(), &[*func]);
                }
            }
        }
    }
}

fn peel_valid_func(module: &Module, val: ValueId) -> Option<FuncId> {
    let fid = peel_closure_func(module, val)?;
    module
        .func(fid)
        .is_some_and(|fd| !fd.is_external && !fd.blocks.is_empty())
        .then_some(fid)
}

fn extend_unique(dst: &mut Vec<FuncId>, items: &[FuncId]) -> bool {
    let mut added = false;
    for &f in items {
        if !dst.contains(&f) && dst.len() < 32 {
            dst.push(f);
            added = true;
        }
    }
    if added {
        dst.sort_unstable();
    }
    added
}

fn merge_gap_callees(
    gap_edges: &mut BTreeMap<InstId, Vec<FuncId>>,
    call: InstId,
    callees: &[FuncId],
) {
    let entry = gap_edges.entry(call).or_default();
    for &f in callees {
        if !entry.contains(&f) {
            entry.push(f);
        }
    }
    entry.sort_unstable();
}
