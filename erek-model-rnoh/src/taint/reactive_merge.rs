//! Deterministic merging of OpenHarmony + React Native [`ReactiveModelIndex`],
//! [`ReactiveTaintIndex`], and cross-bridge `emitDeviceEvent` ↔ `addListener`
//! watch/gap edges (`ADR-26` §3, `#111`).

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use erek_analysis::callgraph::{ChannelDomain, ReactiveModelIndex};
use erek_analysis::dataflow::{StaticLexEnvIndex, const_string_sym};
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::function::Inst;
use erek_ir::id::{FuncId, InstId, Sym, ValueId};
use erek_ir::module::Module;
use erek_ir::op::{CallKind, Op};
use erek_model_ohos::{OhosPlatformModel, build_ohos_reactive_index_with_lex_env};
use erek_model_rn::{RnPlatformModel, build_rn_reactive_index_with_lex_env};
use erek_taint::gap::resolve_callback_funcs;
use erek_taint::platform::{ReactiveTaintBuildCtx, ReactiveTaintViewCtx, TaintPlatformModel};
use erek_taint::reactive::{DeclareWatchInfo, ReactiveTaintIndex, channel_sym_or_any};

use crate::bridge::{
    extract_arkts_bridge_surface, extract_rn_bridge_surface, extract_rn_function_emit_info,
};

/// Build a unified [`ReactiveModelIndex`] merging OpenHarmony (`ArkUI` / `AppStorage` /
/// `LocalStorage`) and React Native (`DeviceEventEmitter` / `MMKV`) models.
#[must_use]
pub fn build_rnoh_reactive_index(module: &Module, links: &ModuleLinkTable) -> ReactiveModelIndex {
    let lex_env = StaticLexEnvIndex::build(module, links);
    let mut out = build_ohos_reactive_index_with_lex_env(module, links, &lex_env);
    let rn = build_rn_reactive_index_with_lex_env(module, links, &lex_env);

    out.channel_handle_method_syms
        .extend(rn.channel_handle_method_syms);
    out.host_injected_inst_props
        .extend(rn.host_injected_inst_props);
    out.host_lifecycle_base_props
        .extend(rn.host_lifecycle_base_props);
    for prop_name in ["ctx", "uiAbilityContext", "abilityContext", "rnInstance"] {
        if let Some(sym) = module.sym.get(prop_name) {
            out.host_injected_inst_props.insert(sym);
            out.host_lifecycle_base_props.insert(sym);
        }
    }
    for (k, v) in rn.channel_api_calls {
        out.channel_api_calls.entry(k).or_insert(v);
    }
    for (k, v) in rn.cand_channel_handle_calls {
        out.cand_channel_handle_calls.entry(k).or_insert(v);
    }
    for (k, v) in rn.cand_channel_handle_loads {
        out.cand_channel_handle_loads.entry(k).or_insert(v);
    }
    for dom in ChannelDomain::ALL {
        let di = dom.idx();
        out.all_channel_writer_funcs[di] = merge_sorted_funcs(
            &out.all_channel_writer_funcs[di],
            &rn.all_channel_writer_funcs[di],
        );
        out.dyn_channel_writer_funcs[di] = merge_sorted_funcs(
            &out.dyn_channel_writer_funcs[di],
            &rn.dyn_channel_writer_funcs[di],
        );
        merge_key_writers(
            &mut out.channel_writer_funcs_by_key[di],
            &rn.channel_writer_funcs_by_key[di],
        );
        out.has_any_dyn_channel_read[di] |= rn.has_any_dyn_channel_read[di];
        out.channel_write_site_count[di] += rn.channel_write_site_count[di];
        out.dyn_channel_write_site_count[di] += rn.dyn_channel_write_site_count[di];
    }
    let mut seen_lifecycle: HashSet<FuncId> = out.lifecycle_entry_funcs.iter().copied().collect();
    for fid in rn.lifecycle_entry_funcs {
        if seen_lifecycle.insert(fid) {
            out.lifecycle_entry_funcs.push(fid);
        }
    }
    out
}

pub(super) fn build_rnoh_reactive_taint(ctx: &ReactiveTaintBuildCtx<'_>) -> ReactiveTaintIndex {
    let mut idx = OhosPlatformModel.build_reactive_taint(ctx);
    let rn = RnPlatformModel.build_reactive_taint(ctx);

    for (k, v) in rn.channel_read_calls {
        idx.channel_read_calls.entry(k).or_insert(v);
    }
    for (k, vs) in rn.channel_write_calls {
        let dst = idx.channel_write_calls.entry(k).or_default();
        let mut seen: HashSet<_> = dst.iter().copied().collect();
        for item in vs {
            if seen.insert(item) {
                dst.push(item);
            }
        }
    }
    for (k, v) in rn.confirmed_channel_writes {
        idx.confirmed_channel_writes.entry(k).or_insert(v);
    }
    for (k, v) in rn.confirmed_channel_reads {
        idx.confirmed_channel_reads.entry(k).or_insert(v);
    }
    idx.confirmed_channel_has_calls
        .extend(rn.confirmed_channel_has_calls);
    let mut seen_operands: HashSet<_> = idx.channel_value_operands.iter().copied().collect();
    for triple in rn.channel_value_operands {
        if seen_operands.insert(triple) {
            idx.channel_value_operands.push(triple);
        }
    }
    for (k, vs) in rn.channel_writes_by_sym {
        let dst = idx.channel_writes_by_sym.entry(k).or_default();
        let mut seen: HashSet<_> = dst.iter().copied().collect();
        for item in vs {
            if seen.insert(item) {
                dst.push(item);
            }
        }
    }
    idx.has_dynamic_domain_0_writer |= rn.has_dynamic_domain_0_writer;
    idx.has_dynamic_domain_1_writer |= rn.has_dynamic_domain_1_writer;
    idx.has_dynamic_domain_2_writer |= rn.has_dynamic_domain_2_writer;
    idx.has_dynamic_domain_3_writer |= rn.has_dynamic_domain_3_writer;
    merge_dedup_vec(
        &mut idx.dynamic_domain_0_reader_funcs,
        rn.dynamic_domain_0_reader_funcs,
    );
    merge_dedup_vec(
        &mut idx.dynamic_domain_1_reader_funcs,
        rn.dynamic_domain_1_reader_funcs,
    );
    merge_dedup_vec(
        &mut idx.dynamic_domain_2_reader_funcs,
        rn.dynamic_domain_2_reader_funcs,
    );
    merge_dedup_vec(
        &mut idx.dynamic_domain_3_reader_funcs,
        rn.dynamic_domain_3_reader_funcs,
    );
    merge_dedup_vec(&mut idx.channel_global_readers, rn.channel_global_readers);
    idx.domain_1_handle_new_calls
        .extend(rn.domain_1_handle_new_calls);
    idx.domain_3_handle_new_calls
        .extend(rn.domain_3_handle_new_calls);
    idx.scoped_handle_new_calls
        .extend(rn.scoped_handle_new_calls);
    idx.bookkeeping_noop_calls.extend(rn.bookkeeping_noop_calls);
    idx
}

pub(super) fn populate_rnoh_view_edges(
    ctx: &ReactiveTaintViewCtx<'_, '_>,
    index: &mut ReactiveTaintIndex,
    gap_edges: &mut BTreeMap<InstId, Vec<FuncId>>,
) {
    OhosPlatformModel.populate_reactive_view_edges(ctx, index, gap_edges);
    RnPlatformModel.populate_reactive_view_edges(ctx, index, gap_edges);
    wire_cross_bridge_event_edges(ctx, index, gap_edges);
}

fn wire_cross_bridge_event_edges(
    ctx: &ReactiveTaintViewCtx<'_, '_>,
    index: &mut ReactiveTaintIndex,
    gap_edges: &mut BTreeMap<InstId, Vec<FuncId>>,
) {
    let module = ctx.module();
    let arkts = extract_arkts_bridge_surface(module);
    if arkts.device_event_emits.is_empty() && arkts.rn_function_calls.is_empty() {
        return;
    }
    let rn = extract_rn_bridge_surface(module);
    if rn.event_listeners.is_empty() {
        return;
    }
    let oracle = ctx.oracle();

    let mut listeners: Vec<(Option<String>, Vec<FuncId>)> = Vec::new();
    for l in &rn.event_listeners {
        let cbs = resolve_callback_funcs(module, &oracle, l.callback, l.inst);
        if !cbs.is_empty() {
            listeners.push((l.event_name.clone(), cbs));
        }
    }
    if listeners.is_empty() {
        return;
    }

    for em in &arkts.device_event_emits {
        let key_sym = module.inst(em.inst).and_then(|inst| match &inst.op {
            Op::Call { args, .. } => args.first().and_then(|&kv| const_string_sym(module, kv)),
            _ => None,
        });
        record_cross_bridge_emit_edge(
            module,
            index,
            gap_edges,
            &listeners,
            em.inst,
            em.event_name.as_deref(),
            key_sym,
            em.payload,
        );
    }

    for rcall in &arkts.rn_function_calls {
        let Some(info) = extract_rn_function_emit_info(module, rcall) else {
            continue;
        };
        let Some(payload) = info
            .direct_payload
            .or_else(|| find_synthesized_idx1_load(module, rcall.block, rcall.inst, info.args_val))
        else {
            continue;
        };
        record_cross_bridge_emit_edge(
            module,
            index,
            gap_edges,
            &listeners,
            rcall.inst,
            info.event_name.as_deref(),
            info.event_sym,
            payload,
        );
    }

    index.channel_global_readers.sort_unstable();
    index.channel_global_readers.dedup();
}

#[allow(
    clippy::too_many_arguments,
    reason = "private cross-bridge emit helper forwarding borrowed accumulators and site operands"
)]
fn record_cross_bridge_emit_edge(
    module: &Module,
    index: &mut ReactiveTaintIndex,
    gap_edges: &mut BTreeMap<InstId, Vec<FuncId>>,
    listeners: &[(Option<String>, Vec<FuncId>)],
    emit_inst: InstId,
    emit_event_name: Option<&str>,
    key_sym: Option<Sym>,
    payload: ValueId,
) {
    let mut matched: BTreeSet<FuncId> = BTreeSet::new();
    for (listen_ev, cbs) in listeners {
        let is_match = match (emit_event_name, listen_ev.as_deref()) {
            (Some(a), Some(b)) => a == b,
            (None, _) | (_, None) => true,
        };
        if is_match {
            matched.extend(cbs.iter().copied());
        }
    }
    if matched.is_empty() {
        return;
    }
    let Some(Inst {
        op:
            Op::Call {
                callee,
                this,
                kind: CallKind::Direct | CallKind::Dynamic,
                ..
            },
        ..
    }) = module.inst(emit_inst)
    else {
        return;
    };
    let recv = this.unwrap_or(*callee);
    let csym = channel_sym_or_any(ChannelDomain::DOMAIN_2, key_sym);
    let watch_funcs: Vec<FuncId> = matched.into_iter().collect();
    for &cb_fid in &watch_funcs {
        index.channel_global_readers.push((csym, cb_fid));
    }
    let dst = gap_edges.entry(emit_inst).or_default();
    for &cb_fid in &watch_funcs {
        if !dst.contains(&cb_fid) {
            dst.push(cb_fid);
        }
    }
    index.declare_watch_calls.insert(
        emit_inst,
        DeclareWatchInfo {
            recv_this: recv,
            prop_arg: payload,
            watch_funcs,
        },
    );
}

fn find_synthesized_idx1_load(
    module: &Module,
    block: erek_ir::id::BlockId,
    anchor_inst: InstId,
    args_val: ValueId,
) -> Option<ValueId> {
    let bb = module.block(block)?;
    let arr_root = erek_analysis::dataflow::peel_movs(module, args_val);
    let mut after = false;
    for &iid in &bb.insts {
        if iid == anchor_inst {
            after = true;
            continue;
        }
        if !after {
            continue;
        }
        let Some(inst) = module.inst(iid) else {
            continue;
        };
        if let Op::LoadPropIdx { object, index } = &inst.op
            && erek_analysis::dataflow::peel_movs(module, *object) == arr_root
            && crate::bridge::const_u32_of(module, *index) == Some(1)
        {
            return inst.result;
        }
    }
    None
}

fn merge_dedup_vec<T: Ord>(dst: &mut Vec<T>, src: Vec<T>) {
    dst.extend(src);
    dst.sort_unstable();
    dst.dedup();
}

fn merge_sorted_funcs(a: &[FuncId], b: &[FuncId]) -> Box<[FuncId]> {
    let mut set: BTreeSet<FuncId> = a.iter().copied().collect();
    set.extend(b.iter().copied());
    set.into_iter().collect::<Vec<_>>().into_boxed_slice()
}

fn merge_key_writers(dst: &mut HashMap<Sym, Box<[FuncId]>>, src: &HashMap<Sym, Box<[FuncId]>>) {
    let mut ordered: BTreeMap<Sym, BTreeSet<FuncId>> = BTreeMap::new();
    for (&k, fs) in src {
        ordered.entry(k).or_default().extend(fs.iter().copied());
    }
    for (k, add_set) in ordered {
        let combined = match dst.get(&k) {
            Some(existing) => {
                let mut s: BTreeSet<FuncId> = existing.iter().copied().collect();
                s.extend(add_set);
                s.into_iter().collect::<Vec<_>>().into_boxed_slice()
            }
            None => add_set.into_iter().collect::<Vec<_>>().into_boxed_slice(),
        };
        dst.insert(k, combined);
    }
}
