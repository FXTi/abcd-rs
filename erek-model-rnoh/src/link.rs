//! Pure-IR cross-bridge RNOH linker (`link_rnoh_modules`, `ADR-26` §3, `#111`).
//!
//! Merges lifted `.abc` (ArkTS) and `.hbc` (React Native JS) [`erek_ir::Module`]s
//! into a single SSA-verified [`erek_ir::Module`], synthesizes
//! [`RNOH_BRIDGE_INIT_FUNC`] (`__rnoh_bridge_init__`) and per-method TurboModule
//! trampolines (`__rnoh_tramp_<Mod>_<method>`), rewrites matched JS
//! `TurboModuleRegistry` / `__turboModuleProxy` / `NativeModules` lookups
//! in-place, and wires cross-bridge `emitDeviceEvent` ↔ `addListener` callbacks.

use std::collections::{BTreeMap, BTreeSet};

use erek_analysis::module_link::merge_ir_modules_owned_with_policy;
use erek_ir::consts::Const;
use erek_ir::frame::FrameAbi;
use erek_ir::function::{Block, Edge, EdgeKind, FunctionData, Inst, Value, ValueDef};
use erek_ir::id::{BlockId, ClassId, ConstId, FuncId, InstId, Sym, ValueId};
use erek_ir::module::{ClassData, ClassRole, FuncRole, FunctionKind, Modifiers, Module};
use erek_ir::op::{CallKind, EnvBase, Op};
use erek_ir::ty::Ty;
use erek_model_ohos::OHOS_CONTEXT_GLOBAL;
use erek_model_rn::recover_metro_modules;
use erek_pkg::BytecodeKind;

use crate::bridge::{
    ArkTsBridgeSurface, RnBridgeSurface, RnTurboModuleSite, extract_arkts_bridge_surface_in_range,
    extract_rn_bridge_surface_in_range, extract_rn_function_emit_info,
};
use crate::taint::RNOH_SPECIFIER_POLICY;

/// Synthesized RNOH cross-bridge initializer function name.
pub const RNOH_BRIDGE_INIT_FUNC: &str = "__rnoh_bridge_init__";

/// Prefix for synthesized TurboModule singleton globals (`__rnoh_tm_inst_<Mod>`).
pub const RNOH_TM_GLOBAL_PREFIX: &str = "__rnoh_tm_inst_";

/// Prefix for synthesized cross-bridge event-listener callback globals (`__rnoh_evt_cb_<evt>`).
pub const RNOH_EVENT_CB_GLOBAL_PREFIX: &str = "__rnoh_evt_cb_";

const RNOH_BRIDGE_CLASS_NAME: &str = "__rnoh_bridge__";
const RNOH_TRAMP_COND_GLOBAL: &str = "__rnoh_tramp_cond__";

/// Summary telemetry produced by [`link_rnoh_modules`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RnohLinkReport {
    /// Number of input `.abc` modules linked.
    pub abc_module_count: usize,
    /// Number of input `.hbc` modules linked.
    pub hbc_module_count: usize,
    /// Sorted unique TurboModule bridge names discovered on the ArkTS `.abc` side.
    pub arkts_turbo_modules: Vec<String>,
    /// Sorted unique TurboModule bridge names actually wired between RN JS and ArkTS.
    pub linked_turbo_modules: Vec<String>,
    /// Count of RN JS `TurboModuleRegistry` / `__turboModuleProxy` / `NativeModules`
    /// instructions rewritten in-place to load synthesized TurboModule singletons.
    pub rewritten_turbo_module_sites: usize,
    /// Count of RN JS TurboModule / `NativeModules` lookup sites that remained
    /// unresolved (unknown module name or dynamic lookup argument).
    pub unresolved_turbo_module_sites: usize,
    /// Sorted unique event channel names actually wired across ArkTS
    /// (`emitDeviceEvent` / `callRNFunction`) or RN `emit` and RN `addListener`.
    pub linked_event_channels: Vec<String>,
    /// Count of event-bus listener/emit sites that remained unresolved (dynamic
    /// channel name or no matching counterpart across the bridge).
    pub unresolved_event_sites: usize,
    /// [`FuncId`] of the synthesized [`RNOH_BRIDGE_INIT_FUNC`], when emitted.
    pub synthesized_init_func: Option<FuncId>,
}

#[derive(Default)]
struct MergedTurboSpec {
    ctors: Vec<FuncId>,
    methods: BTreeMap<String, Vec<FuncId>>,
}

/// Link tagged `(entry_name, BytecodeKind, Module)` containers into one unified
/// RNOH [`Module`].
#[must_use]
pub fn link_rnoh_tagged_modules<I>(modules: I) -> (Module, RnohLinkReport)
where
    I: IntoIterator<Item = (String, BytecodeKind, Module)>,
{
    let mut abc_modules = Vec::new();
    let mut hbc_modules = Vec::new();
    for (name, kind, m) in modules {
        match kind {
            BytecodeKind::Abc => abc_modules.push((name, m)),
            BytecodeKind::Hbc | BytecodeKind::HbcDelta => hbc_modules.push((name, m)),
        }
    }
    link_rnoh_modules(abc_modules, hbc_modules)
}

/// Recover Metro CJS submodules on `.hbc` inputs, merge all `.abc` and `.hbc`
/// [`Module`]s under [`RNOH_SPECIFIER_POLICY`], and synthesize `verify_module`-clean
/// cross-bridge TurboModule & event-bus IR wiring.
#[must_use]
pub fn link_rnoh_modules(
    abc_modules: Vec<(String, Module)>,
    mut hbc_modules: Vec<(String, Module)>,
) -> (Module, RnohLinkReport) {
    let abc_module_count = abc_modules.len();
    let hbc_module_count = hbc_modules.len();

    for (_, hbc_mod) in &mut hbc_modules {
        let _ = recover_metro_modules(hbc_mod);
    }

    let abc_func_end: usize = abc_modules.iter().map(|(_, m)| m.functions.len()).sum();
    let total_inputs = abc_module_count + hbc_module_count;
    if total_inputs == 0 {
        return (Module::new(), RnohLinkReport::default());
    }

    let mut merged = merge_ir_modules_owned_with_policy(
        abc_modules.into_iter().chain(hbc_modules),
        RNOH_SPECIFIER_POLICY,
    );
    let total_funcs = merged.functions.len();

    let arkts_surface = extract_arkts_bridge_surface_in_range(&merged, 0..abc_func_end);
    let rn_surface = extract_rn_bridge_surface_in_range(&merged, abc_func_end..total_funcs);

    let report = wire_cross_bridge_ir(
        &mut merged,
        abc_module_count,
        hbc_module_count,
        &arkts_surface,
        &rn_surface,
    );
    (merged, report)
}

fn wire_cross_bridge_ir(
    m: &mut Module,
    abc_module_count: usize,
    hbc_module_count: usize,
    arkts: &ArkTsBridgeSurface,
    rn: &RnBridgeSurface,
) -> RnohLinkReport {
    let mut specs_by_name: BTreeMap<String, MergedTurboSpec> = BTreeMap::new();
    for tm in &arkts.turbo_modules {
        for reg_name in &tm.registered_names {
            let spec = specs_by_name.entry(reg_name.clone()).or_default();
            if let Some(ctor) = tm.ctor
                && !spec.ctors.contains(&ctor)
            {
                spec.ctors.push(ctor);
            }
            for (mname, fids) in &tm.methods {
                let dst = spec.methods.entry(mname.clone()).or_default();
                for &fid in fids {
                    if !dst.contains(&fid) {
                        dst.push(fid);
                    }
                }
            }
        }
    }

    let arkts_turbo_modules: Vec<String> = specs_by_name.keys().cloned().collect();

    if m.functions.is_empty() {
        return RnohLinkReport {
            abc_module_count,
            hbc_module_count,
            arkts_turbo_modules,
            linked_turbo_modules: Vec::new(),
            rewritten_turbo_module_sites: 0,
            unresolved_turbo_module_sites: 0,
            linked_event_channels: Vec::new(),
            unresolved_event_sites: 0,
            synthesized_init_func: None,
        };
    }

    // 1. Synthesize `__rnoh_bridge_init__` + per-method trampolines when ArkTS exposes TurboModules.
    let synthesized_init_func = if !specs_by_name.is_empty() {
        Some(synthesize_bridge_init_and_trampolines(m, &specs_by_name))
    } else {
        None
    };

    // 2. Rewrite matched RN JS TurboModule / NativeModules lookup sites in-place.
    let rn_sites: Vec<&RnTurboModuleSite> = rn
        .turbo_module_calls
        .iter()
        .chain(rn.native_module_loads.iter())
        .collect();
    let mut linked_tm_set: BTreeSet<String> = BTreeSet::new();
    let mut rewritten_turbo_module_sites = 0usize;
    let mut unresolved_turbo_module_sites = 0usize;
    let mut seen_tm_insts: BTreeSet<InstId> = BTreeSet::new();
    for site in &rn_sites {
        if !seen_tm_insts.insert(site.inst) {
            continue;
        }
        if !specs_by_name.contains_key(&site.module_name) {
            unresolved_turbo_module_sites += 1;
            continue;
        }
        let gsym = m
            .sym
            .intern(&format!("{RNOH_TM_GLOBAL_PREFIX}{}", site.module_name));
        if let Some(inst) = m.inst_mut(site.inst)
            && inst.result.is_some()
        {
            inst.op = Op::TryGetGlobal {
                name: gsym,
                default: None,
            };
            rewritten_turbo_module_sites += 1;
            linked_tm_set.insert(site.module_name.clone());
        } else {
            unresolved_turbo_module_sites += 1;
        }
    }
    for &dyn_iid in &rn.dynamic_turbo_module_calls {
        if seen_tm_insts.insert(dyn_iid) {
            unresolved_turbo_module_sites += 1;
        }
    }
    let linked_turbo_modules: Vec<String> = linked_tm_set.into_iter().collect();

    // 3. Wire cross-bridge event bus (`addListener` <-> `emitDeviceEvent` / `callRNFunction` / `emit`).
    let (linked_event_channels, unresolved_event_sites) = wire_event_bus_instructions(m, arkts, rn);

    RnohLinkReport {
        abc_module_count,
        hbc_module_count,
        arkts_turbo_modules,
        linked_turbo_modules,
        rewritten_turbo_module_sites,
        unresolved_turbo_module_sites,
        linked_event_channels,
        unresolved_event_sites,
        synthesized_init_func,
    }
}

fn synthesize_bridge_init_and_trampolines(
    m: &mut Module,
    specs_by_name: &BTreeMap<String, MergedTurboSpec>,
) -> FuncId {
    let bridge_cls_sym = m.sym.intern(RNOH_BRIDGE_CLASS_NAME);
    let host_cid = ClassId::new(m.classes.len() as u32);
    let mut bridge_cls = ClassData::new(bridge_cls_sym, bridge_cls_sym);
    bridge_cls.role = ClassRole::Global;
    m.classes.push(bridge_cls);

    let init_sym = m.sym.intern(RNOH_BRIDGE_INIT_FUNC);
    let init_fid = alloc_synth_func(
        m,
        host_cid,
        init_sym,
        FunctionKind::Function,
        FuncRole::SyntheticHarness,
        0,
    );
    let b_init = alloc_block(m, init_fid);

    let empty_shape: ConstId = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let ctx_global_sym = m.sym.intern(OHOS_CONTEXT_GLOBAL);
    let ui_ctx_sym = m.sym.intern("uiAbilityContext");
    let ab_ctx_sym = m.sym.intern("abilityContext");
    let rn_inst_sym = m.sym.intern("rnInstance");
    let ctx_prop_sym = m.sym.intern("ctx");
    let context_prop_sym = m.sym.intern("context");

    let ability_ctx = emit_val(
        m,
        b_init,
        Op::TryGetGlobal {
            name: ctx_global_sym,
            default: None,
        },
    );
    let rnoh_ctx = emit_val(m, b_init, Op::AllocObject { shape: empty_shape });
    emit_void(
        m,
        b_init,
        Op::StoreProp {
            object: rnoh_ctx,
            name: ui_ctx_sym,
            value: ability_ctx,
        },
    );
    emit_void(
        m,
        b_init,
        Op::StoreProp {
            object: rnoh_ctx,
            name: ab_ctx_sym,
            value: ability_ctx,
        },
    );
    let rn_inst = emit_val(m, b_init, Op::AllocObject { shape: empty_shape });
    emit_void(
        m,
        b_init,
        Op::StoreProp {
            object: rnoh_ctx,
            name: rn_inst_sym,
            value: rn_inst,
        },
    );

    for (mod_name, spec) in specs_by_name {
        let tm_inst = emit_val(m, b_init, Op::AllocObject { shape: empty_shape });
        emit_void(
            m,
            b_init,
            Op::StoreProp {
                object: tm_inst,
                name: ctx_prop_sym,
                value: rnoh_ctx,
            },
        );
        emit_void(
            m,
            b_init,
            Op::StoreProp {
                object: tm_inst,
                name: context_prop_sym,
                value: ability_ctx,
            },
        );

        for &ctor_fid in &spec.ctors {
            if is_invocable(m, ctor_fid) {
                let callee = const_method_val(m, ctor_fid);
                let _ = emit_val(
                    m,
                    b_init,
                    Op::Call {
                        callee,
                        this: Some(tm_inst),
                        args: vec![rnoh_ctx],
                        kind: CallKind::Direct,
                    },
                );
                emit_void(
                    m,
                    b_init,
                    Op::StoreProp {
                        object: tm_inst,
                        name: ctx_prop_sym,
                        value: rnoh_ctx,
                    },
                );
            }
        }

        let gsym = m.sym.intern(&format!("{RNOH_TM_GLOBAL_PREFIX}{mod_name}"));
        for (method_name, raw_fids) in &spec.methods {
            let targets: Vec<FuncId> = raw_fids
                .iter()
                .copied()
                .filter(|&f| is_invocable(m, f))
                .collect();
            if targets.is_empty() {
                continue;
            }
            let (tramp_fid, arity) =
                synthesize_trampoline_func(m, host_cid, mod_name, method_name, gsym, &targets);
            let df_val = emit_val(
                m,
                b_init,
                Op::DefineFunc {
                    body: tramp_fid,
                    env: EnvBase::Current,
                    captures: Vec::new(),
                    length: arity,
                },
            );
            let clos_val = emit_val(m, b_init, Op::AllocClosure { func: df_val });
            let msym = m.sym.intern(method_name);
            emit_void(
                m,
                b_init,
                Op::StoreProp {
                    object: tm_inst,
                    name: msym,
                    value: clos_val,
                },
            );
        }

        emit_void(
            m,
            b_init,
            Op::StoreGlobal {
                name: gsym,
                value: tm_inst,
            },
        );
    }

    emit_void(m, b_init, Op::Return { value: None });
    init_fid
}

fn synthesize_trampoline_func(
    m: &mut Module,
    host_cid: ClassId,
    mod_name: &str,
    method_name: &str,
    tm_global_sym: Sym,
    targets: &[FuncId],
) -> (FuncId, u16) {
    let arity = targets
        .iter()
        .map(|&fid| target_formal_arity(m, fid))
        .max()
        .unwrap_or(0)
        .min(16);
    let is_async = targets.iter().all(|&fid| is_promise_returning_func(m, fid));
    let kind = if is_async {
        FunctionKind::Async
    } else {
        FunctionKind::Function
    };
    let tramp_sym = m
        .sym
        .intern(&format!("__rnoh_tramp_{mod_name}_{method_name}"));
    let tramp_fid = alloc_synth_func(
        m,
        host_cid,
        tramp_sym,
        kind,
        FuncRole::SyntheticHarness,
        arity,
    );

    let forward_args: Vec<ValueId> = m
        .func(tramp_fid)
        .map(|fd| fd.params.iter().skip(1).copied().collect())
        .unwrap_or_default();

    let b_entry = alloc_block(m, tramp_fid);
    let recv = emit_val(
        m,
        b_entry,
        Op::TryGetGlobal {
            name: tm_global_sym,
            default: None,
        },
    );

    if targets.len() == 1 {
        let callee = const_method_val(m, targets[0]);
        let res = emit_val(
            m,
            b_entry,
            Op::Call {
                callee,
                this: Some(recv),
                args: forward_args,
                kind: CallKind::Direct,
            },
        );
        emit_void(m, b_entry, Op::Return { value: Some(res) });
    } else {
        let cond_sym = m.sym.intern(RNOH_TRAMP_COND_GLOBAL);
        let mut cur_b = b_entry;
        for (idx, &target_fid) in targets.iter().enumerate() {
            let is_last = idx + 1 == targets.len();
            if is_last {
                let callee = const_method_val(m, target_fid);
                let res = emit_val(
                    m,
                    cur_b,
                    Op::Call {
                        callee,
                        this: Some(recv),
                        args: forward_args.clone(),
                        kind: CallKind::Direct,
                    },
                );
                emit_void(m, cur_b, Op::Return { value: Some(res) });
            } else {
                let b_hit = alloc_block(m, tramp_fid);
                let b_next = alloc_block(m, tramp_fid);
                let cond = emit_val(
                    m,
                    cur_b,
                    Op::TryGetGlobal {
                        name: cond_sym,
                        default: None,
                    },
                );
                emit_void(
                    m,
                    cur_b,
                    Op::CondBranch {
                        cond,
                        true_dest: b_hit,
                        false_dest: b_next,
                    },
                );
                link_edge(m, cur_b, b_hit);
                link_edge(m, cur_b, b_next);

                let callee = const_method_val(m, target_fid);
                let res = emit_val(
                    m,
                    b_hit,
                    Op::Call {
                        callee,
                        this: Some(recv),
                        args: forward_args.clone(),
                        kind: CallKind::Direct,
                    },
                );
                emit_void(m, b_hit, Op::Return { value: Some(res) });
                cur_b = b_next;
            }
        }
    }

    (tramp_fid, arity)
}

fn block_has_inst(m: &Module, bid: BlockId, iid: InstId) -> bool {
    m.block(bid).is_some_and(|bb| bb.insts.contains(&iid))
}

fn wire_event_bus_instructions(
    m: &mut Module,
    arkts: &ArkTsBridgeSurface,
    rn: &RnBridgeSurface,
) -> (Vec<String>, usize) {
    let mut listener_events: BTreeSet<String> = BTreeSet::new();
    for l in &rn.event_listeners {
        if let Some(ev) = l.event_name.as_deref().filter(|s| !s.is_empty())
            && block_has_inst(m, l.block, l.inst)
        {
            listener_events.insert(ev.to_owned());
        }
    }

    let mut insertions: BTreeMap<BlockId, BTreeMap<InstId, Vec<InstId>>> = BTreeMap::new();
    let mut wired_events: BTreeSet<String> = BTreeSet::new();
    let mut unresolved_event_sites = 0usize;

    for em in &arkts.device_event_emits {
        if let Some(ev) = em.event_name.as_deref().filter(|s| !s.is_empty())
            && listener_events.contains(ev)
            && block_has_inst(m, em.block, em.inst)
        {
            emit_callback_invoke(m, &mut insertions, em.block, em.inst, ev, em.payload);
            wired_events.insert(ev.to_owned());
        } else {
            unresolved_event_sites += 1;
        }
    }

    for rcall in &arkts.rn_function_calls {
        let is_emitter_mod = matches!(
            rcall.rn_module.as_deref(),
            Some("RCTDeviceEventEmitter" | "DeviceEventEmitter")
        ) && rcall.rn_func.as_deref() == Some("emit");
        if is_emitter_mod {
            if let Some(info) = extract_rn_function_emit_info(m, rcall)
                && let Some(ev) = info.event_name.as_deref().filter(|s| !s.is_empty())
                && listener_events.contains(ev)
                && block_has_inst(m, rcall.block, rcall.inst)
            {
                let idx1_cid = m.consts.push(Const::Int32(1));
                let (idx1_iid, idx1_val) =
                    push_detached_val(m, rcall.block, Op::LoadConst(idx1_cid));
                let (payload_iid, payload_val) = push_detached_val(
                    m,
                    rcall.block,
                    Op::LoadPropIdx {
                        object: info.args_val,
                        index: idx1_val,
                    },
                );
                let slot = insertions
                    .entry(rcall.block)
                    .or_default()
                    .entry(rcall.inst)
                    .or_default();
                slot.push(idx1_iid);
                slot.push(payload_iid);
                emit_callback_invoke(m, &mut insertions, rcall.block, rcall.inst, ev, payload_val);
                wired_events.insert(ev.to_owned());
            } else {
                unresolved_event_sites += 1;
            }
        } else if rcall.rn_module.is_none() || rcall.rn_func.is_none() {
            unresolved_event_sites += 1;
        }
    }

    for em in &rn.event_emits {
        if let Some(ev) = em.event_name.as_deref().filter(|s| !s.is_empty())
            && listener_events.contains(ev)
            && block_has_inst(m, em.block, em.inst)
        {
            emit_callback_invoke(m, &mut insertions, em.block, em.inst, ev, em.payload);
            wired_events.insert(ev.to_owned());
        } else {
            unresolved_event_sites += 1;
        }
    }

    for l in &rn.event_listeners {
        if let Some(ev) = l.event_name.as_deref().filter(|s| !s.is_empty())
            && wired_events.contains(ev)
            && block_has_inst(m, l.block, l.inst)
        {
            let gsym = m.sym.intern(&format!("{RNOH_EVENT_CB_GLOBAL_PREFIX}{ev}"));
            let store_iid = push_detached_void(
                m,
                l.block,
                Op::StoreGlobal {
                    name: gsym,
                    value: l.callback,
                },
            );
            insertions
                .entry(l.block)
                .or_default()
                .entry(l.inst)
                .or_default()
                .push(store_iid);
        } else {
            unresolved_event_sites += 1;
        }
    }

    for (bid, after_map) in insertions {
        if let Some(bb) = m.block_mut(bid) {
            let old = std::mem::take(&mut bb.insts);
            let mut rebuilt = Vec::with_capacity(old.len() + after_map.len() * 2);
            for iid in old {
                rebuilt.push(iid);
                if let Some(extra) = after_map.get(&iid) {
                    rebuilt.extend_from_slice(extra);
                }
            }
            bb.insts = rebuilt;
        }
    }

    (wired_events.into_iter().collect(), unresolved_event_sites)
}

fn target_formal_arity(m: &Module, fid: FuncId) -> u16 {
    let Some(fd) = m.func(fid) else { return 0 };
    let implicit = fd.frame_abi.slots.formal_offset();
    let declared = fd.params.len().saturating_sub(implicit) as u16;
    let uses_rest = fd.blocks.iter().any(|&b| {
        m.block(b).is_some_and(|bb| {
            bb.insts.iter().any(|&iid| {
                matches!(
                    m.inst(iid).map(|i| &i.op),
                    Some(Op::GetUnmappedArgs | Op::CopyRestArgs { .. })
                )
            })
        })
    });
    if uses_rest { declared.max(4) } else { declared }
}

fn is_promise_returning_func(m: &Module, fid: FuncId) -> bool {
    let Some(fd) = m.func(fid) else {
        return false;
    };
    if matches!(fd.kind, FunctionKind::Async | FunctionKind::AsyncArrow) {
        return true;
    }
    for &b in &fd.blocks {
        let Some(bb) = m.block(b) else { continue };
        for &iid in &bb.insts {
            if matches!(
                m.inst(iid).map(|i| &i.op),
                Some(Op::AsyncFunctionEnter | Op::AsyncResolve { .. })
            ) {
                return true;
            }
        }
    }
    false
}

fn emit_callback_invoke(
    m: &mut Module,
    insertions: &mut BTreeMap<BlockId, BTreeMap<InstId, Vec<InstId>>>,
    block: BlockId,
    anchor_inst: InstId,
    ev: &str,
    payload: ValueId,
) {
    let gsym = m.sym.intern(&format!("{RNOH_EVENT_CB_GLOBAL_PREFIX}{ev}"));
    let (cb_iid, cb_val) = push_detached_val(
        m,
        block,
        Op::TryGetGlobal {
            name: gsym,
            default: None,
        },
    );
    let (call_iid, _) = push_detached_val(
        m,
        block,
        Op::Call {
            callee: cb_val,
            this: None,
            args: vec![payload],
            kind: CallKind::Dynamic,
        },
    );
    let slot = insertions
        .entry(block)
        .or_default()
        .entry(anchor_inst)
        .or_default();
    slot.push(cb_iid);
    slot.push(call_iid);
}

fn is_invocable(m: &Module, fid: FuncId) -> bool {
    m.func(fid)
        .is_some_and(|fd| !fd.is_external && !fd.blocks.is_empty())
}

fn alloc_synth_func(
    m: &mut Module,
    host_cid: ClassId,
    name: Sym,
    kind: FunctionKind,
    role: FuncRole,
    formal_arity: u16,
) -> FuncId {
    let fid = FuncId::new(m.functions.len() as u32);
    let mut fd = FunctionData::new(host_cid, name, kind);
    fd.frame_abi = FrameAbi::HERMES_DEFAULT;
    fd.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
    fd.role = role;
    let total_params = 1u16.saturating_add(formal_arity);
    for idx in 0..total_params {
        let vid = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::Param(idx),
            ty: Ty::Any,
        });
        fd.params.push(vid);
    }
    m.functions.push(fd);
    if let Some(cls) = m.classes.get_mut(host_cid.index()) {
        cls.methods.push(fid);
    }
    fid
}

fn alloc_block(m: &mut Module, fid: FuncId) -> BlockId {
    let bid = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    if let Some(fd) = m.func_mut(fid) {
        fd.blocks.push(bid);
    }
    bid
}

fn link_edge(m: &mut Module, from: BlockId, to: BlockId) {
    if let Some(bb) = m.block_mut(to) {
        bb.preds.push(Edge {
            from,
            kind: EdgeKind::Normal,
        });
    }
}

fn const_method_val(m: &mut Module, target: FuncId) -> ValueId {
    let mref = m.consts.push(Const::method_ref(target));
    let vid = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::Const(mref),
        ty: Ty::Any,
    });
    vid
}

fn emit_val(m: &mut Module, b: BlockId, op: Op) -> ValueId {
    let (iid, vid) = push_detached_val(m, b, op);
    if let Some(bb) = m.block_mut(b) {
        bb.insts.push(iid);
    }
    vid
}

fn emit_void(m: &mut Module, b: BlockId, op: Op) {
    let iid = push_detached_void(m, b, op);
    if let Some(bb) = m.block_mut(b) {
        bb.insts.push(iid);
    }
}

fn push_detached_val(m: &mut Module, b: BlockId, op: Op) -> (InstId, ValueId) {
    let iid = InstId::new(m.insts.len() as u32);
    let vid = ValueId::new(m.values.len() as u32);
    m.insts.push(Inst {
        op,
        result: Some(vid),
        block: b,
        loc: None,
    });
    m.values.push(Value {
        def: ValueDef::Inst(iid),
        ty: Ty::Any,
    });
    (iid, vid)
}

fn push_detached_void(m: &mut Module, b: BlockId, op: Op) -> InstId {
    let iid = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op,
        result: None,
        block: b,
        loc: None,
    });
    iid
}
