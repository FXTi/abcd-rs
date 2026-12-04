//! React Native `.hbc` JS side RNOH bridge surface extraction
//! (`TurboModuleRegistry`, `__turboModuleProxy`, `NativeModules`, and
//! `DeviceEventEmitter` / `NativeEventEmitter`).

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use erek_analysis::dataflow::{StaticLexEnvIndex, peel_movs};
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::function::{Inst, ValueDef};
use erek_ir::id::{FuncId, ValueId};
use erek_ir::module::Module;
use erek_ir::op::{CallKind, LexEnvKind, Op};
use erek_model_rn::RnNameRules;
use erek_taint::names::{ClassPropStores, callee_name_candidates_indexed_with_rules};

use super::{
    RnBridgeSurface, RnEventEmitSite, RnEventListenerSite, RnTurboModuleSite, clamped_func_range,
    const_string_of, peel_closure_func, sym_str,
};
use crate::taint::RNOH_SPECIFIER_POLICY;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum RnCarrierTag {
    ReactNativePkg,
    TurboModuleRegistry,
    NativeModules,
    DeviceEventEmitter,
    NativeEventEmitter,
}

static RN_RULES_STATIC: RnNameRules = RnNameRules;

/// Extract the React Native JS RNOH bridge surface across all functions in `module`.
#[must_use]
pub fn extract_rn_bridge_surface(module: &Module) -> RnBridgeSurface {
    extract_rn_bridge_surface_in_range(module, 0..module.functions.len())
}

/// Extract the React Native JS RNOH bridge surface restricted to `func_range`.
#[must_use]
pub fn extract_rn_bridge_surface_in_range(
    module: &Module,
    func_range: Range<usize>,
) -> RnBridgeSurface {
    let range = clamped_func_range(module, func_range);
    let links = ModuleLinkTable::build_with_policy(module, None, RNOH_SPECIFIER_POLICY);
    let prop_stores = ClassPropStores::build(module);
    let lex_env = StaticLexEnvIndex::build(module, &links);

    let val_tags = propagate_rn_carriers(module, &links, &prop_stores, &lex_env, range.clone());

    let mut turbo_module_calls = Vec::new();
    let mut native_module_loads = Vec::new();
    let mut dynamic_turbo_module_calls = Vec::new();
    let mut event_listeners = Vec::new();
    let mut event_emits = Vec::new();

    for fi in range {
        let fid = FuncId::new(fi as u32);
        let Some(fd) = module.func(fid) else { continue };
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::LoadProp { object, name } if inst.result.is_some() => {
                        let prop = sym_str(module, *name);
                        if is_valid_native_module_prop(prop)
                            && is_native_modules_object(
                                module,
                                &links,
                                &prop_stores,
                                fid,
                                *object,
                                &val_tags,
                            )
                        {
                            native_module_loads.push(RnTurboModuleSite {
                                func: fid,
                                block: b,
                                inst: iid,
                                module_name: prop.to_owned(),
                            });
                        }
                    }
                    Op::LoadPropDyn { object, key } if inst.result.is_some() => {
                        if is_native_modules_object(
                            module,
                            &links,
                            &prop_stores,
                            fid,
                            *object,
                            &val_tags,
                        ) {
                            if let Some(prop) = const_string_of(module, *key)
                                && is_valid_native_module_prop(&prop)
                            {
                                native_module_loads.push(RnTurboModuleSite {
                                    func: fid,
                                    block: b,
                                    inst: iid,
                                    module_name: prop,
                                });
                            } else {
                                dynamic_turbo_module_calls.push(iid);
                            }
                        }
                    }
                    Op::LoadPropIdx { object, .. } if inst.result.is_some() => {
                        if is_native_modules_object(
                            module,
                            &links,
                            &prop_stores,
                            fid,
                            *object,
                            &val_tags,
                        ) {
                            dynamic_turbo_module_calls.push(iid);
                        }
                    }
                    Op::Call {
                        callee,
                        args,
                        kind: CallKind::Direct | CallKind::Dynamic,
                        ..
                    } => {
                        let cands = callee_name_candidates_indexed_with_rules(
                            module,
                            &links,
                            Some(&prop_stores),
                            Some(&RN_RULES_STATIC),
                            fid,
                            *callee,
                        );
                        if is_turbo_lookup_call(module, *callee, &cands, &val_tags) {
                            if inst.result.is_some() {
                                if let Some(&arg0) = args.first()
                                    && let Some(mod_name) = const_string_of(module, arg0)
                                    && !mod_name.is_empty()
                                {
                                    turbo_module_calls.push(RnTurboModuleSite {
                                        func: fid,
                                        block: b,
                                        inst: iid,
                                        module_name: mod_name,
                                    });
                                } else {
                                    dynamic_turbo_module_calls.push(iid);
                                }
                            }
                        } else if let Some(is_device_emitter) =
                            classify_event_listener_call(module, *callee, &cands, &val_tags)
                        {
                            if let (Some(&ev_v), Some(&cb_v)) = (args.first(), args.get(1)) {
                                event_listeners.push(RnEventListenerSite {
                                    func: fid,
                                    block: b,
                                    inst: iid,
                                    event_name: const_string_of(module, ev_v),
                                    callback: cb_v,
                                    is_device_emitter,
                                });
                            }
                        } else if is_event_emit_call(module, *callee, &cands, &val_tags)
                            && let (Some(&ev_v), Some(&payload)) = (args.first(), args.get(1))
                        {
                            event_emits.push(RnEventEmitSite {
                                func: fid,
                                block: b,
                                inst: iid,
                                event_name: const_string_of(module, ev_v),
                                payload,
                            });
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    RnBridgeSurface {
        turbo_module_calls,
        native_module_loads,
        dynamic_turbo_module_calls,
        event_listeners,
        event_emits,
    }
}

fn propagate_rn_carriers(
    module: &Module,
    links: &ModuleLinkTable,
    prop_stores: &ClassPropStores,
    lex_env: &StaticLexEnvIndex,
    range: Range<usize>,
) -> BTreeMap<ValueId, BTreeSet<RnCarrierTag>> {
    let mut val_tags: BTreeMap<ValueId, BTreeSet<RnCarrierTag>> = BTreeMap::new();
    let mut lex_tags: BTreeMap<(u32, u16), BTreeSet<RnCarrierTag>> = BTreeMap::new();

    for fi in range.clone() {
        let fid = FuncId::new(fi as u32);
        let Some(fd) = module.func(fid) else { continue };
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(Inst {
                    op,
                    result: Some(res),
                    ..
                }) = module.inst(iid)
                else {
                    continue;
                };
                match op {
                    Op::TryGetGlobal { name, .. } => {
                        if let Some(tag) = tag_for_ident(sym_str(module, *name)) {
                            val_tags.entry(*res).or_default().insert(tag);
                        }
                    }
                    Op::RequireModule { .. }
                    | Op::LoadModuleVar { .. }
                    | Op::GetModuleNamespace { .. }
                    | Op::Call {
                        kind: CallKind::Direct | CallKind::Dynamic,
                        ..
                    } => {
                        let cands = callee_name_candidates_indexed_with_rules(
                            module,
                            links,
                            Some(prop_stores),
                            Some(&RN_RULES_STATIC),
                            fid,
                            *res,
                        );
                        for c in cands {
                            if let Some(tag) = tag_for_ident(&c) {
                                val_tags.entry(*res).or_default().insert(tag);
                            }
                        }
                    }
                    Op::Call {
                        callee,
                        kind: CallKind::New | CallKind::NewSpread,
                        ..
                    } => {
                        let cands = callee_name_candidates_indexed_with_rules(
                            module,
                            links,
                            Some(prop_stores),
                            Some(&RN_RULES_STATIC),
                            fid,
                            *callee,
                        );
                        if cands.iter().any(|c| {
                            c == "NativeEventEmitter" || c.ends_with(".NativeEventEmitter")
                        }) {
                            val_tags
                                .entry(*res)
                                .or_default()
                                .insert(RnCarrierTag::NativeEventEmitter);
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    let max_passes = range.len().saturating_mul(4).saturating_add(8).min(64);
    for _pass in 0..max_passes {
        let mut changed = false;
        for fi in range.clone() {
            let fid = FuncId::new(fi as u32);
            let Some(fd) = module.func(fid) else {
                continue;
            };
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::Mov { src } => {
                            if let (Some(res), Some(ts)) = (inst.result, val_tags.get(src).cloned())
                            {
                                changed |= insert_all(val_tags.entry(res).or_default(), &ts);
                            }
                        }
                        Op::LoadProp { object, name } => {
                            if let Some(res) = inst.result {
                                let prop = sym_str(module, *name);
                                let obj_root = peel_movs(module, *object);
                                if prop == "default" {
                                    if val_tags
                                        .get(&obj_root)
                                        .is_some_and(|s| s.contains(&RnCarrierTag::ReactNativePkg))
                                    {
                                        changed |= val_tags
                                            .entry(res)
                                            .or_default()
                                            .insert(RnCarrierTag::ReactNativePkg);
                                    }
                                } else if let Some(tag) = tag_for_rn_prop(prop) {
                                    let is_rn_or_global = is_global_like_obj(module, obj_root)
                                        || val_tags.get(&obj_root).is_some_and(|s| {
                                            s.contains(&RnCarrierTag::ReactNativePkg)
                                        });
                                    if is_rn_or_global {
                                        changed |= val_tags.entry(res).or_default().insert(tag);
                                    }
                                }
                            }
                        }
                        Op::Call {
                            callee,
                            args,
                            kind: CallKind::Direct | CallKind::Dynamic,
                            ..
                        } if args.len() == 1 => {
                            if let Some(res) = inst.result
                                && is_interop_wrapper_call(module, links, prop_stores, fid, *callee)
                            {
                                let arg0 = args[0];
                                let arg0_root = peel_movs(module, arg0);
                                if let Some(ts) = val_tags
                                    .get(&arg0)
                                    .or_else(|| val_tags.get(&arg0_root))
                                    .cloned()
                                {
                                    changed |= insert_all(val_tags.entry(res).or_default(), &ts);
                                }
                            }
                        }
                        Op::PutLexVar {
                            slot, value, kind, ..
                        } if *kind != LexEnvKind::Patch => {
                            let pv = peel_movs(module, *value);
                            if let Some(ts) =
                                val_tags.get(value).or_else(|| val_tags.get(&pv)).cloned()
                            {
                                for &eid in lex_env.env_ids_at(iid) {
                                    changed |=
                                        insert_all(lex_tags.entry((eid, *slot)).or_default(), &ts);
                                }
                            }
                        }
                        Op::GetLexVar { slot, kind, .. } if *kind != LexEnvKind::Patch => {
                            if let Some(res) = inst.result {
                                for &eid in lex_env.env_ids_at(iid) {
                                    if let Some(ts) = lex_tags.get(&(eid, *slot)).cloned() {
                                        changed |=
                                            insert_all(val_tags.entry(res).or_default(), &ts);
                                    }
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
    val_tags
}

fn is_native_modules_object(
    module: &Module,
    links: &ModuleLinkTable,
    prop_stores: &ClassPropStores,
    caller: FuncId,
    object: ValueId,
    val_tags: &BTreeMap<ValueId, BTreeSet<RnCarrierTag>>,
) -> bool {
    let root = peel_movs(module, object);
    if val_tags
        .get(&root)
        .is_some_and(|s| s.contains(&RnCarrierTag::NativeModules))
    {
        return true;
    }
    let cands = callee_name_candidates_indexed_with_rules(
        module,
        links,
        Some(prop_stores),
        Some(&RN_RULES_STATIC),
        caller,
        root,
    );
    cands.iter().any(|c| {
        matches!(
            c.as_str(),
            "NativeModules"
                | "react-native.NativeModules"
                | "global.NativeModules"
                | "globalThis.NativeModules"
        ) || c.ends_with(".NativeModules")
    })
}

fn is_interop_wrapper_name(name: &str) -> bool {
    matches!(
        name,
        "_interopRequireDefault" | "_interopRequireWildcard" | "importDefault" | "importAll"
    ) || name.ends_with("._interopRequireDefault")
        || name.ends_with("._interopRequireWildcard")
        || name.ends_with(".importDefault")
        || name.ends_with(".importAll")
}

fn is_interop_wrapper_call(
    module: &Module,
    links: &ModuleLinkTable,
    prop_stores: &ClassPropStores,
    caller: FuncId,
    callee: ValueId,
) -> bool {
    if let Some(target_fid) = peel_closure_func(module, callee)
        && let Some(fd) = module.func(target_fid)
        && is_interop_wrapper_name(sym_str(module, fd.name))
    {
        return true;
    }
    let root = peel_movs(module, callee);
    if let Some(ValueDef::Inst(iid)) = module.value(root).map(|v| v.def)
        && let Some(Op::LoadProp { name, .. } | Op::TryGetGlobal { name, .. }) =
            module.inst(iid).map(|i| &i.op)
        && is_interop_wrapper_name(sym_str(module, *name))
    {
        return true;
    }
    callee_name_candidates_indexed_with_rules(
        module,
        links,
        Some(prop_stores),
        Some(&RN_RULES_STATIC),
        caller,
        callee,
    )
    .iter()
    .any(|c| is_interop_wrapper_name(c))
}

fn is_turbo_lookup_call(
    module: &Module,
    callee: ValueId,
    cands: &[String],
    val_tags: &BTreeMap<ValueId, BTreeSet<RnCarrierTag>>,
) -> bool {
    if cands.iter().any(|c| {
        matches!(
            c.as_str(),
            "__turboModuleProxy"
                | "TurboModuleRegistry.get"
                | "TurboModuleRegistry.getEnforcing"
                | "react-native.TurboModuleRegistry.get"
                | "react-native.TurboModuleRegistry.getEnforcing"
        ) || c.ends_with(".TurboModuleRegistry.get")
            || c.ends_with(".TurboModuleRegistry.getEnforcing")
    }) {
        return true;
    }
    let root = peel_movs(module, callee);
    let Some(ValueDef::Inst(iid)) = module.value(root).map(|v| v.def) else {
        return false;
    };
    let Some(Op::LoadProp { object, name }) = module.inst(iid).map(|i| &i.op) else {
        return false;
    };
    if !matches!(sym_str(module, *name), "get" | "getEnforcing") {
        return false;
    }
    let obj_root = peel_movs(module, *object);
    if val_tags
        .get(&obj_root)
        .is_some_and(|s| s.contains(&RnCarrierTag::TurboModuleRegistry))
    {
        return true;
    }
    matches!(
        module
            .value(obj_root)
            .and_then(|v| match v.def {
                ValueDef::Inst(li) => module.inst(li).map(|i| &i.op),
                _ => None,
            }),
        Some(Op::LoadProp { name: oname, .. } | Op::TryGetGlobal { name: oname, .. })
            if sym_str(module, *oname) == "TurboModuleRegistry"
    )
}

fn classify_event_listener_call(
    module: &Module,
    callee: ValueId,
    cands: &[String],
    val_tags: &BTreeMap<ValueId, BTreeSet<RnCarrierTag>>,
) -> Option<bool> {
    if cands.iter().any(|c| {
        matches!(
            c.as_str(),
            "DeviceEventEmitter.addListener"
                | "RCTDeviceEventEmitter.addListener"
                | "react-native.DeviceEventEmitter.addListener"
                | "react-native.RCTDeviceEventEmitter.addListener"
        ) || c.ends_with(".DeviceEventEmitter.addListener")
            || c.ends_with(".RCTDeviceEventEmitter.addListener")
    }) {
        return Some(true);
    }
    if cands.iter().any(|c| {
        c == "NativeEventEmitter.addListener" || c.ends_with(".NativeEventEmitter.addListener")
    }) {
        return Some(false);
    }
    let root = peel_movs(module, callee);
    let Some(ValueDef::Inst(iid)) = module.value(root).map(|v| v.def) else {
        return None;
    };
    let Some(Op::LoadProp { object, name }) = module.inst(iid).map(|i| &i.op) else {
        return None;
    };
    if sym_str(module, *name) != "addListener" {
        return None;
    }
    let obj_root = peel_movs(module, *object);
    let tags = val_tags.get(&obj_root)?;
    if tags.contains(&RnCarrierTag::DeviceEventEmitter) {
        Some(true)
    } else if tags.contains(&RnCarrierTag::NativeEventEmitter) {
        Some(false)
    } else {
        None
    }
}

fn is_event_emit_call(
    module: &Module,
    callee: ValueId,
    cands: &[String],
    val_tags: &BTreeMap<ValueId, BTreeSet<RnCarrierTag>>,
) -> bool {
    if cands.iter().any(|c| {
        matches!(
            c.as_str(),
            "DeviceEventEmitter.emit"
                | "RCTDeviceEventEmitter.emit"
                | "react-native.DeviceEventEmitter.emit"
                | "react-native.RCTDeviceEventEmitter.emit"
        ) || c.ends_with(".DeviceEventEmitter.emit")
            || c.ends_with(".RCTDeviceEventEmitter.emit")
    }) {
        return true;
    }
    let root = peel_movs(module, callee);
    let Some(ValueDef::Inst(iid)) = module.value(root).map(|v| v.def) else {
        return false;
    };
    let Some(Op::LoadProp { object, name }) = module.inst(iid).map(|i| &i.op) else {
        return false;
    };
    if sym_str(module, *name) != "emit" {
        return false;
    }
    let obj_root = peel_movs(module, *object);
    val_tags
        .get(&obj_root)
        .is_some_and(|s| s.contains(&RnCarrierTag::DeviceEventEmitter))
}

fn tag_for_ident(name: &str) -> Option<RnCarrierTag> {
    match name {
        "react-native" | "ReactNative" => Some(RnCarrierTag::ReactNativePkg),
        "TurboModuleRegistry" => Some(RnCarrierTag::TurboModuleRegistry),
        "NativeModules" => Some(RnCarrierTag::NativeModules),
        "DeviceEventEmitter" | "RCTDeviceEventEmitter" => Some(RnCarrierTag::DeviceEventEmitter),
        "NativeEventEmitter" => Some(RnCarrierTag::NativeEventEmitter),
        _ => None,
    }
}

fn tag_for_rn_prop(prop: &str) -> Option<RnCarrierTag> {
    match prop {
        "TurboModuleRegistry" => Some(RnCarrierTag::TurboModuleRegistry),
        "NativeModules" => Some(RnCarrierTag::NativeModules),
        "DeviceEventEmitter" | "RCTDeviceEventEmitter" => Some(RnCarrierTag::DeviceEventEmitter),
        _ => None,
    }
}

fn is_global_like_obj(module: &Module, obj_root: ValueId) -> bool {
    let Some(ValueDef::Inst(iid)) = module.value(obj_root).map(|v| v.def) else {
        return false;
    };
    match module.inst(iid).map(|i| &i.op) {
        Some(Op::LoadGlobalObject) => true,
        Some(Op::TryGetGlobal { name, .. }) => {
            matches!(sym_str(module, *name), "global" | "globalThis" | "window")
        }
        _ => false,
    }
}

fn is_valid_native_module_prop(prop: &str) -> bool {
    !prop.is_empty()
        && !matches!(
            prop,
            "default" | "__esModule" | "prototype" | "constructor" | "toString" | "valueOf"
        )
}

fn insert_all(dst: &mut BTreeSet<RnCarrierTag>, src: &BTreeSet<RnCarrierTag>) -> bool {
    let before = dst.len();
    dst.extend(src.iter().copied());
    dst.len() != before
}
