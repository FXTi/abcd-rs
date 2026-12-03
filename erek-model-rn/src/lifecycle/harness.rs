//! Steady-state `while (*)` React Native lifecycle [`EntryPlan`] planning and
//! harness synthesis (`ADR-26` §3, `#110`).

use std::collections::BTreeSet;

use erek_analysis::lifecycle::{
    ContextPropSpec, EntryPlan, LifecycleArgSpec, LifecycleComponentSpec, LifecycleHarness,
    LifecycleHarnessConfig, LifecycleHookCall,
};
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::function::Inst;
use erek_ir::id::FuncId;
use erek_ir::module::{FuncRole, Module, ModuleRecordKind};
use erek_ir::op::Op;

use super::{
    RN_BRIDGE_PAYLOAD_GLOBAL, RN_COND_GLOBAL, RN_DEEP_LINK_GLOBAL, RN_HARNESS_FUNC,
    RN_INITIAL_PROPS_GLOBAL, RnEntryKind, discover_rn_entries, module_has_device_emitter_emit,
};

const REACT_CLASS_CREATE: &[&str] = &[
    "componentWillMount",
    "UNSAFE_componentWillMount",
    "componentDidMount",
];

const REACT_CLASS_STEADY: &[(&str, bool)] = &[
    ("render", false),
    ("shouldComponentUpdate", true),
    ("componentWillUpdate", true),
    ("UNSAFE_componentWillUpdate", true),
    ("componentDidUpdate", true),
];

const REACT_CLASS_TEARDOWN: &[&str] = &["componentWillUnmount"];

/// Plan React Native application, bridge, event-listener, WebView, and navigation
/// lifecycle execution over `module` and `links` without cloning `module`.
#[must_use]
pub fn plan_rn_entry_model(
    module: &Module,
    links: &ModuleLinkTable,
    manifest_json: Option<&str>,
) -> EntryPlan {
    let init_funcs = compute_rn_init_funcs(module, links);
    let discovered = discover_rn_entries(module, links, manifest_json);
    let has_js_device_emit = module_has_device_emitter_emit(module, links);

    let mut components = Vec::with_capacity(discovered.len());
    for entry in discovered {
        match entry.kind {
            RnEntryKind::AppComponent { is_class: true }
            | RnEntryKind::NavigationScreen { is_class: true } => {
                let prop_global = match entry.kind {
                    RnEntryKind::NavigationScreen { .. } => RN_DEEP_LINK_GLOBAL,
                    _ => RN_INITIAL_PROPS_GLOBAL,
                };
                let mut creation_calls = Vec::new();
                if let Some(prov_fid) = entry.provider_func
                    && prov_fid != entry.primary_func
                {
                    creation_calls.push(LifecycleHookCall {
                        func: prov_fid,
                        args: Vec::new(),
                    });
                }
                for &mname in REACT_CLASS_CREATE {
                    if let Some(fids) = entry.methods.get(mname) {
                        for &mfid in fids {
                            creation_calls.push(LifecycleHookCall {
                                func: mfid,
                                args: Vec::new(),
                            });
                        }
                    }
                }

                let mut steady_calls = Vec::new();
                for &(mname, takes_props) in REACT_CLASS_STEADY {
                    if let Some(fids) = entry.methods.get(mname) {
                        let args = if takes_props {
                            vec![LifecycleArgSpec::GlobalLoad(prop_global)]
                        } else {
                            Vec::new()
                        };
                        for &mfid in fids {
                            steady_calls.push(LifecycleHookCall {
                                func: mfid,
                                args: args.clone(),
                            });
                        }
                    }
                }

                let mut teardown_calls = Vec::new();
                for &mname in REACT_CLASS_TEARDOWN {
                    if let Some(fids) = entry.methods.get(mname) {
                        for &mfid in fids {
                            teardown_calls.push(LifecycleHookCall {
                                func: mfid,
                                args: Vec::new(),
                            });
                        }
                    }
                }

                components.push(LifecycleComponentSpec {
                    class_id: entry.class_id,
                    ctor: entry.primary_func,
                    ctor_args: vec![LifecycleArgSpec::GlobalLoad(prop_global)],
                    context_prop: Some(ContextPropSpec {
                        prop_name: "props",
                        global_marker: prop_global,
                    }),
                    creation_calls,
                    steady_calls,
                    teardown_calls,
                });
            }
            RnEntryKind::AppComponent { is_class: false }
            | RnEntryKind::NavigationScreen { is_class: false } => {
                let prop_global = match entry.kind {
                    RnEntryKind::NavigationScreen { .. } => RN_DEEP_LINK_GLOBAL,
                    _ => RN_INITIAL_PROPS_GLOBAL,
                };
                let mut creation_calls = Vec::new();
                if let Some(prov_fid) = entry.provider_func
                    && prov_fid != entry.primary_func
                {
                    creation_calls.push(LifecycleHookCall {
                        func: prov_fid,
                        args: Vec::new(),
                    });
                }
                components.push(LifecycleComponentSpec {
                    class_id: entry.class_id,
                    ctor: FuncId::new(u32::MAX),
                    ctor_args: Vec::new(),
                    context_prop: None,
                    creation_calls,
                    steady_calls: vec![LifecycleHookCall {
                        func: entry.primary_func,
                        args: vec![LifecycleArgSpec::GlobalLoad(prop_global)],
                    }],
                    teardown_calls: Vec::new(),
                });
            }
            RnEntryKind::CallableModule => {
                let mut steady_calls = Vec::new();
                for fids in entry.methods.values() {
                    for &mfid in fids {
                        steady_calls.push(LifecycleHookCall {
                            func: mfid,
                            args: vec![LifecycleArgSpec::GlobalLoad(RN_BRIDGE_PAYLOAD_GLOBAL)],
                        });
                    }
                }
                if !steady_calls.is_empty() {
                    components.push(LifecycleComponentSpec {
                        class_id: entry.class_id,
                        ctor: FuncId::new(u32::MAX),
                        ctor_args: Vec::new(),
                        context_prop: None,
                        creation_calls: Vec::new(),
                        steady_calls,
                        teardown_calls: Vec::new(),
                    });
                }
            }
            RnEntryKind::DeepLinkListener => {
                components.push(LifecycleComponentSpec {
                    class_id: entry.class_id,
                    ctor: FuncId::new(u32::MAX),
                    ctor_args: Vec::new(),
                    context_prop: None,
                    creation_calls: Vec::new(),
                    steady_calls: vec![LifecycleHookCall {
                        func: entry.primary_func,
                        args: vec![LifecycleArgSpec::GlobalLoad(RN_DEEP_LINK_GLOBAL)],
                    }],
                    teardown_calls: Vec::new(),
                });
            }
            RnEntryKind::BridgeEventListener { is_device_emitter } => {
                let arg = if is_device_emitter && has_js_device_emit {
                    LifecycleArgSpec::Undefined
                } else {
                    LifecycleArgSpec::GlobalLoad(RN_BRIDGE_PAYLOAD_GLOBAL)
                };
                components.push(LifecycleComponentSpec {
                    class_id: entry.class_id,
                    ctor: FuncId::new(u32::MAX),
                    ctor_args: Vec::new(),
                    context_prop: None,
                    creation_calls: Vec::new(),
                    steady_calls: vec![LifecycleHookCall {
                        func: entry.primary_func,
                        args: vec![arg],
                    }],
                    teardown_calls: Vec::new(),
                });
            }
            RnEntryKind::AppStateListener => {
                components.push(LifecycleComponentSpec {
                    class_id: entry.class_id,
                    ctor: FuncId::new(u32::MAX),
                    ctor_args: Vec::new(),
                    context_prop: None,
                    creation_calls: Vec::new(),
                    steady_calls: vec![LifecycleHookCall {
                        func: entry.primary_func,
                        args: vec![LifecycleArgSpec::Undefined],
                    }],
                    teardown_calls: Vec::new(),
                });
            }
            RnEntryKind::WebViewMessageHandler => {
                components.push(LifecycleComponentSpec {
                    class_id: entry.class_id,
                    ctor: FuncId::new(u32::MAX),
                    ctor_args: Vec::new(),
                    context_prop: None,
                    creation_calls: Vec::new(),
                    steady_calls: vec![LifecycleHookCall {
                        func: entry.primary_func,
                        args: vec![LifecycleArgSpec::GlobalLoad(RN_BRIDGE_PAYLOAD_GLOBAL)],
                    }],
                    teardown_calls: Vec::new(),
                });
            }
        }
    }

    EntryPlan {
        config: LifecycleHarnessConfig {
            harness_func_name: RN_HARNESS_FUNC,
            cond_global: RN_COND_GLOBAL,
        },
        init_funcs,
        shared_preamble: Vec::new(),
        pre_intern_syms: Vec::new(),
        components,
        has_classes: !module.classes.is_empty(),
    }
}

/// Plan and append the React Native lifecycle harness onto `module` in-place
/// when `module` contains either multiple initializers or at least one discovered
/// React Native component, bridge module, or listener (`ADR-26` §3).
pub fn synthesize_rn_harness(
    module: &mut Module,
    links: &ModuleLinkTable,
    manifest_json: Option<&str>,
) -> LifecycleHarness {
    plan_rn_entry_model(module, links, manifest_json).append(module)
}

fn compute_rn_init_funcs(module: &Module, links: &ModuleLinkTable) -> Vec<FuncId> {
    let mut init_funcs = links.init_order().to_vec();
    let mut record_entries: BTreeSet<FuncId> = BTreeSet::new();
    for rec in &module.module_records {
        if let Some(efid) = rec.entry_func {
            record_entries.insert(efid);
        }
    }

    let f0 = FuncId::new(0);
    if let Some(fd0) = module.func(f0)
        && !fd0.is_external
        && !fd0.blocks.is_empty()
        && fd0.role != FuncRole::SyntheticHarness
        && !record_entries.contains(&f0)
        && !init_funcs.contains(&f0)
    {
        init_funcs.insert(0, f0);
    }

    let mut required_fids: BTreeSet<FuncId> = BTreeSet::new();
    for (fi, fd) in module.functions.iter().enumerate() {
        if fd.is_external || fd.blocks.is_empty() {
            continue;
        }
        let caller = FuncId::new(fi as u32);
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                if let Some(Inst {
                    op: Op::RequireModule { specifier },
                    ..
                }) = module.inst(iid)
                {
                    for target in links.resolve_require_module(module, Some(caller), *specifier) {
                        required_fids.insert(target);
                    }
                }
            }
        }
    }

    for rec in &module.module_records {
        if !matches!(
            rec.kind,
            ModuleRecordKind::Metro { .. } | ModuleRecordKind::Cjs { .. }
        ) {
            continue;
        }
        let Some(efid) = rec.entry_func else { continue };
        if let Some(efd) = module.func(efid)
            && !efd.is_external
            && !efd.blocks.is_empty()
            && !required_fids.contains(&efid)
            && !init_funcs.contains(&efid)
        {
            init_funcs.push(efid);
        }
    }

    init_funcs
}
