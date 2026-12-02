//! Steady-state `while (*)` OpenHarmony lifecycle harness planning and synthesis.

use erek_analysis::lifecycle::{
    ContextPropSpec, EntryPlan, LifecycleArgSpec, LifecycleComponentSpec, LifecycleHarness,
    LifecycleHarnessConfig, LifecycleHookCall, SharedPreambleInit,
};
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::Module;

use super::{
    OHOS_COND_GLOBAL, OHOS_CONTEXT_GLOBAL, OHOS_HARNESS_FUNC, OHOS_WANT_GLOBAL, OhosComponentKind,
    discover_components, func_calls_observe,
};

/// Creation-phase callbacks on `UIAbility` / `Ability` / `AbilityStage`
/// instances, paired with `(first_is_want, arity)`.
const ABILITY_CREATE: &[(&str, bool, usize)] = &[
    ("onCreate", true, 2),
    ("onAcceptWant", true, 1),
    ("onWindowStageCreate", false, 1),
    ("onWindowStageRestore", false, 1),
];

/// Steady-state re-entrant callbacks dispatched inside `while (*)` on
/// `UIAbility` / `Ability` / `AbilityStage` instances (`D3`, `#94`).
const ABILITY_STEADY: &[(&str, bool, usize)] = &[
    ("onForeground", false, 0),
    ("onNewWant", true, 2),
    ("onShare", true, 1),
    ("onContinue", true, 1),
    ("onSaveState", true, 2),
    ("onBackground", false, 0),
];

/// Teardown-phase callbacks on `UIAbility` / `Ability` / `AbilityStage`.
const ABILITY_TEARDOWN: &[(&str, bool, usize)] =
    &[("onWindowStageDestroy", false, 0), ("onDestroy", false, 0)];

/// Creation-phase callbacks on `*ExtensionAbility` instances.
const EXTENSION_CREATE: &[(&str, bool, usize)] = &[("onCreate", true, 1)];

/// Steady-state re-entrant callbacks dispatched inside `while (*)` on
/// `*ExtensionAbility` instances (`D3`, `#94`).
const EXTENSION_STEADY: &[(&str, bool, usize)] = &[
    ("onRequest", true, 2),
    ("onConnect", true, 1),
    ("onAddForm", true, 1),
    ("onCastToNormalForm", false, 1),
    ("onUpdateForm", false, 1),
    ("onFormEvent", false, 2),
    ("onWorkStart", true, 1),
    ("onWorkStop", true, 1),
    ("onReceive", true, 1),
    ("onSessionCreate", true, 2),
    ("onBackup", false, 0),
    ("onRestore", false, 1),
    ("onDisconnect", true, 1),
];

/// Teardown-phase callbacks on `*ExtensionAbility` instances.
const EXTENSION_TEARDOWN: &[(&str, bool, usize)] = &[("onDestroy", false, 0)];

/// Creation-phase hooks on ArkUI `ViewPU` / `View` instances.
const ARKUI_CREATE: &[&str] = &["aboutToAppear"];

/// Steady-state render/page hooks dispatched inside `while (*)` on ArkUI
/// `ViewPU` / `View` instances (`D3`, `#94`).
const ARKUI_STEADY: &[&str] = &[
    "onPageShow",
    "initialRender",
    "build",
    "rerender",
    "updateStateVars",
    "onBackPress",
    "onPageHide",
];

/// Teardown-phase hooks on ArkUI `ViewPU` / `View` instances.
const ARKUI_TEARDOWN: &[&str] = &["aboutToDisappear"];

fn build_hook_arg_specs(arity: usize, first_is_want: bool) -> Vec<LifecycleArgSpec> {
    (0..arity)
        .map(|i| {
            if i == 0 && first_is_want {
                LifecycleArgSpec::SharedPreamble(0)
            } else {
                LifecycleArgSpec::SharedPreamble(1)
            }
        })
        .collect()
}

/// Plan OpenHarmony component discovery and module-initializer ordering over
/// `module` and a prebuilt [`ModuleLinkTable`] without cloning `module` or
/// rebuilding `links` (`ADR-26` §3, `#71`).
#[must_use]
pub fn plan_ohos_entry_model(
    module: &Module,
    links: &ModuleLinkTable,
    module_json: Option<&str>,
) -> EntryPlan {
    let discovered = discover_components(module, links, module_json);
    let init_funcs = links.init_order().to_vec();

    let has_ability = discovered.iter().any(|c| {
        matches!(
            c.kind,
            OhosComponentKind::Ability | OhosComponentKind::ExtensionAbility
        )
    });
    let (shared_preamble, pre_intern_syms) = if has_ability {
        (
            vec![
                SharedPreambleInit::GlobalLoad(OHOS_WANT_GLOBAL),
                SharedPreambleInit::EmptyObject,
            ],
            vec!["context"],
        )
    } else {
        (Vec::new(), Vec::new())
    };

    let mut components = Vec::with_capacity(discovered.len());
    for comp in discovered {
        match comp.kind {
            OhosComponentKind::Ability => {
                let mut creation_calls = Vec::new();
                for &(mname, first_is_want, arity) in ABILITY_CREATE {
                    if let Some(fids) = comp.methods.get(mname) {
                        let args = build_hook_arg_specs(arity, first_is_want);
                        for &mfid in fids {
                            creation_calls.push(LifecycleHookCall {
                                func: mfid,
                                args: args.clone(),
                            });
                        }
                    }
                }
                let mut steady_calls = Vec::new();
                for &(mname, first_is_want, arity) in ABILITY_STEADY {
                    if let Some(fids) = comp.methods.get(mname) {
                        let args = build_hook_arg_specs(arity, first_is_want);
                        for &mfid in fids {
                            steady_calls.push(LifecycleHookCall {
                                func: mfid,
                                args: args.clone(),
                            });
                        }
                    }
                }
                let mut teardown_calls = Vec::new();
                for &(mname, first_is_want, arity) in ABILITY_TEARDOWN {
                    if let Some(fids) = comp.methods.get(mname) {
                        let args = build_hook_arg_specs(arity, first_is_want);
                        for &mfid in fids {
                            teardown_calls.push(LifecycleHookCall {
                                func: mfid,
                                args: args.clone(),
                            });
                        }
                    }
                }
                components.push(LifecycleComponentSpec {
                    class_id: comp.class_id,
                    ctor: comp.ctor,
                    ctor_args: Vec::new(),
                    context_prop: Some(ContextPropSpec {
                        prop_name: "context",
                        global_marker: OHOS_CONTEXT_GLOBAL,
                    }),
                    creation_calls,
                    steady_calls,
                    teardown_calls,
                });
            }
            OhosComponentKind::ExtensionAbility => {
                let mut creation_calls = Vec::new();
                for &(mname, first_is_want, arity) in EXTENSION_CREATE {
                    if let Some(fids) = comp.methods.get(mname) {
                        let args = build_hook_arg_specs(arity, first_is_want);
                        for &mfid in fids {
                            creation_calls.push(LifecycleHookCall {
                                func: mfid,
                                args: args.clone(),
                            });
                        }
                    }
                }
                let mut steady_calls = Vec::new();
                for &(mname, first_is_want, arity) in EXTENSION_STEADY {
                    if let Some(fids) = comp.methods.get(mname) {
                        let args = build_hook_arg_specs(arity, first_is_want);
                        for &mfid in fids {
                            steady_calls.push(LifecycleHookCall {
                                func: mfid,
                                args: args.clone(),
                            });
                        }
                    }
                }
                let mut teardown_calls = Vec::new();
                for &(mname, first_is_want, arity) in EXTENSION_TEARDOWN {
                    if let Some(fids) = comp.methods.get(mname) {
                        let args = build_hook_arg_specs(arity, first_is_want);
                        for &mfid in fids {
                            teardown_calls.push(LifecycleHookCall {
                                func: mfid,
                                args: args.clone(),
                            });
                        }
                    }
                }
                components.push(LifecycleComponentSpec {
                    class_id: comp.class_id,
                    ctor: comp.ctor,
                    ctor_args: Vec::new(),
                    context_prop: Some(ContextPropSpec {
                        prop_name: "context",
                        global_marker: OHOS_CONTEXT_GLOBAL,
                    }),
                    creation_calls,
                    steady_calls,
                    teardown_calls,
                });
            }
            OhosComponentKind::ArkUiView => {
                let mut creation_calls = Vec::new();
                for &mname in ARKUI_CREATE {
                    if let Some(fids) = comp.methods.get(mname) {
                        for &mfid in fids {
                            creation_calls.push(LifecycleHookCall {
                                func: mfid,
                                args: Vec::new(),
                            });
                        }
                    }
                }
                let mut steady_calls = Vec::new();
                for &mname in ARKUI_STEADY {
                    if let Some(fids) = comp.methods.get(mname) {
                        for &mfid in fids {
                            steady_calls.push(LifecycleHookCall {
                                func: mfid,
                                args: Vec::new(),
                            });
                        }
                    }
                }
                for (mname, fids) in &comp.methods {
                    let s = mname.as_str();
                    if ARKUI_CREATE.contains(&s)
                        || ARKUI_STEADY.contains(&s)
                        || ARKUI_TEARDOWN.contains(&s)
                    {
                        continue;
                    }
                    for &mfid in fids {
                        if func_calls_observe(module, mfid) {
                            steady_calls.push(LifecycleHookCall {
                                func: mfid,
                                args: Vec::new(),
                            });
                        }
                    }
                }
                let mut teardown_calls = Vec::new();
                for &mname in ARKUI_TEARDOWN {
                    if let Some(fids) = comp.methods.get(mname) {
                        for &mfid in fids {
                            teardown_calls.push(LifecycleHookCall {
                                func: mfid,
                                args: Vec::new(),
                            });
                        }
                    }
                }
                components.push(LifecycleComponentSpec {
                    class_id: comp.class_id,
                    ctor: comp.ctor,
                    ctor_args: vec![
                        LifecycleArgSpec::Undefined,
                        LifecycleArgSpec::FreshEmptyObject,
                    ],
                    context_prop: None,
                    creation_calls,
                    steady_calls,
                    teardown_calls,
                });
            }
        }
    }

    EntryPlan {
        config: LifecycleHarnessConfig {
            harness_func_name: OHOS_HARNESS_FUNC,
            cond_global: OHOS_COND_GLOBAL,
        },
        init_funcs,
        shared_preamble,
        pre_intern_syms,
        components,
        has_classes: !module.classes.is_empty(),
    }
}

/// Plan and append the OpenHarmony lifecycle harness onto `module` in-place
/// when `module` contains either multiple `func_main_0` initializers or at
/// least one discovered OpenHarmony / ArkUI component (`ADR-26` §3).
pub fn synthesize_ohos_harness(
    module: &mut Module,
    links: &ModuleLinkTable,
    module_json: Option<&str>,
) -> LifecycleHarness {
    plan_ohos_entry_model(module, links, module_json).append(module)
}
