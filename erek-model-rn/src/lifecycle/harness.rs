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

#[inline]
fn is_hermes_func(fd: &erek_ir::function::FunctionData) -> bool {
    fd.dialect == erek_ir::module::Dialect::DynamicEcma
        && fd.frame_abi == erek_ir::frame::FrameAbi::HERMES_DEFAULT
}

fn compute_rn_init_funcs(module: &Module, links: &ModuleLinkTable) -> Vec<FuncId> {
    let has_hermes_funcs = module
        .functions
        .iter()
        .any(|fd| !fd.is_external && !fd.blocks.is_empty() && is_hermes_func(fd));

    let mut init_funcs: Vec<FuncId> = links
        .init_order()
        .iter()
        .copied()
        .filter(|&fid| {
            module.func(fid).is_some_and(|fd| {
                fd.dialect == erek_ir::module::Dialect::DynamicEcma
                    && (!has_hermes_funcs || is_hermes_func(fd))
            })
        })
        .collect();

    let mut record_entries: BTreeSet<FuncId> = BTreeSet::new();
    for rec in &module.module_records {
        if let Some(efid) = rec.entry_func {
            record_entries.insert(efid);
        }
    }

    let mut global_inits: Vec<FuncId> = Vec::new();
    for (fi, fd) in module.functions.iter().enumerate() {
        let fid = FuncId::new(fi as u32);
        if fd.is_external
            || fd.blocks.is_empty()
            || fd.dialect != erek_ir::module::Dialect::DynamicEcma
            || record_entries.contains(&fid)
            || init_funcs.contains(&fid)
        {
            continue;
        }
        let schedule = if has_hermes_funcs {
            is_hermes_func(fd)
                && (fd.role == FuncRole::ModuleInit
                    || (fid == FuncId::new(0) && fd.role != FuncRole::SyntheticHarness))
        } else {
            fd.role == FuncRole::ModuleInit
        };
        if schedule {
            global_inits.push(fid);
        }
    }
    if !global_inits.is_empty() {
        global_inits.append(&mut init_funcs);
        init_funcs = global_inits;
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
            && efd.dialect == erek_ir::module::Dialect::DynamicEcma
            && !required_fids.contains(&efid)
            && !init_funcs.contains(&efid)
        {
            init_funcs.push(efid);
        }
    }

    init_funcs
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::specifier::RN_SPECIFIER_POLICY;
    use erek_ir::frame::FrameAbi;
    use erek_ir::function::{Block, FunctionData, Value, ValueDef};
    use erek_ir::id::{BlockId, ClassId, ValueId};
    use erek_ir::module::{ClassData, ClassRole, Dialect, FunctionKind};
    use erek_ir::ty::Ty;
    use erek_ir::verify_module;

    fn push_ret_func(
        module: &mut Module,
        cid: ClassId,
        name: &str,
        dialect: Dialect,
        abi: FrameAbi,
        role: FuncRole,
    ) -> FuncId {
        let sym = module.sym.intern(name);
        let fid = FuncId::new(module.functions.len() as u32);
        let mut fd = FunctionData::with_dialect(cid, sym, FunctionKind::Function, dialect);
        fd.frame_abi = abi;
        fd.role = role;
        let implicit = abi.slots.implicit_count();
        for i in 0..implicit {
            let vid = ValueId::new(module.values.len() as u32);
            module.values.push(Value {
                def: ValueDef::Param(i as u16),
                ty: Ty::Any,
            });
            fd.params.push(vid);
        }
        let bid = BlockId::new(module.blocks.len() as u32);
        let iid = erek_ir::id::InstId::new(module.insts.len() as u32);
        module.insts.push(Inst {
            op: Op::Return { value: None },
            result: None,
            block: bid,
            loc: None,
        });
        module.blocks.push(Block {
            insts: vec![iid],
            preds: Vec::new(),
        });
        fd.blocks.push(bid);
        module.functions.push(fd);
        module.classes[cid.index()].methods.push(fid);
        fid
    }

    #[test]
    fn rnoh_merged_module_schedules_hermes_module_init_and_skips_ark_func0() {
        for (ark_dialect, ark_abi, ark_role) in [
            (
                Dialect::DynamicEcma,
                FrameAbi::DYNAMIC_DEFAULT,
                FuncRole::Normal,
            ),
            (
                Dialect::DynamicEcma,
                FrameAbi::DYNAMIC_DEFAULT,
                FuncRole::ModuleInit,
            ),
            (
                Dialect::StaticArkTS,
                FrameAbi::for_static_arkts(false),
                FuncRole::Normal,
            ),
        ] {
            let mut m = Module::new();
            let ark_desc = m.sym.intern("LEntryAbility;");
            let ark_name = m.sym.intern("EntryAbility");
            m.classes.push(ClassData::new(ark_desc, ark_name));
            let hbc_desc = m.sym.intern("L_GLOBAL;");
            let hbc_name = m.sym.intern("_GLOBAL");
            let mut hbc_cls = ClassData::new(hbc_desc, hbc_name);
            hbc_cls.role = ClassRole::Global;
            m.classes.push(hbc_cls);

            let f_ark = push_ret_func(
                &mut m,
                ClassId::new(0),
                "onCreate",
                ark_dialect,
                ark_abi,
                ark_role,
            );
            let f_hermes = push_ret_func(
                &mut m,
                ClassId::new(1),
                "global",
                Dialect::DynamicEcma,
                FrameAbi::HERMES_DEFAULT,
                FuncRole::ModuleInit,
            );
            assert_eq!(f_ark, FuncId::new(0));
            assert_eq!(f_hermes, FuncId::new(1));
            assert!(verify_module(&m).is_ok());

            let links = ModuleLinkTable::build_with_policy(&m, None, RN_SPECIFIER_POLICY);
            assert_eq!(compute_rn_init_funcs(&m, &links), vec![f_hermes]);
            let plan = plan_rn_entry_model(&m, &links, None);
            assert_eq!(plan.init_funcs(), &[f_hermes]);
        }
    }
}
