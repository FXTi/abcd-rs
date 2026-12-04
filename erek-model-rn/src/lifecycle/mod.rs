//! React Native application, bridge, event-emitter, WebView, and navigation
//! entry discovery and steady-state `while (*)` [`erek_analysis::lifecycle::EntryPlan`]
//! synthesis (`ADR-26` §3, `#110`).

mod harness;
mod resolve;

pub use self::harness::{plan_rn_entry_model, synthesize_rn_harness};
pub(crate) use self::resolve::resolve_rn_callee_name;

use std::collections::{BTreeMap, BTreeSet};

use erek_analysis::dataflow::peel_movs;
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::function::Inst;
use erek_ir::id::{ClassId, FuncId, ValueId};
use erek_ir::module::Module;
use erek_ir::op::{CallKind, Op};

use self::resolve::{
    ClassDefSummary, ComponentTarget, collect_object_callable_props, extract_all_object_prop_vals,
    extract_named_object_props, index_cjs_default_exports, index_module_class_defs,
    resolve_component_values, resolve_provider_targets,
};
use crate::metro::peel_closure_func;

/// Synthetic harness function name appended to React Native modules.
pub const RN_HARNESS_FUNC: &str = "__erek_rn_harness__";

/// Synthetic global condition marker driving non-deterministic dispatch in
/// [`RN_HARNESS_FUNC`]'s steady-state lifecycle loop.
pub const RN_LIFECYCLE_COND_GLOBAL: &str = "__rn_lifecycle_cond__";

/// Alias for [`RN_LIFECYCLE_COND_GLOBAL`].
pub const RN_COND_GLOBAL: &str = RN_LIFECYCLE_COND_GLOBAL;

/// Synthetic global marker representing native launch `initialProps` passed into
/// `AppRegistry.registerComponent` root components.
pub const RN_INITIAL_PROPS_GLOBAL: &str = "__rn_initial_props__";

/// Synthetic global marker representing inbound deep-link URLs and React Navigation
/// route parameters (`Linking`, `Stack.Screen` `{ route: { params } }`).
pub const RN_DEEP_LINK_GLOBAL: &str = "__rn_deep_link__";

/// Synthetic global marker representing untrusted native-to-JS bridge / `WebView`
/// `onMessage` event payloads.
pub const RN_BRIDGE_PAYLOAD_GLOBAL: &str = "__rn_bridge_payload__";

/// Category of a discovered React Native entry point.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum RnEntryKind {
    /// Root component or runnable registered via `AppRegistry.registerComponent` / `registerRunnable`.
    AppComponent {
        /// `true` when backed by an ES6/React class constructor (`render`, `componentDidMount`, …).
        is_class: bool,
    },
    /// Callable JS module registered via `BatchedBridge.registerCallableModule`.
    CallableModule,
    /// Deep-link listener registered via `Linking.addEventListener("url", handler)`.
    DeepLinkListener,
    /// Native or JS bridge event listener (`DeviceEventEmitter` / `NativeEventEmitter`).
    BridgeEventListener {
        /// `true` when registered on `DeviceEventEmitter` (`ChannelDomain::DOMAIN_2`).
        is_device_emitter: bool,
    },
    /// App foreground/background listener (`AppState.addEventListener`).
    AppStateListener,
    /// `WebView` `onMessage` callback (`{ nativeEvent: { data } }`).
    WebViewMessageHandler,
    /// React Navigation screen component (`Stack.Screen` / `Tab.Screen` / `Drawer.Screen`).
    NavigationScreen {
        /// `true` when backed by a React class component.
        is_class: bool,
    },
}

/// A discovered React Native component, bridge module, or event-listener entry.
#[derive(Clone, Debug)]
pub struct DiscoveredRnEntry {
    /// Owning [`ClassId`].
    pub class_id: ClassId,
    /// Primary callable or class constructor [`FuncId`].
    pub primary_func: FuncId,
    /// Optional `AppRegistry` provider wrapper closure [`FuncId`] (`() => RootComp`).
    pub provider_func: Option<FuncId>,
    /// Entry classification.
    pub kind: RnEntryKind,
    /// Class/object methods (`render`, `componentDidMount`, or `BatchedBridge` methods).
    pub methods: BTreeMap<String, Vec<FuncId>>,
}

struct DiscoveryState<'a> {
    module: &'a Module,
    links: &'a ModuleLinkTable,
    class_defs: BTreeMap<ValueId, ClassDefSummary>,
    cjs_exports: BTreeMap<FuncId, Vec<ValueId>>,
    seen_keys: BTreeSet<(RnEntryKind, FuncId)>,
    out: Vec<DiscoveredRnEntry>,
}

/// Discover all React Native application, bridge, event, WebView, and navigation
/// entry points across `module`.
#[must_use]
pub fn discover_rn_entries(
    module: &Module,
    links: &ModuleLinkTable,
    _manifest_json: Option<&str>,
) -> Vec<DiscoveredRnEntry> {
    let mut st = DiscoveryState {
        module,
        links,
        class_defs: index_module_class_defs(module),
        cjs_exports: index_cjs_default_exports(module),
        seen_keys: BTreeSet::new(),
        out: Vec::new(),
    };

    for (fi, fd) in module.functions.iter().enumerate() {
        if fd.is_external || fd.blocks.is_empty() {
            continue;
        }
        let caller_fid = FuncId::new(fi as u32);
        let caller_cid = links.func_class(caller_fid).unwrap_or(fd.class_id);

        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(Inst {
                    op:
                        Op::Call {
                            callee, args, kind, ..
                        },
                    ..
                }) = module.inst(iid)
                else {
                    continue;
                };

                let callee_name = resolve_rn_callee_name(module, links, caller_fid, *callee);

                if matches!(kind, CallKind::Direct | CallKind::Dynamic)
                    && let Some(cname) = callee_name.as_deref()
                {
                    match cname {
                        "AppRegistry.registerComponent" | "AppRegistry.registerRunnable" => {
                            if let Some(&prov_arg) = args.get(1) {
                                record_app_registry_entry(
                                    &mut st,
                                    caller_cid,
                                    prov_arg,
                                    cname == "AppRegistry.registerRunnable",
                                );
                            }
                            continue;
                        }
                        "BatchedBridge.registerCallableModule" => {
                            if let Some(&mod_arg) = args.get(1) {
                                let methods = collect_object_callable_props(
                                    module,
                                    caller_fid,
                                    mod_arg,
                                    &st.class_defs,
                                );
                                if !methods.is_empty() {
                                    let anchor = methods
                                        .values()
                                        .next()
                                        .and_then(|v| v.first().copied())
                                        .unwrap_or(FuncId::new(u32::MAX));
                                    let kind_tag = RnEntryKind::CallableModule;
                                    if st.seen_keys.insert((kind_tag, anchor)) {
                                        st.out.push(DiscoveredRnEntry {
                                            class_id: caller_cid,
                                            primary_func: FuncId::new(u32::MAX),
                                            provider_func: None,
                                            kind: kind_tag,
                                            methods,
                                        });
                                    }
                                }
                            }
                            continue;
                        }
                        "Linking.addEventListener" | "expo-linking.addEventListener" => {
                            if let Some(&cbv) = args.get(1).or_else(|| args.first())
                                && let Some(cb_fid) = peel_closure_func(module, cbv)
                            {
                                push_callback_entry(&mut st, cb_fid, RnEntryKind::DeepLinkListener);
                            }
                            continue;
                        }
                        "DeviceEventEmitter.addListener" | "RCTDeviceEventEmitter.addListener" => {
                            if let Some(&cbv) = args.get(1)
                                && let Some(cb_fid) = peel_closure_func(module, cbv)
                            {
                                push_callback_entry(
                                    &mut st,
                                    cb_fid,
                                    RnEntryKind::BridgeEventListener {
                                        is_device_emitter: true,
                                    },
                                );
                            }
                            continue;
                        }
                        "NativeEventEmitter.addListener" | "EventEmitter.addListener" => {
                            if let Some(&cbv) = args.get(1)
                                && let Some(cb_fid) = peel_closure_func(module, cbv)
                            {
                                push_callback_entry(
                                    &mut st,
                                    cb_fid,
                                    RnEntryKind::BridgeEventListener {
                                        is_device_emitter: false,
                                    },
                                );
                            }
                            continue;
                        }
                        "AppState.addEventListener" => {
                            if let Some(&cbv) = args.get(1)
                                && let Some(cb_fid) = peel_closure_func(module, cbv)
                            {
                                push_callback_entry(&mut st, cb_fid, RnEntryKind::AppStateListener);
                            }
                            continue;
                        }
                        "createStackNavigator"
                        | "createNativeStackNavigator"
                        | "createBottomTabNavigator"
                        | "createDrawerNavigator" => {
                            if let Some(&routes_arg) = args.first() {
                                collect_static_nav_routes(&mut st, caller_fid, routes_arg);
                            }
                            continue;
                        }
                        _ => {}
                    }
                }

                inspect_jsx_or_component_call(&mut st, caller_fid, callee_name.as_deref(), args);
            }
        }
    }

    st.out
}

/// Whether `module` contains at least one JS-side `DeviceEventEmitter.emit(...)` call.
#[must_use]
pub(crate) fn module_has_device_emitter_emit(module: &Module, links: &ModuleLinkTable) -> bool {
    for (fi, fd) in module.functions.iter().enumerate() {
        if fd.is_external || fd.blocks.is_empty() {
            continue;
        }
        let fid = FuncId::new(fi as u32);
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                if let Some(Inst {
                    op:
                        Op::Call {
                            callee,
                            kind: CallKind::Direct | CallKind::Dynamic,
                            ..
                        },
                    ..
                }) = module.inst(iid)
                    && matches!(
                        resolve_rn_callee_name(module, links, fid, *callee).as_deref(),
                        Some("DeviceEventEmitter.emit" | "RCTDeviceEventEmitter.emit")
                    )
                {
                    return true;
                }
            }
        }
    }
    false
}

fn record_app_registry_entry(
    st: &mut DiscoveryState<'_>,
    caller_cid: ClassId,
    prov_arg: ValueId,
    is_runnable: bool,
) {
    let Some(prov_fid) = peel_closure_func(st.module, prov_arg) else {
        return;
    };
    if is_runnable {
        push_callback_entry(st, prov_fid, RnEntryKind::AppComponent { is_class: false });
        return;
    }

    let returned = resolve_provider_targets(
        st.module,
        st.links,
        prov_fid,
        &st.class_defs,
        &st.cjs_exports,
    );
    if returned.is_empty() {
        push_callback_entry(st, prov_fid, RnEntryKind::AppComponent { is_class: false });
        return;
    }
    for target in returned {
        match target {
            ComponentTarget::Class(summary) => {
                let kind = RnEntryKind::AppComponent { is_class: true };
                if st.seen_keys.insert((kind, summary.ctor)) {
                    let cls_id = st
                        .module
                        .func(summary.ctor)
                        .map_or(caller_cid, |f| f.class_id);
                    st.out.push(DiscoveredRnEntry {
                        class_id: cls_id,
                        primary_func: summary.ctor,
                        provider_func: Some(prov_fid),
                        kind,
                        methods: summary.methods,
                    });
                }
            }
            ComponentTarget::Func(comp_fid) => {
                let kind = RnEntryKind::AppComponent { is_class: false };
                if st.seen_keys.insert((kind, comp_fid)) {
                    let cls_id = st.module.func(comp_fid).map_or(caller_cid, |f| f.class_id);
                    st.out.push(DiscoveredRnEntry {
                        class_id: cls_id,
                        primary_func: comp_fid,
                        provider_func: (comp_fid != prov_fid).then_some(prov_fid),
                        kind,
                        methods: BTreeMap::new(),
                    });
                }
            }
        }
    }
}

fn inspect_jsx_or_component_call(
    st: &mut DiscoveryState<'_>,
    caller_fid: FuncId,
    callee_name: Option<&str>,
    args: &[ValueId],
) {
    let is_jsx_factory = callee_name.is_some_and(|n| {
        matches!(
            n,
            "React.createElement"
                | "createElement"
                | "jsx"
                | "jsxs"
                | "jsxDEV"
                | "react/jsx-runtime.jsx"
                | "react/jsx-runtime.jsxs"
                | "react/jsx-dev-runtime.jsxDEV"
        )
    });

    let (elem_name, props_opt) = if is_jsx_factory {
        let ename = args
            .first()
            .and_then(|&t| resolve_rn_callee_name(st.module, st.links, caller_fid, t));
        (ename, args.get(1).copied())
    } else {
        (callee_name.map(str::to_owned), args.first().copied())
    };

    let Some(props_val) = props_opt else { return };
    let Some(ename) = elem_name.as_deref() else {
        return;
    };

    if ename == "WebView" || ename.ends_with(".WebView") {
        for (_, cbv) in extract_named_object_props(st.module, caller_fid, props_val, "onMessage") {
            if let Some(cb_fid) = peel_closure_func(st.module, cbv) {
                push_callback_entry(st, cb_fid, RnEntryKind::WebViewMessageHandler);
            }
        }
    } else if ename == "Screen" || ename.ends_with(".Screen") {
        let comp_vals = extract_named_object_props(st.module, caller_fid, props_val, "component");
        for target in resolve_component_values(
            st.module,
            st.links,
            comp_vals,
            &st.class_defs,
            &st.cjs_exports,
        ) {
            push_screen_target(st, target);
        }
    }
}

fn push_screen_target(st: &mut DiscoveryState<'_>, target: ComponentTarget) {
    match target {
        ComponentTarget::Class(sum) => {
            let kind = RnEntryKind::NavigationScreen { is_class: true };
            if st.seen_keys.insert((kind, sum.ctor)) {
                let cid = st
                    .module
                    .func(sum.ctor)
                    .map_or(ClassId::new(0), |f| f.class_id);
                st.out.push(DiscoveredRnEntry {
                    class_id: cid,
                    primary_func: sum.ctor,
                    provider_func: None,
                    kind,
                    methods: sum.methods,
                });
            }
        }
        ComponentTarget::Func(fid) => {
            let kind = RnEntryKind::NavigationScreen { is_class: false };
            if st.seen_keys.insert((kind, fid)) {
                let cid = st.module.func(fid).map_or(ClassId::new(0), |f| f.class_id);
                st.out.push(DiscoveredRnEntry {
                    class_id: cid,
                    primary_func: fid,
                    provider_func: None,
                    kind,
                    methods: BTreeMap::new(),
                });
            }
        }
    }
}

fn push_callback_entry(st: &mut DiscoveryState<'_>, cb_fid: FuncId, kind: RnEntryKind) {
    let Some(fd) = st.module.func(cb_fid) else {
        return;
    };
    if fd.is_external || fd.blocks.is_empty() || !st.seen_keys.insert((kind, cb_fid)) {
        return;
    }
    st.out.push(DiscoveredRnEntry {
        class_id: fd.class_id,
        primary_func: cb_fid,
        provider_func: None,
        kind,
        methods: BTreeMap::new(),
    });
}

fn collect_static_nav_routes(st: &mut DiscoveryState<'_>, caller_fid: FuncId, routes_val: ValueId) {
    let methods = collect_object_callable_props(st.module, caller_fid, routes_val, &st.class_defs);
    for fids in methods.values() {
        for &fid in fids {
            push_screen_target(st, ComponentTarget::Func(fid));
        }
    }
    for (_, prop_val) in extract_all_object_prop_vals(st.module, caller_fid, routes_val) {
        let pv = peel_movs(st.module, prop_val);
        if let Some(sum) = st.class_defs.get(&pv).cloned() {
            push_screen_target(st, ComponentTarget::Class(sum));
        } else {
            for (_, screen_v) in extract_named_object_props(st.module, caller_fid, pv, "screen") {
                let psv = peel_movs(st.module, screen_v);
                if let Some(sum) = st.class_defs.get(&psv).cloned() {
                    push_screen_target(st, ComponentTarget::Class(sum));
                } else if let Some(fid) = peel_closure_func(st.module, psv) {
                    push_screen_target(st, ComponentTarget::Func(fid));
                }
            }
        }
    }
}
