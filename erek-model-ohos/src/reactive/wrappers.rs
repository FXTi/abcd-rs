//! Reactive wrapper constructor/factory calls (`ObservedProperty*PU`, `SynchedProperty*`),
//! `addProvidedVar`, `ObservedObject.GetRawObject`, `LazyForEach.create`, `Context.animateTo`,
//! and root page registration call scanning.

use std::collections::{BTreeMap, HashMap, HashSet};

use erek_analysis::callgraph::reactive::{
    AttachedClassAccessor, ContextProvideSite, DYNAMIC_CONTEXT_CHANNEL_SYM, DataSourceIterCall,
    ReactiveWrapperKind, WrapperCallSite, WrapperMethodOp, WrapperMethodSite, peel_callable_func,
};
use erek_analysis::dataflow::const_strings::is_nullish_val;
use erek_analysis::dataflow::{
    FieldKey, classify_dyn_prop_key, const_string_sym, definitely_not_callable, peel_movs,
};
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::{CallKind, FuncId, InstId, Module, Op, Sym, ValueDef, ValueId};

use super::accessors::CollectedAccessors;
use super::sdk_member_prop_bit;
use super::view_methods::{
    classify_confirmed_storage_recv, classify_wrapper_ctor_name, is_global_obj_val,
    is_view_prototype_val, resolve_clean_sdk_ident,
};
use super::{SDK_PROP_ANIMATE_TO, SDK_PROP_ANIMATE_TO_IMM, SDK_PROP_CREATE, SDK_PROP_GET};

pub(super) struct ScannedWrappersAndUi {
    pub(super) wrapper_calls: BTreeMap<InstId, WrapperCallSite>,
    pub(super) provide_calls_by_inst: BTreeMap<InstId, ContextProvideSite>,
    pub(super) providers_by_alias: BTreeMap<Sym, Vec<ContextProvideSite>>,
    pub(super) has_dynamic_provide_alias: bool,
    pub(super) wrapper_method_calls: BTreeMap<InstId, WrapperMethodSite>,
    pub(super) wrapper_method_loads: HashMap<InstId, ValueId>,
    pub(super) get_raw_object_calls: BTreeMap<InstId, ValueId>,
    pub(super) root_registration_calls: HashSet<InstId>,
    pub(super) route_factory_funcs: HashSet<FuncId>,
    pub(super) polyfill_reflect_set_calls: HashSet<InstId>,
    pub(super) animate_to_calls: HashMap<InstId, (ValueId, ValueId)>,
    pub(super) lazy_foreach_calls: HashMap<InstId, DataSourceIterCall>,
    pub(super) subscriber_manager_get_calls: HashSet<InstId>,
}

pub(super) fn scan_wrappers_and_ui_calls(
    module: &Module,
    links: &ModuleLinkTable,
    global_written_syms: &HashSet<Sym>,
    explicit_global_written_syms: &HashSet<Sym>,
    val_cls: &HashMap<ValueId, Vec<InstId>>,
    _view_class_sites: &HashSet<InstId>,
    acc_state: &mut CollectedAccessors,
) -> ScannedWrappersAndUi {
    let proto_to_cls = &acc_state.proto_to_cls;
    let view_related_funcs = &acc_state.view_related_funcs;
    let class_accessors = &mut acc_state.class_accessors;
    let sealed_accessor_attach_insts = &mut acc_state.sealed_accessor_attach_insts;
    let mut wrapper_calls: BTreeMap<InstId, WrapperCallSite> = BTreeMap::new();
    let mut provide_calls_by_inst: BTreeMap<InstId, ContextProvideSite> = BTreeMap::new();
    let mut providers_by_alias: BTreeMap<Sym, Vec<ContextProvideSite>> = BTreeMap::new();
    let mut has_dynamic_provide_alias = false;
    let mut wrapper_method_calls: BTreeMap<InstId, WrapperMethodSite> = BTreeMap::new();
    let mut wrapper_method_loads: HashMap<InstId, ValueId> = HashMap::new();
    let mut get_raw_object_calls: BTreeMap<InstId, ValueId> = BTreeMap::new();
    let mut root_registration_calls: HashSet<InstId> = HashSet::new();
    let mut route_factory_funcs: HashSet<FuncId> = HashSet::new();
    let mut polyfill_reflect_set_calls: HashSet<InstId> = HashSet::new();
    let mut animate_to_calls: HashMap<InstId, (ValueId, ValueId)> = HashMap::new();
    let mut lazy_foreach_calls: HashMap<InstId, DataSourceIterCall> = HashMap::new();
    let mut subscriber_manager_get_calls: HashSet<InstId> = HashSet::new();

    // Precompute static member monkey-patching bits (`create`, `animateTo`,
    // `animateToImmediately`, `Get`) on non-fresh, non-user-class receivers so
    // `LazyForEach.create = evil` or `Context.animateTo = evil` stays conservative
    // while user `MyClass.create = fn` / `{ create: fn }` does not disable SDK modeling.
    let is_known_user_or_fresh_obj = |v: ValueId| -> bool {
        let pv = peel_movs(module, v);
        val_cls.contains_key(&v)
            || val_cls.contains_key(&pv)
            || proto_to_cls.contains_key(&v)
            || proto_to_cls.contains_key(&pv)
            || matches!(
                module.value(pv).and_then(|val| match val.def {
                    ValueDef::Inst(oi) => module.inst(oi).map(|i| &i.op),
                    _ => None,
                }),
                Some(
                    Op::AllocObject { .. }
                        | Op::AllocArray { .. }
                        | Op::AllocClosure { .. }
                        | Op::CreateObjectWithExcludedKeys { .. }
                        | Op::DefineClass(_)
                        | Op::DefineSendableClass(_)
                )
            )
    };
    let mut shadowed_sdk_props = 0u8;
    let mark_sdk_root_dyn = |fid: FuncId, v: ValueId, mask: &mut u8| match resolve_clean_sdk_ident(
        module,
        links,
        global_written_syms,
        explicit_global_written_syms,
        fid,
        v,
    )
    .as_deref()
    {
        Some("Context") => *mask |= SDK_PROP_ANIMATE_TO | SDK_PROP_ANIMATE_TO_IMM,
        Some("LazyForEach" | "ViewPU" | "View" | "ViewV2" | "BaseCustomDialog") => {
            *mask |= SDK_PROP_CREATE;
        }
        Some("SubscriberManager") => *mask |= SDK_PROP_GET,
        _ => {}
    };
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
                    } => {
                        if !is_global_obj_val(module, *object)
                            && !is_known_user_or_fresh_obj(*object)
                            && !definitely_not_callable(module, *value)
                            && let Some(bit) =
                                module.sym.resolve(*name).and_then(sdk_member_prop_bit)
                        {
                            shadowed_sdk_props |= bit;
                        }
                    }
                    Op::DefineMethod { object, name, .. } => {
                        if !is_global_obj_val(module, *object)
                            && !is_known_user_or_fresh_obj(*object)
                            && let Some(bit) =
                                module.sym.resolve(*name).and_then(sdk_member_prop_bit)
                        {
                            shadowed_sdk_props |= bit;
                        }
                    }
                    Op::StorePropDyn { object, key, value }
                    | Op::StoreOwnPropDyn {
                        object, key, value, ..
                    } => {
                        if !is_global_obj_val(module, *object)
                            && !is_known_user_or_fresh_obj(*object)
                        {
                            if let Some(ksym) = const_string_sym(module, *key) {
                                if !definitely_not_callable(module, *value)
                                    && let Some(bit) =
                                        module.sym.resolve(ksym).and_then(sdk_member_prop_bit)
                                {
                                    shadowed_sdk_props |= bit;
                                }
                            } else {
                                mark_sdk_root_dyn(fid, *object, &mut shadowed_sdk_props);
                            }
                        }
                    }
                    Op::DefineGetterSetterByValue { obj, key, .. }
                    | Op::DeleteProp { object: obj, key } => {
                        if !is_global_obj_val(module, *obj) && !is_known_user_or_fresh_obj(*obj) {
                            if let Some(ksym) = const_string_sym(module, *key) {
                                if let Some(bit) =
                                    module.sym.resolve(ksym).and_then(sdk_member_prop_bit)
                                {
                                    shadowed_sdk_props |= bit;
                                }
                            } else {
                                mark_sdk_root_dyn(fid, *obj, &mut shadowed_sdk_props);
                            }
                        }
                    }
                    Op::CopyDataProps { dst: obj, .. } | Op::SetObjectWithProto { obj, .. } => {
                        mark_sdk_root_dyn(fid, *obj, &mut shadowed_sdk_props);
                    }
                    Op::Call { callee, args, .. } if !args.is_empty() => {
                        let pcal = peel_movs(module, *callee);
                        if let Some(ValueDef::Inst(ci)) = module.value(pcal).map(|v| v.def)
                            && let Some(Op::LoadProp { name, .. }) = module.inst(ci).map(|i| &i.op)
                        {
                            match module.sym.resolve(*name) {
                                Some("defineProperty" | "set") => {
                                    let target = args[0];
                                    if !is_global_obj_val(module, target)
                                        && !is_known_user_or_fresh_obj(target)
                                    {
                                        if let Some(&k) = args.get(1)
                                            && let Some(ksym) = const_string_sym(module, k)
                                        {
                                            if let Some(bit) = module
                                                .sym
                                                .resolve(ksym)
                                                .and_then(sdk_member_prop_bit)
                                            {
                                                shadowed_sdk_props |= bit;
                                            }
                                        } else {
                                            mark_sdk_root_dyn(fid, target, &mut shadowed_sdk_props);
                                        }
                                    }
                                }
                                Some("defineProperties" | "setPrototypeOf" | "assign") => {
                                    mark_sdk_root_dyn(fid, args[0], &mut shadowed_sdk_props);
                                }
                                _ => {}
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }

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
                    Op::DefineGetterSetterByValue {
                        obj,
                        key,
                        getter,
                        setter,
                        ..
                    } => {
                        let FieldKey::Named(prop) = classify_dyn_prop_key(module, *key) else {
                            continue;
                        };
                        if matches!(module.sym.resolve(prop), Some("__proto__" | "constructor")) {
                            continue;
                        }
                        let pobj = peel_movs(module, *obj);
                        let target = if let Some(&cls_site) =
                            proto_to_cls.get(obj).or_else(|| proto_to_cls.get(&pobj))
                        {
                            Some((cls_site, false))
                        } else if let Some(cs) = val_cls.get(obj).or_else(|| val_cls.get(&pobj))
                            && let [cls_site] = cs.as_slice()
                            && module.sym.resolve(prop) != Some("prototype")
                        {
                            Some((*cls_site, true))
                        } else {
                            None
                        };
                        if let Some((cls_site, is_static)) = target {
                            let g_opt = if is_nullish_val(module, *getter) {
                                Some(None)
                            } else {
                                peel_callable_func(module, *getter).map(Some)
                            };
                            let s_opt = if is_nullish_val(module, *setter) {
                                Some(None)
                            } else {
                                peel_callable_func(module, *setter).map(Some)
                            };
                            if let (Some(gf), Some(sf)) = (g_opt, s_opt) {
                                sealed_accessor_attach_insts.insert(iid);
                                class_accessors.push(AttachedClassAccessor {
                                    attach_inst: Some(iid),
                                    class_site: cls_site,
                                    is_static,
                                    prop,
                                    getter: gf,
                                    setter: sf,
                                });
                            }
                        }
                    }
                    Op::Call {
                        callee,
                        this: _,
                        args,
                        kind: CallKind::New,
                    } => {
                        if let Some(ident) = resolve_clean_sdk_ident(
                            module,
                            links,
                            global_written_syms,
                            explicit_global_written_syms,
                            fid,
                            *callee,
                        ) && let Some(wkind) = classify_wrapper_ctor_name(&ident)
                        {
                            wrapper_calls.insert(
                                iid,
                                WrapperCallSite {
                                    func: fid,
                                    kind: wkind,
                                    init_arg: args.first().copied(),
                                    channel_domain: None,
                                    channel_key_val: None,
                                    channel_key: None,
                                    channel_two_way: wkind == ReactiveWrapperKind::SynchedTwoWay,
                                },
                            );
                        }
                    }
                    Op::Call {
                        callee,
                        this,
                        args,
                        kind: CallKind::Direct | CallKind::Dynamic,
                    } => {
                        // 1. Root page registrations: `loadDocument(...)`, `registerNamedRoute(...)`.
                        if let Some(ident) = resolve_clean_sdk_ident(
                            module,
                            links,
                            global_written_syms,
                            explicit_global_written_syms,
                            fid,
                            *callee,
                        ) {
                            if ident == "loadDocument" {
                                root_registration_calls.insert(iid);
                                continue;
                            }
                            if ident == "registerNamedRoute" {
                                root_registration_calls.insert(iid);
                                if let Some(&cb_val) = args.first()
                                    && let Some(rfid) = peel_callable_func(module, cb_val)
                                {
                                    route_factory_funcs.insert(rfid);
                                }
                                continue;
                            }
                        }

                        // 2. Member calls (`LoadProp { object, name }`).
                        let pcal = peel_movs(module, *callee);
                        let Some(ValueDef::Inst(load_iid)) = module.value(pcal).map(|v| v.def)
                        else {
                            continue;
                        };
                        let Some(Op::LoadProp { object, name }) =
                            module.inst(load_iid).map(|i| &i.op)
                        else {
                            continue;
                        };
                        let Some(mname) = module.sym.resolve(*name) else {
                            continue;
                        };

                        // `ViewPU.create(page)` / `View.create(page)` / `ViewV2.create(comp)` /
                        // `BaseCustomDialog.create(dlg)` (and member `loadDocument(page)`).
                        if (mname == "loadDocument"
                            || (mname == "create" && (shadowed_sdk_props & SDK_PROP_CREATE) == 0))
                            && matches!(
                                resolve_clean_sdk_ident(
                                    module,
                                    links,
                                    global_written_syms,
                                    explicit_global_written_syms,
                                    fid,
                                    *object,
                                )
                                .as_deref(),
                                Some("ViewPU" | "View" | "ViewV2" | "BaseCustomDialog")
                            )
                        {
                            root_registration_calls.insert(iid);
                            continue;
                        }

                        // `Context.animateTo(param, cb)` / `Context.animateToImmediately(param, cb)`
                        if matches!(mname, "animateTo" | "animateToImmediately")
                            && args.len() >= 2
                            && sdk_member_prop_bit(mname)
                                .is_some_and(|bit| (shadowed_sdk_props & bit) == 0)
                            && resolve_clean_sdk_ident(
                                module,
                                links,
                                global_written_syms,
                                explicit_global_written_syms,
                                fid,
                                *object,
                            )
                            .as_deref()
                                == Some("Context")
                        {
                            animate_to_calls.insert(iid, (args[0], args[1]));
                            continue;
                        }

                        // `LazyForEach.create(id, parentView, dataSource, itemGen, keyGen, ...)`
                        if mname == "create"
                            && args.len() >= 4
                            && (shadowed_sdk_props & SDK_PROP_CREATE) == 0
                            && resolve_clean_sdk_ident(
                                module,
                                links,
                                global_written_syms,
                                explicit_global_written_syms,
                                fid,
                                *object,
                            )
                            .as_deref()
                                == Some("LazyForEach")
                        {
                            let gen_end = args.len().min(6);
                            lazy_foreach_calls.insert(
                                iid,
                                DataSourceIterCall {
                                    data_source: args[2],
                                    generators: args[3..gen_end].to_vec().into_boxed_slice(),
                                },
                            );
                            continue;
                        }

                        // `ObservedObject.GetRawObject(x)`
                        if mname == "GetRawObject"
                            && args.len() == 1
                            && resolve_clean_sdk_ident(
                                module,
                                links,
                                global_written_syms,
                                explicit_global_written_syms,
                                fid,
                                *object,
                            )
                            .as_deref()
                                == Some("ObservedObject")
                        {
                            get_raw_object_calls.insert(iid, args[0]);
                            continue;
                        }

                        // `SubscriberManager.Get()`
                        if mname == "Get"
                            && args.is_empty()
                            && (shadowed_sdk_props & SDK_PROP_GET) == 0
                            && resolve_clean_sdk_ident(
                                module,
                                links,
                                global_written_syms,
                                explicit_global_written_syms,
                                fid,
                                *object,
                            )
                            .as_deref()
                                == Some("SubscriberManager")
                        {
                            subscriber_manager_get_calls.insert(iid);
                            continue;
                        }

                        // `Reflect.set(ViewPU.prototype, "finalizeConstruction", ...)` polyfill
                        if mname == "set"
                            && args.len() >= 2
                            && resolve_clean_sdk_ident(
                                module,
                                links,
                                global_written_syms,
                                explicit_global_written_syms,
                                fid,
                                *object,
                            )
                            .as_deref()
                                == Some("Reflect")
                            && is_view_prototype_val(
                                module,
                                links,
                                global_written_syms,
                                explicit_global_written_syms,
                                fid,
                                args[0],
                            )
                            && const_string_sym(module, args[1]).and_then(|s| module.sym.resolve(s))
                                == Some("finalizeConstruction")
                        {
                            polyfill_reflect_set_calls.insert(iid);
                            continue;
                        }

                        // `this.initializeConsume(alias, prop)` (inside ViewPU constructors/methods)
                        if mname == "initializeConsume"
                            && !args.is_empty()
                            && view_related_funcs.contains(&fid)
                            && this
                                .is_none_or(|t| peel_movs(module, t) == peel_movs(module, *object))
                        {
                            let alias_opt = if is_nullish_val(module, args[0]) {
                                args.get(1).and_then(|&v| const_string_sym(module, v))
                            } else {
                                const_string_sym(module, args[0])
                            };
                            if let Some(alias) = alias_opt {
                                wrapper_calls.insert(
                                    iid,
                                    WrapperCallSite {
                                        func: fid,
                                        kind: ReactiveWrapperKind::ContextConsume { alias },
                                        init_arg: None,
                                        channel_domain: None,
                                        channel_key_val: None,
                                        channel_key: None,
                                        channel_two_way: true,
                                    },
                                );
                            } else {
                                wrapper_calls.insert(
                                    iid,
                                    WrapperCallSite {
                                        func: fid,
                                        kind: ReactiveWrapperKind::ChannelBacked,
                                        init_arg: None,
                                        channel_domain: None,
                                        channel_key_val: None,
                                        channel_key: None,
                                        channel_two_way: false,
                                    },
                                );
                            }
                            continue;
                        }

                        // `this.addProvidedVar(alias, wrapper, ...)` (inside ViewPU constructors/methods)
                        if mname == "addProvidedVar"
                            && args.len() >= 2
                            && view_related_funcs.contains(&fid)
                            && this
                                .is_none_or(|t| peel_movs(module, t) == peel_movs(module, *object))
                        {
                            let alias = match const_string_sym(module, args[0]) {
                                Some(sym) => sym,
                                None => {
                                    has_dynamic_provide_alias = true;
                                    DYNAMIC_CONTEXT_CHANNEL_SYM
                                }
                            };
                            let info = ContextProvideSite {
                                call_inst: iid,
                                func: fid,
                                alias,
                                value: args[1],
                            };
                            provide_calls_by_inst.insert(iid, info);
                            providers_by_alias.entry(alias).or_default().push(info);
                            continue;
                        }

                        // Storage-backed factories (`createStorageLink`, `setAndLink`, …)
                        if matches!(
                            mname,
                            "createLocalStorageLink"
                                | "createLocalStorageProp"
                                | "setAndLink"
                                | "setAndProp"
                                | "createStorageLink"
                                | "createStorageProp"
                        ) && let Some(ch) = classify_confirmed_storage_recv(
                            module,
                            links,
                            global_written_syms,
                            explicit_global_written_syms,
                            view_related_funcs,
                            fid,
                            *object,
                            *this,
                            mname,
                        ) {
                            let two_way = mname.ends_with("Link");
                            wrapper_calls.insert(
                                iid,
                                WrapperCallSite {
                                    func: fid,
                                    kind: ReactiveWrapperKind::ChannelBacked,
                                    init_arg: args.get(1).copied(),
                                    channel_domain: Some(ch),
                                    channel_key_val: args.first().copied(),
                                    channel_key: args
                                        .first()
                                        .and_then(|&k| const_string_sym(module, k)),
                                    channel_two_way: two_way,
                                },
                            );
                            continue;
                        }

                        // Wrapper `.get()` / `.getUnmonitored()` / `.set(v)` / `.reset(v)` / `.aboutToBeDeleted()`
                        let recv_matches =
                            this.is_none_or(|t| peel_movs(module, t) == peel_movs(module, *object));
                        if recv_matches {
                            let wop = match (mname, args.as_slice()) {
                                ("get" | "getUnmonitored", []) => Some(WrapperMethodOp::Get),
                                ("set" | "reset", [val_arg, ..]) => {
                                    Some(WrapperMethodOp::Set(*val_arg))
                                }
                                (
                                    "aboutToBeDeleted"
                                    | "notifyPropertyHasBeenRead"
                                    | "syncPeerHasChanged"
                                    | "notifyPropertyHasChangedPU"
                                    | "purgeDependencyOnElmtId"
                                    | "delete",
                                    _,
                                ) => Some(WrapperMethodOp::LifecycleNoop),
                                _ => None,
                            };
                            if let Some(op) = wop {
                                let recv = peel_movs(module, *object);
                                wrapper_method_calls.insert(
                                    iid,
                                    WrapperMethodSite {
                                        func: fid,
                                        load_inst: load_iid,
                                        recv,
                                        op,
                                    },
                                );
                                wrapper_method_loads.insert(load_iid, recv);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    ScannedWrappersAndUi {
        wrapper_calls,
        provide_calls_by_inst,
        providers_by_alias,
        has_dynamic_provide_alias,
        wrapper_method_calls,
        wrapper_method_loads,
        get_raw_object_calls,
        root_registration_calls,
        route_factory_funcs,
        polyfill_reflect_set_calls,
        animate_to_calls,
        lazy_foreach_calls,
        subscriber_manager_get_calls,
    }
}
