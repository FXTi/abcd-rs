//! `ReactiveAccessorBridge` recognition, cross-module `#static_initializer`
//! `@Provide`/`@Consume` alias upgrade, and escaped `ViewPU` class constructor detection.

use std::collections::{BTreeMap, HashMap, HashSet};

use erek_analysis::callgraph::reactive::{
    AttachedClassAccessor, DYNAMIC_CONTEXT_CHANNEL_SYM, ReactiveAccessorBridge,
    ReactiveWrapperKind, ViewRenderCall, recognize_reactive_getter_body,
    recognize_reactive_setter_body,
};
use erek_analysis::dataflow::const_strings::{AccessorKey, AccessorPair, is_nullish_val};
use erek_analysis::dataflow::{StaticLexEnvIndex, peel_movs};
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::{CallKind, ClassId, FuncId, InstId, LexEnvKind, Module, Op, Sym, ValueDef, ValueId};

use super::accessors::CollectedAccessors;
use super::sdk::IndexedSdkAndStorage;
use super::storage::index_sdk_super_and_storage;
use super::view_methods::{IndexedViewSdkCalls, index_view_sdk_member_calls};
use super::wrappers::ScannedWrappersAndUi;

pub(super) struct FinalizedBridgesAndViews {
    pub(super) bridges_by_class_prop: HashMap<(InstId, Sym), ReactiveAccessorBridge>,
    pub(super) bridges_by_class: BTreeMap<InstId, Vec<ReactiveAccessorBridge>>,
    pub(super) accessors_by_class: HashMap<InstId, Box<[AttachedClassAccessor]>>,
    pub(super) accessor_lookup: HashMap<AccessorKey, AccessorPair>,
    pub(super) escaped_view_classes: HashSet<InstId>,
    pub(super) view_sdk: IndexedViewSdkCalls,
    pub(super) sdk_and_storage: IndexedSdkAndStorage,
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal finalization pass coordinating bridges, view SDK calls, and storage channels"
)]
pub(super) fn finalize_bridges_and_escaped_views(
    module: &Module,
    links: &ModuleLinkTable,
    lex_env: &StaticLexEnvIndex,
    explicit_global_written_syms: &HashSet<Sym>,
    sdk_ident_carriers: &HashMap<ValueId, String>,
    class_sites_ordered: &[(InstId, FuncId, FuncId, Option<ValueId>)],
    view_class_sites: &HashSet<InstId>,
    sdk_lifecycle_class_sites: HashSet<InstId>,
    class_super_site: &HashMap<InstId, InstId>,
    val_cls: &HashMap<ValueId, Vec<InstId>>,
    observed_decorator_calls: &HashSet<InstId>,
    carrier_insts: &[(ClassId, InstId)],
    acc_state: &mut CollectedAccessors,
    wrap_state: &mut ScannedWrappersAndUi,
) -> FinalizedBridgesAndViews {
    let class_accessors = &acc_state.class_accessors;
    let sealed_accessor_attach_insts = &acc_state.sealed_accessor_attach_insts;
    let own_non_bridge_inst_members = &mut acc_state.own_non_bridge_inst_members;
    let view_related_funcs = &acc_state.view_related_funcs;
    let view_inst_func_owners = &acc_state.view_inst_func_owners;
    let proto_to_cls = &acc_state.proto_to_cls;

    let wrapper_calls = &mut wrap_state.wrapper_calls;
    let provide_calls_by_inst = &mut wrap_state.provide_calls_by_inst;
    let providers_by_alias = &mut wrap_state.providers_by_alias;
    let mut has_dynamic_provide_alias = wrap_state.has_dynamic_provide_alias;
    let wrapper_method_calls = &mut wrap_state.wrapper_method_calls;
    let get_raw_object_calls = &wrap_state.get_raw_object_calls;
    // 4. Recognize `ReactiveAccessorBridge`s among attached instance accessors.
    let mut bridges_by_class_prop: HashMap<(InstId, Sym), ReactiveAccessorBridge> = HashMap::new();
    let mut bridges_by_class: BTreeMap<InstId, Vec<ReactiveAccessorBridge>> = BTreeMap::new();
    for acc in class_accessors {
        if acc.is_static {
            continue;
        }
        let Some(gfid) = acc.getter else {
            continue;
        };
        if let Some((backing_prop, unwraps_observed)) =
            recognize_reactive_getter_body(module, gfid, get_raw_object_calls)
        {
            let setter_ok = acc
                .setter
                .is_none_or(|sfid| recognize_reactive_setter_body(module, sfid, backing_prop));
            if setter_ok {
                let bridge = ReactiveAccessorBridge {
                    class_site: acc.class_site,
                    prop: acc.prop,
                    backing_prop,
                    getter: gfid,
                    setter: acc.setter,
                    unwraps_observed,
                };
                bridges_by_class_prop.insert((acc.class_site, acc.prop), bridge);
                let list = bridges_by_class.entry(acc.class_site).or_default();
                if !list.iter().any(|b| b.prop == bridge.prop) {
                    list.push(bridge);
                }
            }
        }
    }

    let mut by_cls_tmp: HashMap<InstId, Vec<AttachedClassAccessor>> = HashMap::new();
    let mut accessor_lookup: HashMap<AccessorKey, AccessorPair> = HashMap::new();
    for &acc in class_accessors {
        by_cls_tmp.entry(acc.class_site).or_default().push(acc);
        if !acc.is_static && bridges_by_class_prop.contains_key(&(acc.class_site, acc.prop)) {
            continue;
        }
        if !acc.is_static {
            own_non_bridge_inst_members.insert((acc.class_site, acc.prop));
        }
        let entry = accessor_lookup
            .entry((acc.class_site, acc.is_static, acc.prop))
            .or_insert((None, None));
        if let Some(g) = acc.getter {
            entry.0 = Some(g);
        }
        if let Some(s) = acc.setter {
            entry.1 = Some(s);
        }
    }
    let accessors_by_class: HashMap<InstId, Box<[AttachedClassAccessor]>> = by_cls_tmp
        .into_iter()
        .map(|(k, v)| (k, v.into_boxed_slice()))
        .collect();

    let view_sdk = index_view_sdk_member_calls(
        module,
        lex_env,
        view_class_sites,
        view_related_funcs,
        view_inst_func_owners,
        class_super_site,
        own_non_bridge_inst_members,
        &bridges_by_class_prop,
        &accessor_lookup,
    );

    let sdk_and_storage = index_sdk_super_and_storage(
        module,
        links,
        lex_env,
        explicit_global_written_syms,
        sdk_ident_carriers,
        class_sites_ordered,
        view_class_sites,
        sdk_lifecycle_class_sites,
        view_related_funcs,
        view_inst_func_owners,
        class_super_site,
        proto_to_cls,
        val_cls,
        own_non_bridge_inst_members,
        &bridges_by_class_prop,
        &accessor_lookup,
        observed_decorator_calls,
        carrier_insts,
        wrapper_calls,
        wrapper_method_calls,
    );
    for &siid in sdk_and_storage.storage_api_calls.keys() {
        wrapper_method_calls.remove(&siid);
    }
    let const_strings = &sdk_and_storage.const_strings;
    // Upgrade cross-module / `#static_initializer` `@Provide` and `@Consume` aliases!
    if has_dynamic_provide_alias {
        providers_by_alias.clear();
        has_dynamic_provide_alias = false;
        for info in provide_calls_by_inst.values_mut() {
            if info.alias == DYNAMIC_CONTEXT_CHANNEL_SYM
                && let Some(Op::Call { args, .. }) = module.inst(info.call_inst).map(|i| &i.op)
                && let Some(&a0) = args.first()
                && let Some(resolved_sym) = const_strings.const_string_sym(module, a0)
            {
                info.alias = resolved_sym;
            }
            if info.alias == DYNAMIC_CONTEXT_CHANNEL_SYM {
                has_dynamic_provide_alias = true;
            }
            providers_by_alias
                .entry(info.alias)
                .or_default()
                .push(*info);
        }
    }
    for (&wiid, wc) in wrapper_calls.iter_mut() {
        if wc.kind == ReactiveWrapperKind::ChannelBacked
            && wc.channel_domain.is_none()
            && let Some(Op::Call { callee, args, .. }) = module.inst(wiid).map(|i| &i.op)
            && let Some(&a0) = args.first()
            && let Some(alias) = if is_nullish_val(module, a0) {
                args.get(1)
                    .and_then(|&v| const_strings.const_string_sym(module, v))
            } else {
                const_strings.const_string_sym(module, a0)
            }
            && let Some(ValueDef::Inst(liid)) =
                module.value(peel_movs(module, *callee)).map(|v| v.def)
            && let Some(Op::LoadProp { name, .. }) = module.inst(liid).map(|i| &i.op)
            && module.sym.resolve(*name) == Some("initializeConsume")
        {
            wc.kind = ReactiveWrapperKind::ContextConsume { alias };
            wc.channel_two_way = true;
        }
    }

    // 5. Identify `ViewPU` classes whose class constructor value escapes to
    //    an unknown external caller (so external code could invoke `new View(parent, params)`
    //    with arbitrary `params`).
    let mut escaped_view_classes: HashSet<InstId> = HashSet::new();
    for (fi, fd) in module.functions.iter().enumerate() {
        if fd.blocks.is_empty() {
            continue;
        }
        let _ = fi;
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                if sealed_accessor_attach_insts.contains(&iid) {
                    continue;
                }
                let mut used_cls_vals = Vec::new();
                inst.op.for_each_operand(|ov| {
                    if let Some(cs) = val_cls.get(&ov) {
                        for &c in cs {
                            if view_class_sites.contains(&c) && !used_cls_vals.contains(&(ov, c)) {
                                used_cls_vals.push((ov, c));
                            }
                        }
                    }
                });
                for (ov, cls_site) in used_cls_vals {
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
                        | Op::Switch(_) => true,
                        Op::PutLexVar { kind, .. } => {
                            *kind != LexEnvKind::Patch && !lex_env.env_ids_at(iid).is_empty()
                        }
                        Op::StoreModuleVar { .. } => links.has_multi_record_esm(),
                        Op::LoadProp { object, name } if *object == ov => {
                            module.sym.resolve(*name) != Some("__proto__")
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
                        } if *object == ov && *value != ov => {
                            !matches!(module.sym.resolve(*name), Some("prototype" | "__proto__"))
                        }
                        Op::DefineMethod {
                            object,
                            name,
                            func: mval,
                            ..
                        } if *object == ov && *mval != ov => {
                            !matches!(module.sym.resolve(*name), Some("prototype" | "__proto__"))
                        }
                        Op::DefineClass(sub) | Op::DefineSendableClass(sub)
                            if sub.heritage == Some(ov) =>
                        {
                            true
                        }
                        Op::Call {
                            callee,
                            this,
                            args,
                            kind: CallKind::New,
                        } => *callee == ov && this.is_none_or(|t| t != ov) && !args.contains(&ov),
                        Op::Call {
                            callee,
                            this,
                            args,
                            kind: CallKind::Direct | CallKind::Dynamic,
                        } if observed_decorator_calls.contains(&iid) => {
                            *callee != ov && *this != Some(ov) && args.as_slice() == [ov]
                        }
                        Op::Call {
                            callee,
                            this,
                            args,
                            kind: CallKind::Direct | CallKind::Dynamic,
                        } if matches!(
                            view_sdk.view_render_calls.get(&iid),
                            Some(ViewRenderCall::ObserveComponent {
                                view_class: Some(vc),
                                ..
                            }) if *vc == ov
                        ) =>
                        {
                            *callee != ov
                                && *this != Some(ov)
                                && args.iter().enumerate().all(|(i, &av)| av != ov || i == 1)
                        }
                        _ => false,
                    };
                    if !safe {
                        escaped_view_classes.insert(cls_site);
                    }
                }
            }
        }
    }

    wrap_state.has_dynamic_provide_alias = has_dynamic_provide_alias;
    FinalizedBridgesAndViews {
        bridges_by_class_prop,
        bridges_by_class,
        accessors_by_class,
        accessor_lookup,
        escaped_view_classes,
        view_sdk,
        sdk_and_storage,
    }
}
