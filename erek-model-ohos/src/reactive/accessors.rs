//! Prototype load tracking, `DefineClass` / `DefineGetterSetterByValue` accessor
//! extraction, and transitive `ViewPU` member-closure discovery.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use erek_analysis::callgraph::reactive::{AttachedClassAccessor, peel_callable_func};
use erek_analysis::dataflow::peel_movs;
use erek_ir::{Const, FuncId, FunctionKind, InstId, LitMethodKind, Module, Op, Sym, ValueId};

use super::view_methods::classify_view_lifecycle_method_name;

pub(super) struct CollectedAccessors {
    pub(super) proto_to_cls: HashMap<ValueId, InstId>,
    pub(super) class_accessors: Vec<AttachedClassAccessor>,
    pub(super) sealed_accessor_attach_insts: HashSet<InstId>,
    pub(super) own_non_bridge_inst_members: HashSet<(InstId, Sym)>,
    pub(super) view_related_funcs: HashSet<FuncId>,
    pub(super) view_inst_func_owners: HashMap<FuncId, Vec<InstId>>,
    pub(super) view_lifecycle_methods: HashMap<InstId, Vec<(Sym, FuncId, bool)>>,
}

pub(super) fn collect_prototypes_and_accessors(
    module: &Module,
    class_sites_ordered: &[(InstId, FuncId, FuncId, Option<ValueId>)],
    view_class_sites: &HashSet<InstId>,
    _class_super_site: &HashMap<InstId, InstId>,
    val_cls: &HashMap<ValueId, Vec<InstId>>,
) -> CollectedAccessors {
    // 3. Collect prototype loads (`Cls.prototype`), accessors (`DefineClass` +
    //    `DefineGetterSetterByValue`), `ReactiveAccessorBridge`s, wrapper calls,
    //    `addProvidedVar`, `ObservedObject.GetRawObject`, `loadDocument` /
    //    `registerNamedRoute`, and `finalizeConstruction` polyfill `Reflect.set`.
    let mut proto_to_cls: HashMap<ValueId, InstId> = HashMap::new();
    for fd in &module.functions {
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::LoadProp { object, name }
                        if module.sym.resolve(*name) == Some("prototype") =>
                    {
                        let pobj = peel_movs(module, *object);
                        if let Some(r) = inst.result
                            && let Some(cs) = val_cls.get(object).or_else(|| val_cls.get(&pobj))
                            && let [cls_site] = cs.as_slice()
                        {
                            proto_to_cls.insert(r, *cls_site);
                        }
                    }
                    Op::Mov { src } => {
                        if let Some(r) = inst.result
                            && let Some(&cls_site) = proto_to_cls.get(src)
                        {
                            proto_to_cls.insert(r, cls_site);
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    let mut class_accessors: Vec<AttachedClassAccessor> = Vec::new();
    let sealed_accessor_attach_insts: HashSet<InstId> = HashSet::new();
    let mut own_non_bridge_inst_members: HashSet<(InstId, Sym)> = HashSet::new();
    let mut view_related_funcs: HashSet<FuncId> = HashSet::new();
    let mut view_inst_func_owners: HashMap<FuncId, Vec<InstId>> = HashMap::new();
    let mut view_lifecycle_methods: HashMap<InstId, Vec<(Sym, FuncId, bool)>> = HashMap::new();
    let record_view_owner =
        |map: &mut HashMap<FuncId, Vec<InstId>>, fn_id: FuncId, cls_site: InstId| {
            let list = map.entry(fn_id).or_default();
            if !list.contains(&cls_site) && list.len() < 16 {
                list.push(cls_site);
            }
        };
    let record_view_lifecycle = |map: &mut HashMap<InstId, Vec<(Sym, FuncId, bool)>>,
                                 cls_site: InstId,
                                 sym: Sym,
                                 mfid: FuncId| {
        if let Some(takes_params) = module
            .sym
            .resolve(sym)
            .and_then(classify_view_lifecycle_method_name)
        {
            let list = map.entry(cls_site).or_default();
            if !list.iter().any(|&(s, f, _)| s == sym && f == mfid) {
                list.push((sym, mfid, takes_params));
            }
        }
    };

    // Accessors and own methods declared inside `DefineClass` / `DefineSendableClass` member arrays.
    for &(cls_site, _enc_fid, ctor, _heritage) in class_sites_ordered {
        let is_view_cls = view_class_sites.contains(&cls_site);
        if is_view_cls {
            view_related_funcs.insert(ctor);
            record_view_owner(&mut view_inst_func_owners, ctor, cls_site);
        }
        let Some(Op::DefineClass(cls) | Op::DefineSendableClass(cls)) =
            module.inst(cls_site).map(|i| &i.op)
        else {
            continue;
        };
        let mut inline_getters: BTreeMap<(bool, Sym), FuncId> = BTreeMap::new();
        let mut inline_setters: BTreeMap<(bool, Sym), FuncId> = BTreeMap::new();
        if let Some(Const::ArrayLiteral(items)) = module.consts.get(cls.members) {
            let tail_count = items.last().and_then(|&tc| match module.consts.get(tc) {
                Some(Const::Int8(v)) if (*v as i8) >= 0 => Some(*v as usize),
                Some(Const::Int32(v)) if (*v as i32) >= 0 => Some(*v as usize),
                Some(Const::Number(bits)) => {
                    let v = f64::from_bits(*bits);
                    (v.is_finite() && v >= 0.0).then_some(v as usize)
                }
                Some(Const::Int64(v)) if *v >= 0 => Some(*v as usize),
                Some(Const::UInt64(v)) => usize::try_from(*v).ok(),
                _ => None,
            });
            let mut idx = 0usize;
            let mut pair_idx = 0usize;
            while idx + 1 < items.len() {
                if let (
                    Some(Const::String(name_sym)),
                    Some(Const::MethodRef {
                        func: mfid,
                        kind: lit_kind,
                    }),
                ) = (
                    module.consts.get(items[idx]),
                    module.consts.get(items[idx + 1]),
                ) {
                    if is_view_cls {
                        view_related_funcs.insert(*mfid);
                    }
                    let (is_static, mkind) = if let Some(attr) = cls.member_attrs.get(pair_idx) {
                        (attr.is_static, Some(attr.kind))
                    } else {
                        let st = cls.member_attrs.is_empty()
                            && tail_count.is_some_and(|n| pair_idx >= n);
                        let fk = match lit_kind {
                            LitMethodKind::Getter => Some(FunctionKind::Getter),
                            LitMethodKind::Setter => Some(FunctionKind::Setter),
                            _ => module.func(*mfid).map(|f| f.kind),
                        };
                        (st, fk)
                    };
                    if is_view_cls && !is_static {
                        record_view_owner(&mut view_inst_func_owners, *mfid, cls_site);
                    }
                    match mkind {
                        Some(FunctionKind::Getter) => {
                            inline_getters.insert((is_static, *name_sym), *mfid);
                        }
                        Some(FunctionKind::Setter) => {
                            inline_setters.insert((is_static, *name_sym), *mfid);
                        }
                        _ => {
                            if !is_static {
                                own_non_bridge_inst_members.insert((cls_site, *name_sym));
                                if is_view_cls {
                                    record_view_lifecycle(
                                        &mut view_lifecycle_methods,
                                        cls_site,
                                        *name_sym,
                                        *mfid,
                                    );
                                }
                            }
                        }
                    }
                    pair_idx += 1;
                    idx += 2;
                } else {
                    idx += 1;
                }
            }
        }
        let mut all_keys: BTreeSet<(bool, Sym)> = BTreeSet::new();
        all_keys.extend(inline_getters.keys().copied());
        all_keys.extend(inline_setters.keys().copied());
        for (is_static, prop) in all_keys {
            class_accessors.push(AttachedClassAccessor {
                attach_inst: None,
                class_site: cls_site,
                is_static,
                prop,
                getter: inline_getters.get(&(is_static, prop)).copied(),
                setter: inline_setters.get(&(is_static, prop)).copied(),
            });
        }
    }

    // Pre-scan prototype method/accessor attachments onto `view_class_sites` (and
    // non-bridge prototype member overrides across all classes), then close
    // `view_related_funcs` over lexically nested closures (`DefineFunc` / `AllocClosure`).
    for fd in &module.functions {
        if fd.blocks.is_empty() {
            continue;
        }
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::DefineMethod {
                        object,
                        name,
                        func: mval,
                        ..
                    }
                    | Op::StoreProp {
                        object,
                        name,
                        value: mval,
                    }
                    | Op::StoreOwnPropName {
                        object,
                        name,
                        value: mval,
                        ..
                    } => {
                        let pobj = peel_movs(module, *object);
                        if let Some(&cls_site) =
                            proto_to_cls.get(object).or_else(|| proto_to_cls.get(&pobj))
                        {
                            own_non_bridge_inst_members.insert((cls_site, *name));
                            if view_class_sites.contains(&cls_site)
                                && let Some(mfid) = peel_callable_func(module, *mval)
                            {
                                view_related_funcs.insert(mfid);
                                record_view_owner(&mut view_inst_func_owners, mfid, cls_site);
                                if !matches!(
                                    module.func(mfid).map(|f| f.kind),
                                    Some(FunctionKind::Getter | FunctionKind::Setter)
                                ) {
                                    record_view_lifecycle(
                                        &mut view_lifecycle_methods,
                                        cls_site,
                                        *name,
                                        mfid,
                                    );
                                }
                            }
                        } else if let Some(cs) = val_cls.get(object).or_else(|| val_cls.get(&pobj))
                            && let [cls_site] = cs.as_slice()
                            && view_class_sites.contains(cls_site)
                            && let Some(mfid) = peel_callable_func(module, *mval)
                        {
                            view_related_funcs.insert(mfid);
                        }
                    }
                    Op::DefineGetterSetterByValue {
                        obj,
                        getter,
                        setter,
                        ..
                    } => {
                        let pobj = peel_movs(module, *obj);
                        let proto_cls_opt = proto_to_cls
                            .get(obj)
                            .copied()
                            .or_else(|| proto_to_cls.get(&pobj).copied());
                        let cls_opt = proto_cls_opt.or_else(|| {
                            val_cls
                                .get(obj)
                                .or_else(|| val_cls.get(&pobj))
                                .and_then(|cs| match cs.as_slice() {
                                    [c] => Some(*c),
                                    _ => None,
                                })
                        });
                        if let Some(cls_site) = cls_opt
                            && view_class_sites.contains(&cls_site)
                        {
                            for &v in [getter, setter] {
                                if let Some(mfid) = peel_callable_func(module, v) {
                                    view_related_funcs.insert(mfid);
                                    if proto_cls_opt.is_some() {
                                        record_view_owner(
                                            &mut view_inst_func_owners,
                                            mfid,
                                            cls_site,
                                        );
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    let mut view_fn_work: Vec<FuncId> = view_related_funcs.iter().copied().collect();
    while let Some(vf) = view_fn_work.pop() {
        let Some(vfd) = module.func(vf) else { continue };
        for &b in &vfd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                let inner_fid = match &inst.op {
                    Op::DefineFunc { body, .. } => Some(*body),
                    Op::AllocClosure { func }
                    | Op::CreateGenerator { func }
                    | Op::CreateAsyncGenerator { func } => peel_callable_func(module, *func),
                    _ => None,
                };
                if let Some(cfid) = inner_fid
                    && view_related_funcs.insert(cfid)
                {
                    view_fn_work.push(cfid);
                }
            }
        }
    }

    CollectedAccessors {
        proto_to_cls,
        class_accessors,
        sealed_accessor_attach_insts,
        own_non_bridge_inst_members,
        view_related_funcs,
        view_inst_func_owners,
        view_lifecycle_methods,
    }
}
