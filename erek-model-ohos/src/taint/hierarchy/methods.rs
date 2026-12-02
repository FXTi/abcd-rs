//! Class member method binding, prototype-mutation tracking, and `this` carrier propagation.

use std::collections::{HashMap, HashSet, VecDeque};

use erek_analysis::dataflow::{
    ParamBinding, const_string_sym, definitely_not_callable, param_binding, peel_movs,
};
use erek_ir::{
    CallKind, Const, ConstId, FuncId, FunctionKind, InstId, LexEnvKind, LitMethodKind, Op, Sym,
    ValueId,
};
use erek_taint::platform::ReactiveTaintViewCtx;

use super::{LocalViewHierarchy, is_modeled_sdk_view_method_name, peel_callable_func};

impl LocalViewHierarchy {
    pub(super) fn populate_methods_and_this(
        &mut self,
        ctx: &ReactiveTaintViewCtx<'_, '_>,
        class_sites_ordered: &[(InstId, FuncId, FuncId, Option<ValueId>)],
        val_cls: &HashMap<ValueId, Vec<InstId>>,
        proto_to_cls: &HashMap<ValueId, InstId>,
        sdk_view_protos: &HashSet<ValueId>,
    ) {
        let module = ctx.module();
        let lex_env = ctx.static_lex_env();
        let view_class_sites = &self.view_class_sites;
        let sdk_base_class_sites = &self.sdk_base_class_sites;
        let bridged_prop_set = &self.bridged_prop_set;
        let mut view_func_class_site: HashMap<FuncId, InstId> = HashMap::new();
        let mut sdk_func_class_site: HashMap<FuncId, InstId> = HashMap::new();
        let mut ambiguous_sdk_funcs: HashSet<FuncId> = HashSet::new();
        let mut ctor_of_sdk_func: HashMap<FuncId, FuncId> = HashMap::new();
        let mut direct_sdk_member_funcs: HashSet<FuncId> = HashSet::new();
        let mut proto_mutated_classes: HashSet<InstId> = HashSet::new();
        let mut own_inst_overrides: HashSet<(InstId, Sym)> = HashSet::new();
        let mut dyn_overridden_classes: HashSet<InstId> = HashSet::new();
        let mut inst_methods_by_class: HashMap<(InstId, Sym), Vec<FuncId>> = HashMap::new();
        let mut shadowed_sdk_view_methods: HashSet<Sym> = HashSet::new();
        let mut all_sdk_view_methods_shadowed = false;

        let bind_sdk_func = |sdk_map: &mut HashMap<FuncId, InstId>,
                             ambig: &mut HashSet<FuncId>,
                             fid: FuncId,
                             cs: InstId| {
            if let Some(&prev) = sdk_map.get(&fid) {
                if prev != cs {
                    ambig.insert(fid);
                }
            } else {
                sdk_map.insert(fid, cs);
            }
        };

        let push_method =
            |map: &mut HashMap<(InstId, Sym), Vec<FuncId>>, cs: InstId, sym: Sym, fid: FuncId| {
                if module
                    .func(fid)
                    .is_some_and(|f| !f.is_external && !f.blocks.is_empty())
                {
                    let list = map.entry((cs, sym)).or_default();
                    if !list.contains(&fid) {
                        list.push(fid);
                    }
                }
            };

        for &(cls_site, _enc_fid, ctor, _heritage) in class_sites_ordered {
            let is_view_cls = view_class_sites.contains(&cls_site);
            let is_sdk_cls = sdk_base_class_sites.contains(&cls_site);
            if is_view_cls {
                view_func_class_site.insert(ctor, cls_site);
            }
            if is_sdk_cls {
                bind_sdk_func(
                    &mut sdk_func_class_site,
                    &mut ambiguous_sdk_funcs,
                    ctor,
                    cls_site,
                );
                ctor_of_sdk_func.insert(ctor, ctor);
                direct_sdk_member_funcs.insert(ctor);
            }
            let Some(Op::DefineClass(cls) | Op::DefineSendableClass(cls)) =
                module.inst(cls_site).map(|i| &i.op)
            else {
                continue;
            };
            let mut c_stack = vec![cls.members];
            let mut c_seen: Vec<ConstId> = Vec::new();
            while let Some(cur_cid) = c_stack.pop() {
                if c_seen.contains(&cur_cid) || c_seen.len() >= 16 {
                    continue;
                }
                c_seen.push(cur_cid);
                match module.consts.get(cur_cid) {
                    Some(Const::LiteralBufferRef(inner)) => c_stack.push(*inner),
                    Some(Const::ArrayLiteral(items)) => {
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
                                    view_func_class_site.insert(*mfid, cls_site);
                                }
                                if is_sdk_cls {
                                    bind_sdk_func(
                                        &mut sdk_func_class_site,
                                        &mut ambiguous_sdk_funcs,
                                        *mfid,
                                        cls_site,
                                    );
                                    direct_sdk_member_funcs.insert(*mfid);
                                }
                                let (is_static, mkind) =
                                    if let Some(attr) = cls.member_attrs.get(pair_idx) {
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
                                if !is_static {
                                    if !matches!(
                                        mkind,
                                        Some(FunctionKind::Getter | FunctionKind::Setter)
                                    ) {
                                        own_inst_overrides.insert((cls_site, *name_sym));
                                        push_method(
                                            &mut inst_methods_by_class,
                                            cls_site,
                                            *name_sym,
                                            *mfid,
                                        );
                                    } else if !bridged_prop_set.contains(&(cls_site, *name_sym)) {
                                        own_inst_overrides.insert((cls_site, *name_sym));
                                    }
                                }
                                pair_idx += 1;
                                idx += 2;
                            } else {
                                idx += 1;
                            }
                        }
                    }
                    Some(Const::ObjectLiteral { keys, values }) => {
                        for (&kc, &vc) in keys.iter().zip(values.iter()) {
                            if let (
                                Some(Const::String(name_sym)),
                                Some(Const::MethodRef {
                                    func: mfid,
                                    kind: lit_kind,
                                }),
                            ) = (module.consts.get(kc), module.consts.get(vc))
                            {
                                if is_view_cls {
                                    view_func_class_site.insert(*mfid, cls_site);
                                }
                                if is_sdk_cls {
                                    bind_sdk_func(
                                        &mut sdk_func_class_site,
                                        &mut ambiguous_sdk_funcs,
                                        *mfid,
                                        cls_site,
                                    );
                                    direct_sdk_member_funcs.insert(*mfid);
                                }
                                if !matches!(
                                    lit_kind,
                                    LitMethodKind::Getter | LitMethodKind::Setter
                                ) {
                                    own_inst_overrides.insert((cls_site, *name_sym));
                                    push_method(
                                        &mut inst_methods_by_class,
                                        cls_site,
                                        *name_sym,
                                        *mfid,
                                    );
                                } else if !bridged_prop_set.contains(&(cls_site, *name_sym)) {
                                    own_inst_overrides.insert((cls_site, *name_sym));
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }

        for (fi, fd) in module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            if Some(fid) == ctx.harness_func() || fd.blocks.is_empty() {
                continue;
            }
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::SetObjectWithProto { obj, .. } => {
                            let pobj = peel_movs(module, *obj);
                            if let Some(&cls_site) =
                                proto_to_cls.get(obj).or_else(|| proto_to_cls.get(&pobj))
                            {
                                proto_mutated_classes.insert(cls_site);
                            }
                            if let Some(cs) = val_cls.get(obj).or_else(|| val_cls.get(&pobj)) {
                                for &cls_site in cs {
                                    proto_mutated_classes.insert(cls_site);
                                }
                            }
                            if sdk_view_protos.contains(obj) || sdk_view_protos.contains(&pobj) {
                                all_sdk_view_methods_shadowed = true;
                            }
                        }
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
                            if module.sym.resolve(*name) == Some("__proto__") {
                                if let Some(&cls_site) =
                                    proto_to_cls.get(object).or_else(|| proto_to_cls.get(&pobj))
                                {
                                    proto_mutated_classes.insert(cls_site);
                                }
                                if let Some(cs) = val_cls.get(object).or_else(|| val_cls.get(&pobj))
                                {
                                    for &cls_site in cs {
                                        proto_mutated_classes.insert(cls_site);
                                    }
                                }
                            }
                            if sdk_view_protos.contains(object) || sdk_view_protos.contains(&pobj) {
                                if !definitely_not_callable(module, *mval) {
                                    shadowed_sdk_view_methods.insert(*name);
                                }
                            } else if let Some(&cls_site) =
                                proto_to_cls.get(object).or_else(|| proto_to_cls.get(&pobj))
                            {
                                own_inst_overrides.insert((cls_site, *name));
                                if let Some(mfid) = peel_callable_func(module, *mval) {
                                    push_method(&mut inst_methods_by_class, cls_site, *name, mfid);
                                    if view_class_sites.contains(&cls_site) {
                                        view_func_class_site.insert(mfid, cls_site);
                                    }
                                    if sdk_base_class_sites.contains(&cls_site) {
                                        bind_sdk_func(
                                            &mut sdk_func_class_site,
                                            &mut ambiguous_sdk_funcs,
                                            mfid,
                                            cls_site,
                                        );
                                        direct_sdk_member_funcs.insert(mfid);
                                    }
                                }
                            } else if let Some(cs) =
                                val_cls.get(object).or_else(|| val_cls.get(&pobj))
                                && let [cls_site] = cs.as_slice()
                                && let Some(mfid) = peel_callable_func(module, *mval)
                            {
                                if view_class_sites.contains(cls_site) {
                                    view_func_class_site.insert(mfid, *cls_site);
                                }
                                if sdk_base_class_sites.contains(cls_site) {
                                    bind_sdk_func(
                                        &mut sdk_func_class_site,
                                        &mut ambiguous_sdk_funcs,
                                        mfid,
                                        *cls_site,
                                    );
                                    direct_sdk_member_funcs.insert(mfid);
                                }
                            }
                        }
                        Op::DefineGetterSetterByValue {
                            obj,
                            key,
                            getter,
                            setter,
                            ..
                        } => {
                            let pobj = peel_movs(module, *obj);
                            if sdk_view_protos.contains(obj) || sdk_view_protos.contains(&pobj) {
                                if let Some(ksym) = const_string_sym(module, *key) {
                                    shadowed_sdk_view_methods.insert(ksym);
                                } else {
                                    all_sdk_view_methods_shadowed = true;
                                }
                            } else if let Some(&cls_site) =
                                proto_to_cls.get(obj).or_else(|| proto_to_cls.get(&pobj))
                            {
                                if let Some(ksym) = const_string_sym(module, *key) {
                                    if !bridged_prop_set.contains(&(cls_site, ksym)) {
                                        own_inst_overrides.insert((cls_site, ksym));
                                    }
                                } else {
                                    dyn_overridden_classes.insert(cls_site);
                                }
                                for &v in [getter, setter] {
                                    if let Some(mfid) = peel_callable_func(module, v) {
                                        if view_class_sites.contains(&cls_site) {
                                            view_func_class_site.insert(mfid, cls_site);
                                        }
                                        if sdk_base_class_sites.contains(&cls_site) {
                                            bind_sdk_func(
                                                &mut sdk_func_class_site,
                                                &mut ambiguous_sdk_funcs,
                                                mfid,
                                                cls_site,
                                            );
                                            direct_sdk_member_funcs.insert(mfid);
                                        }
                                    }
                                }
                            }
                        }
                        Op::StorePropDyn { object, key, .. }
                        | Op::StoreOwnPropDyn { object, key, .. } => {
                            let pobj = peel_movs(module, *object);
                            if sdk_view_protos.contains(object) || sdk_view_protos.contains(&pobj) {
                                if let Some(ksym) = const_string_sym(module, *key) {
                                    shadowed_sdk_view_methods.insert(ksym);
                                } else {
                                    all_sdk_view_methods_shadowed = true;
                                }
                            } else if let Some(&cls_site) =
                                proto_to_cls.get(object).or_else(|| proto_to_cls.get(&pobj))
                            {
                                if let Some(ksym) = const_string_sym(module, *key) {
                                    own_inst_overrides.insert((cls_site, ksym));
                                    if module.sym.resolve(ksym) == Some("__proto__") {
                                        proto_mutated_classes.insert(cls_site);
                                    }
                                } else {
                                    dyn_overridden_classes.insert(cls_site);
                                    proto_mutated_classes.insert(cls_site);
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        // Close `sdk_func_class_site` and `view_func_class_site` over lexically nested closures.
        let mut init_sdk_fns: Vec<FuncId> = sdk_func_class_site.keys().copied().collect();
        init_sdk_fns.sort();
        let mut work: VecDeque<FuncId> = init_sdk_fns.into_iter().collect();
        while let Some(sf) = work.pop_front() {
            let Some(&cs) = sdk_func_class_site.get(&sf) else {
                continue;
            };
            let is_view = view_func_class_site.contains_key(&sf);
            let enc_ctor = ctor_of_sdk_func.get(&sf).copied();
            let Some(sfd) = module.func(sf) else { continue };
            for &b in &sfd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    let nested = match &inst.op {
                        Op::DefineFunc { body, .. } => Some(*body),
                        Op::AllocClosure { func }
                        | Op::CreateGenerator { func }
                        | Op::CreateAsyncGenerator { func } => peel_callable_func(module, *func),
                        _ => None,
                    };
                    if let Some(nf) = nested {
                        let first_visit = !sdk_func_class_site.contains_key(&nf);
                        bind_sdk_func(&mut sdk_func_class_site, &mut ambiguous_sdk_funcs, nf, cs);
                        if ambiguous_sdk_funcs.contains(&sf) {
                            ambiguous_sdk_funcs.insert(nf);
                        }
                        if is_view && !view_func_class_site.contains_key(&nf) {
                            view_func_class_site.insert(nf, cs);
                        }
                        if let Some(cf) = enc_ctor
                            && module.func(nf).is_some_and(|nfd| {
                                matches!(nfd.kind, FunctionKind::Arrow | FunctionKind::AsyncArrow)
                            })
                        {
                            ctor_of_sdk_func.entry(nf).or_insert(cf);
                        }
                        if first_visit {
                            work.push_back(nf);
                        }
                    }
                }
            }
        }

        // Compute valid `this` values across `sdk_func_class_site` and check instance-field
        // arrow/callable assignments (`this.onPropChanged = (p) => ...` or `this.declareWatch = evil`).
        let mut valid_sdk_this: HashMap<FuncId, HashSet<ValueId>> = HashMap::new();
        let mut this_lex_slots: HashSet<(u32, u16)> = HashSet::new();
        let mut non_this_lex_slots: HashSet<(u32, u16)> = HashSet::new();

        let mut sdk_fns_sorted: Vec<(FuncId, InstId)> =
            sdk_func_class_site.iter().map(|(&f, &c)| (f, c)).collect();
        sdk_fns_sorted.sort_by_key(|&(f, _)| f);

        for &(sf, _cs) in &sdk_fns_sorted {
            let Some(sfd) = module.func(sf) else { continue };
            let tset = valid_sdk_this.entry(sf).or_default();
            if (direct_sdk_member_funcs.contains(&sf)
                || !matches!(sfd.kind, FunctionKind::Arrow | FunctionKind::AsyncArrow))
                && let ParamBinding::Precise {
                    this_slot: Some(ts),
                    ..
                } = param_binding(module, sf)
                && let Some(&tp) = sfd.params.get(ts)
            {
                tset.insert(tp);
            }
            for &b in &sfd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    if let Some(inst) = module.inst(iid)
                        && matches!(
                            inst.op,
                            Op::Call {
                                kind: CallKind::Super
                                    | CallKind::SuperForwardAllArgs
                                    | CallKind::SuperSpread
                                    | CallKind::SuperArrow,
                                ..
                            }
                        )
                        && let Some(sr) = inst.result
                    {
                        tset.insert(sr);
                    }
                }
            }
        }

        for _ in 0..3 {
            for &(sf, _cs) in &sdk_fns_sorted {
                let Some(sfd) = module.func(sf) else { continue };
                for &b in &sfd.blocks {
                    let Some(bb) = module.block(b) else { continue };
                    for &iid in &bb.insts {
                        let Some(inst) = module.inst(iid) else {
                            continue;
                        };
                        match &inst.op {
                            Op::Mov { src } => {
                                if let Some(r) = inst.result
                                    && valid_sdk_this.get(&sf).is_some_and(|s| s.contains(src))
                                {
                                    valid_sdk_this.entry(sf).or_default().insert(r);
                                }
                            }
                            Op::Phi { entries } => {
                                if let Some(r) = inst.result
                                    && !entries.is_empty()
                                    && entries.iter().all(|(_, inc)| {
                                        *inc == r
                                            || valid_sdk_this
                                                .get(&sf)
                                                .is_some_and(|s| s.contains(inc))
                                    })
                                    && entries.iter().any(|(_, inc)| *inc != r)
                                {
                                    valid_sdk_this.entry(sf).or_default().insert(r);
                                }
                            }
                            Op::PutLexVar {
                                slot, value, kind, ..
                            } if *kind != LexEnvKind::Patch => {
                                let pv = peel_movs(module, *value);
                                let is_t = valid_sdk_this
                                    .get(&sf)
                                    .is_some_and(|s| s.contains(value) || s.contains(&pv));
                                for &eid in lex_env.env_ids_at(iid) {
                                    if is_t {
                                        this_lex_slots.insert((eid, *slot));
                                    } else {
                                        non_this_lex_slots.insert((eid, *slot));
                                    }
                                }
                            }
                            Op::GetLexVar { slot, kind, .. } if *kind != LexEnvKind::Patch => {
                                if let Some(r) = inst.result {
                                    let eids = lex_env.env_ids_at(iid);
                                    let is_captured_this = if eids.is_empty() {
                                        true
                                    } else {
                                        eids.iter().all(|&eid| {
                                            this_lex_slots.contains(&(eid, *slot))
                                                && !non_this_lex_slots.contains(&(eid, *slot))
                                        })
                                    };
                                    if is_captured_this {
                                        valid_sdk_this.entry(sf).or_default().insert(r);
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
        }

        for &(sf, cs) in &sdk_fns_sorted {
            if !view_class_sites.contains(&cs) {
                continue;
            }
            let Some(sfd) = module.func(sf) else { continue };
            for &b in &sfd.blocks {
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
                        }
                        | Op::DefineMethod {
                            object,
                            name,
                            func: value,
                            ..
                        } => {
                            let po = peel_movs(module, *object);
                            let on_this = valid_sdk_this
                                .get(&sf)
                                .is_some_and(|s| s.contains(object) || s.contains(&po));
                            if on_this {
                                if module
                                    .sym
                                    .resolve(*name)
                                    .is_some_and(is_modeled_sdk_view_method_name)
                                    && !definitely_not_callable(module, *value)
                                {
                                    own_inst_overrides.insert((cs, *name));
                                }
                                let oracle = ctx.oracle();
                                for mf in erek_taint::gap::resolve_callback_funcs(
                                    module, &oracle, *value, iid,
                                ) {
                                    push_method(&mut inst_methods_by_class, cs, *name, mf);
                                }
                            }
                        }
                        Op::StorePropDyn { object, key, value }
                        | Op::StoreOwnPropDyn {
                            object, key, value, ..
                        } => {
                            let po = peel_movs(module, *object);
                            let on_this = valid_sdk_this
                                .get(&sf)
                                .is_some_and(|s| s.contains(object) || s.contains(&po));
                            if on_this && !definitely_not_callable(module, *value) {
                                if let Some(ksym) = const_string_sym(module, *key) {
                                    if module
                                        .sym
                                        .resolve(ksym)
                                        .is_some_and(is_modeled_sdk_view_method_name)
                                    {
                                        own_inst_overrides.insert((cs, ksym));
                                    }
                                } else {
                                    dyn_overridden_classes.insert(cs);
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        self.view_func_class_site = view_func_class_site;
        self.sdk_func_class_site = sdk_func_class_site;
        self.ambiguous_sdk_funcs = ambiguous_sdk_funcs;
        self.ctor_of_sdk_func = ctor_of_sdk_func;
        self.direct_sdk_member_funcs = direct_sdk_member_funcs;
        self.proto_mutated_classes = proto_mutated_classes;
        self.own_inst_overrides = own_inst_overrides;
        self.dyn_overridden_classes = dyn_overridden_classes;
        self.inst_methods_by_class = inst_methods_by_class;
        self.shadowed_sdk_view_methods = shadowed_sdk_view_methods;
        self.all_sdk_view_methods_shadowed = all_sdk_view_methods_shadowed;
        self.valid_sdk_this = valid_sdk_this;
        self.non_this_lex_slots = non_this_lex_slots;
    }
}
