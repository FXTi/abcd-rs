//! ArkTS `.abc` side RNOH bridge surface extraction (`TurboModule` classes,
//! factory name bindings, `emitDeviceEvent`, and `callRNFunction`).

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ops::Range;

use erek_analysis::dataflow::peel_movs;
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::consts::Const;
use erek_ir::function::{Inst, ValueDef};
use erek_ir::id::{BlockId, ClassId, ConstId, FuncId, ValueId};
use erek_ir::module::{ClassRole, Dialect, FunctionKind, Modifiers, Module};
use erek_ir::op::{CallKind, CmpOp, MemberAttrs, Op};

use super::{
    ArkTsBridgeSurface, ArkTsDeviceEventEmit, ArkTsRnFunctionCall, ArkTsTurboModule,
    clamped_func_range, const_string_of, peel_closure_func, sym_str,
};
use crate::taint::RNOH_SPECIFIER_POLICY;

const TURBO_BASES: &[&str] = &[
    "UITurboModule",
    "TurboModule",
    "AnyThreadTurboModule",
    "RNOHTurboModule",
];

#[derive(Default)]
struct RawClassCand {
    class_name: String,
    ctor: Option<FuncId>,
    extends_turbo_base: bool,
    instantiated_in_factory: bool,
    explicit_names: BTreeSet<String>,
    methods: BTreeMap<String, Vec<FuncId>>,
}

/// Extract the ArkTS RNOH bridge surface across all functions in `module`.
#[must_use]
pub fn extract_arkts_bridge_surface(module: &Module) -> ArkTsBridgeSurface {
    extract_arkts_bridge_surface_in_range(module, 0..module.functions.len())
}

/// Extract the ArkTS RNOH bridge surface restricted to `func_range` (used on
/// merged `.abc` + `.hbc` modules before synthesizing cross-bridge wiring).
#[must_use]
pub fn extract_arkts_bridge_surface_in_range(
    module: &Module,
    func_range: Range<usize>,
) -> ArkTsBridgeSurface {
    let range = clamped_func_range(module, func_range);
    let links = ModuleLinkTable::build_with_policy(module, None, RNOH_SPECIFIER_POLICY);

    let mut cands_by_ctor: BTreeMap<FuncId, RawClassCand> = BTreeMap::new();
    let mut val_to_ctor: BTreeMap<ValueId, FuncId> = BTreeMap::new();
    let mut slot_to_ctor: BTreeMap<(ClassId, u32), FuncId> = BTreeMap::new();
    let mut global_to_ctor: BTreeMap<String, FuncId> = BTreeMap::new();

    // Pass 1: Harvest `DefineClass` / `DefineSendableClass`, prototype methods, and static `NAME`.
    for fi in range.clone() {
        let fid = FuncId::new(fi as u32);
        let Some(fd) = module.func(fid) else { continue };
        let cid = links.func_class(fid).unwrap_or(fd.class_id);
        let mut proto_to_ctor: BTreeMap<ValueId, FuncId> = BTreeMap::new();

        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                if let Op::DefineClass(cls) | Op::DefineSendableClass(cls) = &inst.op {
                    let ctor = cls.ctor;
                    let raw_name = clean_arkts_class_name(
                        module
                            .func(ctor)
                            .map_or("", |cfd| sym_str(module, cfd.name)),
                    );
                    let extends_tb = cls
                        .heritage
                        .is_some_and(|h| heritage_is_turbo_base(module, &links, fid, h));
                    let entry = cands_by_ctor.entry(ctor).or_default();
                    if entry.class_name.is_empty() && !raw_name.is_empty() {
                        entry.class_name = raw_name;
                    }
                    entry.ctor = Some(ctor);
                    entry.extends_turbo_base |= extends_tb;
                    collect_member_buffer(
                        module,
                        cls.members,
                        &cls.member_attrs,
                        &mut entry.methods,
                        &mut entry.explicit_names,
                    );
                    if let Some(res) = inst.result {
                        val_to_ctor.insert(res, ctor);
                    }
                }
            }
        }

        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::Mov { src } => {
                        if let (Some(res), Some(&ctor)) =
                            (inst.result, val_to_ctor.get(&peel_movs(module, *src)))
                        {
                            val_to_ctor.insert(res, ctor);
                        }
                    }
                    Op::StoreModuleVar { index, value } => {
                        if let Some(&ctor) = val_to_ctor.get(&peel_movs(module, *value)) {
                            slot_to_ctor.insert((cid, *index), ctor);
                        }
                    }
                    Op::StoreGlobal { name, value }
                    | Op::StoreGlobalRecord { name, value, .. }
                    | Op::TryStoreGlobal { name, value } => {
                        if let Some(&ctor) = val_to_ctor.get(&peel_movs(module, *value)) {
                            global_to_ctor.insert(sym_str(module, *name).to_owned(), ctor);
                        }
                    }
                    Op::LoadProp { object, name } if sym_str(module, *name) == "prototype" => {
                        if let (Some(res), Some(&ctor)) =
                            (inst.result, val_to_ctor.get(&peel_movs(module, *object)))
                        {
                            proto_to_ctor.insert(res, ctor);
                        }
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
                    } => {
                        let obj_root = peel_movs(module, *object);
                        let prop = sym_str(module, *name);
                        if prop == "NAME"
                            && let Some(&ctor) = val_to_ctor.get(&obj_root)
                            && let Some(s) = const_string_of(module, *value)
                            && !s.is_empty()
                            && let Some(cand) = cands_by_ctor.get_mut(&ctor)
                        {
                            cand.explicit_names.insert(s);
                        } else if let Some(&ctor) = proto_to_ctor.get(&obj_root)
                            && let Some(mfid) = peel_closure_func(module, *value)
                            && is_user_method_name(prop)
                            && let Some(cand) = cands_by_ctor.get_mut(&ctor)
                        {
                            push_method(&mut cand.methods, prop, mfid);
                        }
                    }
                    Op::DefineMethod {
                        object, name, func, ..
                    } => {
                        let obj_root = peel_movs(module, *object);
                        let prop = sym_str(module, *name);
                        if let Some(&ctor) = proto_to_ctor.get(&obj_root)
                            && let Some(mfid) = peel_closure_func(module, *func)
                            && is_user_method_name(prop)
                            && let Some(cand) = cands_by_ctor.get_mut(&ctor)
                        {
                            push_method(&mut cand.methods, prop, mfid);
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    // Pass 1b: Fallback convention scan (`ClassName#method`, `ClassName.prototype.method`,
    // and StaticArkTS `ClassData` records without `DefineClass`).
    let mut named_cands: BTreeMap<String, RawClassCand> = BTreeMap::new();
    let known_class_names: BTreeSet<String> = cands_by_ctor
        .values()
        .map(|c| c.class_name.clone())
        .filter(|s| !s.is_empty())
        .collect();

    for fi in range.clone() {
        let fid = FuncId::new(fi as u32);
        let Some(fd) = module.func(fid) else { continue };
        let fname = sym_str(module, fd.name);
        if let Some((cls_part, meth_part)) = split_method_convention_name(fname) {
            let cname = clean_arkts_class_name(cls_part);
            if !cname.is_empty() && !known_class_names.contains(&cname) {
                let entry = named_cands.entry(cname.clone()).or_default();
                entry.class_name = cname;
                if meth_part == "constructor"
                    || meth_part == "<ctor>"
                    || fd.kind == FunctionKind::Constructor
                {
                    entry.ctor.get_or_insert(fid);
                } else if fd.dialect == Dialect::StaticArkTS
                    && fd.modifiers.contains(Modifiers::STATIC)
                {
                    if meth_part == "getName" {
                        for ret_s in extract_const_return_strings(module, fid) {
                            if !ret_s.is_empty() {
                                entry.explicit_names.insert(ret_s);
                            }
                        }
                    }
                } else if is_user_method_name(meth_part) {
                    push_method(&mut entry.methods, meth_part, fid);
                }
            }
        }
    }

    for cls in &module.classes {
        if cls.role != ClassRole::Normal {
            continue;
        }
        let cname = clean_arkts_class_name(sym_str(module, cls.name));
        if cname.is_empty()
            || cname == "_GLOBAL"
            || known_class_names.contains(&cname)
            || !cls.methods.iter().any(|f| range.contains(&f.index()))
        {
            continue;
        }
        let super_is_tb = cls.super_class.is_some_and(|scid| {
            module.class(scid).is_some_and(|sc| {
                is_turbo_base_leaf(&clean_arkts_class_name(sym_str(module, sc.name)))
            })
        });
        if !super_is_tb && !cname.ends_with("TurboModule") {
            continue;
        }
        let entry = named_cands.entry(cname.clone()).or_default();
        entry.class_name = cname;
        entry.extends_turbo_base |= super_is_tb;
        for &mfid in &cls.methods {
            if !range.contains(&mfid.index()) {
                continue;
            }
            let Some(mfd) = module.func(mfid) else {
                continue;
            };
            let mleaf = sym_str(module, mfd.name);
            let short = mleaf.rsplit(['#', '.']).next().unwrap_or(mleaf);
            if mfd.kind == FunctionKind::Constructor || matches!(short, "<ctor>" | "constructor") {
                entry.ctor.get_or_insert(mfid);
            } else if mfd.modifiers.contains(Modifiers::STATIC) {
                if short == "getName" {
                    for ret_s in extract_const_return_strings(module, mfid) {
                        if !ret_s.is_empty() {
                            entry.explicit_names.insert(ret_s);
                        }
                    }
                }
            } else if is_user_method_name(short) {
                push_method(&mut entry.methods, short, mfid);
            }
        }
    }

    // Pass 2: Factory (`createTurboModule` / `getTurboModule` / `createTurboModulesFactory`)
    // instantiation + string comparison, plus `emitDeviceEvent` & `callRNFunction`.
    let mut device_event_emits = Vec::new();
    let mut rn_function_calls = Vec::new();

    for fi in range {
        let fid = FuncId::new(fi as u32);
        let Some(fd) = module.func(fid) else { continue };
        let fn_leaf = sym_str(module, fd.name);
        let is_factory = is_turbo_factory_name(fn_leaf);
        let (block_idx_map, factory_cmp_strings) = if is_factory {
            let bmap: HashMap<BlockId, usize> = fd
                .blocks
                .iter()
                .copied()
                .enumerate()
                .map(|(i, b)| (b, i))
                .collect();
            let cmps = collect_factory_cmp_strings(module, fd, &bmap);
            (bmap, cmps)
        } else {
            (HashMap::new(), BTreeMap::new())
        };

        for (bi, &b) in fd.blocks.iter().enumerate() {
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

                if is_factory && matches!(kind, CallKind::New | CallKind::NewSpread) {
                    if let Some(ctor) = resolve_ctor_callee(
                        module,
                        &links,
                        fid,
                        *callee,
                        &val_to_ctor,
                        &slot_to_ctor,
                        &global_to_ctor,
                    ) && let Some(cand) = cands_by_ctor.get_mut(&ctor)
                    {
                        cand.instantiated_in_factory = true;
                        for name_s in associated_factory_names(
                            module,
                            fd,
                            bi,
                            &block_idx_map,
                            &factory_cmp_strings,
                        ) {
                            cand.explicit_names.insert(name_s);
                        }
                    } else if let Some(gname) = global_callee_name(module, *callee)
                        && let Some(cand) = named_cands.get_mut(&gname)
                    {
                        cand.instantiated_in_factory = true;
                        for name_s in associated_factory_names(
                            module,
                            fd,
                            bi,
                            &block_idx_map,
                            &factory_cmp_strings,
                        ) {
                            cand.explicit_names.insert(name_s);
                        }
                    }
                }

                if matches!(kind, CallKind::Direct | CallKind::Dynamic)
                    && let Some(mleaf) = prop_call_leaf(module, *callee)
                {
                    match mleaf {
                        "emitDeviceEvent" => {
                            if let (Some(&ev_v), Some(&payload)) = (args.first(), args.get(1)) {
                                device_event_emits.push(ArkTsDeviceEventEmit {
                                    func: fid,
                                    block: b,
                                    inst: iid,
                                    event_name: const_string_of(module, ev_v),
                                    payload,
                                });
                            }
                        }
                        "callRNFunction" => {
                            if let (Some(&mod_v), Some(&fn_v)) = (args.first(), args.get(1)) {
                                rn_function_calls.push(ArkTsRnFunctionCall {
                                    func: fid,
                                    block: b,
                                    inst: iid,
                                    rn_module: const_string_of(module, mod_v),
                                    rn_func: const_string_of(module, fn_v),
                                    args_val: args.get(2).copied(),
                                });
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    let mut turbo_modules = Vec::new();
    for cand in cands_by_ctor.into_values().chain(named_cands.into_values()) {
        if let Some(tm) = finalize_turbo_module(module, cand) {
            turbo_modules.push(tm);
        }
    }

    ArkTsBridgeSurface {
        turbo_modules,
        device_event_emits,
        rn_function_calls,
    }
}

fn finalize_turbo_module(module: &Module, mut cand: RawClassCand) -> Option<ArkTsTurboModule> {
    let is_factory_class = cand.class_name.ends_with("TurboModulesFactory")
        || cand.class_name.ends_with("TurboModuleFactory");
    if is_factory_class {
        let has_non_factory_method = cand.methods.keys().any(|m| {
            !matches!(
                m.as_str(),
                "createTurboModule" | "getTurboModule" | "hasTurboModule"
            )
        });
        if !cand.extends_turbo_base || !has_non_factory_method {
            return None;
        }
    }

    let is_tb_suffix = cand.class_name.ends_with("TurboModule");
    let qualifies = cand.extends_turbo_base || is_tb_suffix || cand.instantiated_in_factory;
    if !qualifies {
        return None;
    }

    if let Some(get_name_fids) = cand.methods.get("getName") {
        for &gfid in get_name_fids {
            for ret_s in extract_const_return_strings(module, gfid) {
                if !ret_s.is_empty() {
                    cand.explicit_names.insert(ret_s);
                }
            }
        }
    }

    let mut names: BTreeSet<String> = cand.explicit_names;
    if !cand.class_name.is_empty() {
        names.insert(cand.class_name.clone());
        if let Some(stem) = cand.class_name.strip_suffix("TurboModule") {
            if !stem.is_empty() {
                names.insert(stem.to_owned());
            }
        } else if (cand.extends_turbo_base || cand.instantiated_in_factory)
            && let Some(stem) = cand.class_name.strip_suffix("Module")
            && !stem.is_empty()
        {
            names.insert(stem.to_owned());
        }
    }
    if names.is_empty() {
        return None;
    }

    Some(ArkTsTurboModule {
        class_name: cand.class_name,
        registered_names: names.into_iter().collect(),
        ctor: cand.ctor,
        methods: cand.methods,
    })
}

fn collect_member_buffer(
    module: &Module,
    members: ConstId,
    member_attrs: &[MemberAttrs],
    methods: &mut BTreeMap<String, Vec<FuncId>>,
    explicit_names: &mut BTreeSet<String>,
) {
    let Some(Const::ArrayLiteral(items)) = module.consts.get(members) else {
        return;
    };
    let trailing_non_static = items.last().and_then(|&cid| match module.consts.get(cid) {
        Some(Const::Int32(n)) => Some(*n as usize),
        Some(Const::Int8(n)) => Some(usize::from(*n)),
        _ => None,
    });
    let mut pending_name: Option<String> = None;
    let mut pair_idx = 0usize;
    for (idx, &item_cid) in items.iter().enumerate() {
        if trailing_non_static.is_some() && idx + 1 == items.len() {
            break;
        }
        match module.consts.get(item_cid) {
            Some(Const::String(s)) => {
                let text = sym_str(module, *s);
                if pending_name.as_deref() == Some("NAME") {
                    if !text.is_empty() {
                        explicit_names.insert(text.to_owned());
                    }
                    pending_name = None;
                    pair_idx += 1;
                } else {
                    pending_name = Some(text.to_owned());
                }
            }
            Some(Const::MethodRef { func, .. }) => {
                if let Some(mname) = pending_name.take() {
                    let is_static = member_attrs
                        .get(pair_idx)
                        .map(|a| a.is_static)
                        .or_else(|| trailing_non_static.map(|ns| pair_idx >= ns))
                        .unwrap_or(false)
                        || module.func(*func).is_some_and(|fd| {
                            fd.dialect == Dialect::StaticArkTS
                                && fd.modifiers.contains(Modifiers::STATIC)
                        });
                    if is_static {
                        if mname == "getName" {
                            for ret_s in extract_const_return_strings(module, *func) {
                                if !ret_s.is_empty() {
                                    explicit_names.insert(ret_s);
                                }
                            }
                        }
                    } else if is_user_method_name(&mname) {
                        push_method(methods, &mname, *func);
                    }
                    pair_idx += 1;
                }
            }
            Some(Const::MethodAffiliate(_)) => {}
            Some(_) if pending_name.is_some() => {
                pending_name = None;
                pair_idx += 1;
            }
            _ => {}
        }
    }
}

fn extract_const_return_strings(module: &Module, fid: FuncId) -> Vec<String> {
    let mut out = Vec::new();
    let Some(fd) = module.func(fid) else {
        return out;
    };
    for &b in &fd.blocks {
        let Some(bb) = module.block(b) else { continue };
        for &iid in &bb.insts {
            if let Some(Op::Return { value: Some(v) }) = module.inst(iid).map(|i| &i.op)
                && let Some(s) = const_string_of(module, *v)
            {
                out.push(s);
            }
        }
    }
    out
}

fn heritage_is_turbo_base(
    module: &Module,
    links: &ModuleLinkTable,
    in_func: FuncId,
    mut cur: ValueId,
) -> bool {
    let mut visited = BTreeSet::new();
    while visited.insert(cur) {
        let root = peel_movs(module, cur);
        let Some(ValueDef::Inst(iid)) = module.value(root).map(|v| v.def) else {
            return false;
        };
        let Some(inst) = module.inst(iid) else {
            return false;
        };
        match &inst.op {
            Op::TryGetGlobal { name, .. } => return is_turbo_base_leaf(sym_str(module, *name)),
            Op::LoadProp { object, name } => {
                if is_turbo_base_leaf(sym_str(module, *name)) {
                    return true;
                }
                cur = *object;
            }
            Op::LoadModuleVar { index, kind } if !kind.is_local() => {
                let Some(cid) = links.func_class(in_func) else {
                    return false;
                };
                let Some(target) = links.external_load(cid, *index) else {
                    return false;
                };
                return target.external_imports.iter().any(|&(spec, imp)| {
                    is_turbo_base_leaf(sym_str(module, imp))
                        || sym_str(module, spec)
                            .rsplit(['/', '.', ':'])
                            .next()
                            .is_some_and(is_turbo_base_leaf)
                });
            }
            _ => return false,
        }
    }
    false
}

fn resolve_ctor_callee(
    module: &Module,
    links: &ModuleLinkTable,
    caller: FuncId,
    callee: ValueId,
    val_to_ctor: &BTreeMap<ValueId, FuncId>,
    slot_to_ctor: &BTreeMap<(ClassId, u32), FuncId>,
    global_to_ctor: &BTreeMap<String, FuncId>,
) -> Option<FuncId> {
    let root = peel_movs(module, callee);
    if let Some(&ctor) = val_to_ctor.get(&root) {
        return Some(ctor);
    }
    let ValueDef::Inst(iid) = module.value(root)?.def else {
        return None;
    };
    match &module.inst(iid)?.op {
        Op::TryGetGlobal { name, .. } => global_to_ctor.get(sym_str(module, *name)).copied(),
        Op::LoadModuleVar { index, kind } => {
            let cid = links.func_class(caller)?;
            if kind.is_local() {
                slot_to_ctor.get(&(cid, *index)).copied()
            } else {
                let target = links.external_load(cid, *index)?;
                for &sr in &target.slots {
                    if let Some(&ctor) = slot_to_ctor.get(&(sr.class_id, sr.slot)) {
                        return Some(ctor);
                    }
                    for &(_, sv) in links.stored_values(sr) {
                        if let Some(&ctor) = val_to_ctor.get(&peel_movs(module, sv)) {
                            return Some(ctor);
                        }
                    }
                }
                None
            }
        }
        _ => None,
    }
}

fn collect_factory_cmp_strings(
    module: &Module,
    fd: &erek_ir::FunctionData,
    block_idx_map: &HashMap<BlockId, usize>,
) -> BTreeMap<usize, Vec<String>> {
    let mut map: BTreeMap<usize, Vec<String>> = BTreeMap::new();
    for (bi, &b) in fd.blocks.iter().enumerate() {
        let Some(bb) = module.block(b) else { continue };
        for &iid in &bb.insts {
            let Some(inst) = module.inst(iid) else {
                continue;
            };
            match &inst.op {
                Op::Compare {
                    op: CmpOp::StrictEq | CmpOp::Eq,
                    lhs,
                    rhs,
                } => {
                    if let Some(s) =
                        const_string_of(module, *lhs).or_else(|| const_string_of(module, *rhs))
                        && !s.is_empty()
                    {
                        map.entry(bi).or_default().push(s);
                    }
                }
                Op::Switch(sw) => {
                    for &(cid, target_b) in &sw.cases {
                        if let Some(Const::String(sym)) = module.consts.get(cid)
                            && let Some(&tbi) = block_idx_map.get(&target_b)
                        {
                            let s = sym_str(module, *sym);
                            if !s.is_empty() {
                                map.entry(tbi).or_default().push(s.to_owned());
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
    map
}

fn associated_factory_names(
    module: &Module,
    fd: &erek_ir::FunctionData,
    block_idx: usize,
    block_idx_map: &HashMap<BlockId, usize>,
    cmp_by_block: &BTreeMap<usize, Vec<String>>,
) -> Vec<String> {
    let mut out = Vec::new();
    if let Some(local) = cmp_by_block.get(&block_idx) {
        out.extend(local.iter().cloned());
    }
    if let Some(&b) = fd.blocks.get(block_idx)
        && let Some(bb) = module.block(b)
    {
        for pred in &bb.preds {
            if let Some(&pbi) = block_idx_map.get(&pred.from)
                && let Some(ps) = cmp_by_block.get(&pbi)
                && let Some(pbb) = module.block(pred.from)
                && matches!(
                    pbb.insts.last().and_then(|&ti| module.inst(ti)).map(|i| &i.op),
                    Some(Op::CondBranch { true_dest, .. }) if *true_dest == b
                )
            {
                out.extend(ps.iter().cloned());
            }
        }
    }
    out
}

fn global_callee_name(module: &Module, callee: ValueId) -> Option<String> {
    let root = peel_movs(module, callee);
    let ValueDef::Inst(iid) = module.value(root)?.def else {
        return None;
    };
    match &module.inst(iid)?.op {
        Op::TryGetGlobal { name, .. } => Some(sym_str(module, *name).to_owned()),
        _ => None,
    }
}

fn prop_call_leaf(module: &Module, callee: ValueId) -> Option<&str> {
    let root = peel_movs(module, callee);
    let ValueDef::Inst(iid) = module.value(root)?.def else {
        return None;
    };
    match &module.inst(iid)?.op {
        Op::LoadProp { name, .. } => Some(sym_str(module, *name)),
        _ => None,
    }
}

fn clean_arkts_class_name(raw: &str) -> String {
    let s = raw
        .strip_prefix('L')
        .and_then(|x| x.strip_suffix(';'))
        .unwrap_or(raw);
    let tail = s.rsplit(['#', '/', '.']).next().unwrap_or(s);
    let tail = tail.strip_prefix('=').unwrap_or(tail);
    tail.trim().to_owned()
}

fn split_method_convention_name(raw: &str) -> Option<(&str, &str)> {
    if let Some((lhs, rhs)) = raw.rsplit_once('#')
        && !lhs.is_empty()
        && !rhs.is_empty()
        && !rhs.starts_with("~@")
    {
        return Some((lhs, rhs));
    }
    if let Some((lhs, rhs)) = raw.rsplit_once(".prototype.")
        && !lhs.is_empty()
        && !rhs.is_empty()
    {
        return Some((lhs, rhs));
    }
    None
}

fn is_turbo_base_leaf(name: &str) -> bool {
    let leaf = name.rsplit(['.', '/']).next().unwrap_or(name);
    TURBO_BASES.contains(&leaf)
}

fn is_turbo_factory_name(raw: &str) -> bool {
    let leaf = raw.rsplit(['#', '.', '/']).next().unwrap_or(raw);
    matches!(
        leaf,
        "createTurboModule" | "getTurboModule" | "createTurboModulesFactory"
    )
}

fn is_user_method_name(name: &str) -> bool {
    !name.is_empty()
        && name != "constructor"
        && name != "<ctor>"
        && name != "<cctor>"
        && !name.starts_with("#~@")
}

fn push_method(map: &mut BTreeMap<String, Vec<FuncId>>, name: &str, fid: FuncId) {
    let list = map.entry(name.to_owned()).or_default();
    if !list.contains(&fid) {
        list.push(fid);
    }
}
