//! Iterative `_$$_REQUIRE` / `_$$_IMPORT_DEFAULT` / `_$$_IMPORT_ALL` / `__r`
//! and Babel interop (`_interopRequireDefault` / `_interopRequireWildcard` /
//! `importDefault` / `importAll`) rewriting and constant/closure extraction
//! helpers for [`super::recover_metro_modules`].

use std::collections::{BTreeMap, BTreeSet};

use erek_analysis::dataflow::peel_movs;
use erek_ir::consts::Const;
use erek_ir::frame::FrameSlots;
use erek_ir::function::{FunctionData, Inst, Value, ValueDef};
use erek_ir::id::{ClassId, ConstId, FuncId, InstId, Sym, ValueId};
use erek_ir::module::{ImportDecl, Module, ModuleRecordKind};
use erek_ir::op::{CallKind, EnvBase, LexEnvKind, Op};
use erek_ir::ty::Ty;

/// Maximum bounded loop iterations when peeling nested 1-arg Babel/Metro interop calls.
const MAX_INTEROP_PEEL_STEPS: usize = 8;

/// Category of a 1-arg Babel / Metro module-interop wrapper helper.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum InteropWrapperKind {
    /// Default-export interop wrapper (`_interopRequireDefault`, `importDefault`).
    Default,
    /// Namespace/wildcard interop wrapper (`_interopRequireWildcard`, `importAll`).
    Wildcard,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MetroRole {
    GlobalObj,
    RequireFn,
    ImportDefaultFn,
    ImportAllFn,
    InteropDefaultFn,
    InteropWildcardFn,
    DepMap,
    DepTarget(u32),
    RewrittenRequire,
}

impl InteropWrapperKind {
    const fn into_metro_role(self) -> MetroRole {
        match self {
            Self::Default => MetroRole::InteropDefaultFn,
            Self::Wildcard => MetroRole::InteropWildcardFn,
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum RewriteAction {
    Require(u32),
    ForwardValue(ValueId),
}

pub(super) fn rewrite_factory_requires(
    module: &mut Module,
    factory_fid: FuncId,
    subtree_fids: &[FuncId],
    dep_map: &BTreeMap<u32, u32>,
    interop_modules: &BTreeMap<u32, InteropWrapperKind>,
) -> usize {
    let subtree_set: BTreeSet<FuncId> = subtree_fids.iter().copied().collect();
    let mut env_slot_roles: BTreeMap<(u32, u16), MetroRole> = BTreeMap::new();
    let mut named_capture_roles: BTreeMap<(FuncId, Sym), MetroRole> = BTreeMap::new();
    let mut rewrites: Vec<(InstId, RewriteAction)> = Vec::new();
    let mut visited_funcs: BTreeSet<FuncId> = BTreeSet::new();
    let mut work: Vec<(FuncId, Vec<u32>)> = vec![(factory_fid, Vec::new())];

    while let Some((fid, parent_chain)) = work.pop() {
        if !subtree_set.contains(&fid) || !visited_funcs.insert(fid) {
            continue;
        }
        let Some(fd) = module.func(fid) else {
            continue;
        };

        let mut roles: BTreeMap<ValueId, MetroRole> = BTreeMap::new();
        if fid == factory_fid {
            let h = FrameSlots::of(module, fd).formal_offset();
            if let Some(&v) = fd.params.get(h) {
                roles.insert(v, MetroRole::GlobalObj);
            }
            if let Some(&v) = fd.params.get(h + 1) {
                roles.insert(v, MetroRole::RequireFn);
            }
            if let Some(&v) = fd.params.get(h + 2) {
                roles.insert(v, MetroRole::ImportDefaultFn);
            }
            if let Some(&v) = fd.params.get(h + 3) {
                roles.insert(v, MetroRole::ImportAllFn);
            }
            if let Some(&v) = fd.params.get(h + 6) {
                roles.insert(v, MetroRole::DepMap);
            }
        }

        let mut current_chain = parent_chain.clone();
        let base_len = current_chain.len();
        let mut val_chains: BTreeMap<ValueId, Vec<u32>> = BTreeMap::new();
        let mut child_jobs: Vec<(FuncId, Vec<u32>)> = Vec::new();

        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::Mov { src } => {
                        if let Some(res) = inst.result {
                            if let Some(&r) = roles.get(src) {
                                roles.insert(res, r);
                            }
                            if let Some(ch) = val_chains.get(src).cloned() {
                                val_chains.insert(res, ch);
                            }
                        }
                    }
                    Op::Phi { entries } => {
                        if let Some(res) = inst.result {
                            let mut meet: Option<Vec<u32>> = None;
                            for (_, incoming) in entries {
                                let pinc = peel_movs(module, *incoming);
                                if let Some(ch) =
                                    val_chains.get(incoming).or_else(|| val_chains.get(&pinc))
                                {
                                    meet = Some(match meet {
                                        None => ch.clone(),
                                        Some(prev) => {
                                            let n = prev
                                                .iter()
                                                .zip(ch.iter())
                                                .take_while(|(a, b)| a == b)
                                                .count();
                                            prev[..n].to_vec()
                                        }
                                    });
                                }
                            }
                            if let Some(ch) = meet {
                                val_chains.insert(res, ch);
                            }
                        }
                    }
                    Op::LoadGlobalObject => {
                        if let Some(res) = inst.result {
                            roles.insert(res, MetroRole::GlobalObj);
                        }
                    }
                    Op::TryGetGlobal { name, .. } => {
                        if let Some(res) = inst.result {
                            let gname = sym_str(module, *name);
                            match gname {
                                "global" | "globalThis" | "window" => {
                                    roles.insert(res, MetroRole::GlobalObj);
                                }
                                "_$$_REQUIRE" => {
                                    roles.insert(res, MetroRole::RequireFn);
                                }
                                "_$$_IMPORT_DEFAULT" | "metroImportDefault" => {
                                    roles.insert(res, MetroRole::ImportDefaultFn);
                                }
                                "_$$_IMPORT_ALL" | "metroImportAll" => {
                                    roles.insert(res, MetroRole::ImportAllFn);
                                }
                                _ => {
                                    if let Some(ik) = classify_interop_wrapper_name(gname) {
                                        roles.insert(res, ik.into_metro_role());
                                    } else if let Some(&cap_role) =
                                        named_capture_roles.get(&(fid, *name))
                                    {
                                        roles.insert(res, cap_role);
                                    }
                                }
                            }
                        }
                    }
                    Op::NewLexEnv { parent, .. } | Op::NewLexEnvWithName { parent, .. } => {
                        let mut next_chain =
                            resolve_env_chain(module, *parent, &current_chain, &val_chains);
                        next_chain.push(iid.raw());
                        if matches!(parent, EnvBase::Current) {
                            current_chain.clone_from(&next_chain);
                        }
                        if let Some(res) = inst.result {
                            val_chains.insert(res, next_chain);
                        }
                    }
                    Op::PopLexEnv => {
                        if current_chain.len() > base_len {
                            current_chain.pop();
                        }
                    }
                    Op::GetEnv { env, level } => {
                        if let Some(res) = inst.result {
                            let ch = resolve_env_chain(module, *env, &current_chain, &val_chains);
                            let keep = ch.len().saturating_sub(*level as usize);
                            val_chains.insert(res, ch[..keep].to_vec());
                        }
                    }
                    Op::PutLexVar {
                        env,
                        level,
                        slot,
                        value,
                        kind,
                    } if *kind != LexEnvKind::Patch => {
                        let pv = peel_movs(module, *value);
                        let role_opt = roles.get(value).or_else(|| roles.get(&pv)).copied();
                        if let Some(role) = role_opt
                            && let Some(eid) =
                                target_env_id(module, *env, *level, &current_chain, &val_chains)
                        {
                            env_slot_roles.insert((eid, *slot), role);
                        }
                    }
                    Op::GetLexVar {
                        env,
                        level,
                        slot,
                        kind,
                    } if *kind != LexEnvKind::Patch => {
                        if let Some(res) = inst.result
                            && let Some(eid) =
                                target_env_id(module, *env, *level, &current_chain, &val_chains)
                            && let Some(&role) = env_slot_roles.get(&(eid, *slot))
                        {
                            roles.insert(res, role);
                        }
                    }
                    Op::LoadPropIdx { object, index } | Op::LoadPropDyn { object, key: index } => {
                        let po = peel_movs(module, *object);
                        let obj_role = roles.get(object).or_else(|| roles.get(&po)).copied();
                        if obj_role == Some(MetroRole::DepMap)
                            && let Some(slot) = const_u32_from_val(module, *index)
                            && let Some(&target_id) = dep_map.get(&slot)
                            && let Some(res) = inst.result
                        {
                            roles.insert(res, MetroRole::DepTarget(target_id));
                        } else if let Some(res) = inst.result
                            && let Some(prop) = const_string_sym_str(module, *index)
                            && let Some(p_role) = prop_interop_role(obj_role, prop)
                        {
                            roles.insert(res, p_role);
                        }
                    }
                    Op::LoadProp { object, name } => {
                        let po = peel_movs(module, *object);
                        let obj_role = roles.get(object).or_else(|| roles.get(&po)).copied();
                        let prop = sym_str(module, *name);
                        if obj_role == Some(MetroRole::DepMap)
                            && let Ok(slot) = prop.parse::<u32>()
                            && let Some(&target_id) = dep_map.get(&slot)
                            && let Some(res) = inst.result
                        {
                            roles.insert(res, MetroRole::DepTarget(target_id));
                        } else if let Some(res) = inst.result
                            && let Some(p_role) = prop_interop_role(obj_role, prop)
                        {
                            roles.insert(res, p_role);
                        }
                    }
                    Op::LoadConst(cid) => {
                        if let Some(res) = inst.result
                            && let Some(Const::MethodRef { func, .. }) = module.consts.get(*cid)
                            && let Some(ik) = func_interop_kind(module, *func)
                        {
                            roles.insert(res, ik.into_metro_role());
                        }
                    }
                    Op::AllocClosure { func } => {
                        let pf = peel_movs(module, *func);
                        if let Some(res) = inst.result
                            && let Some(&r) = roles.get(func).or_else(|| roles.get(&pf))
                        {
                            roles.insert(res, r);
                        }
                    }
                    Op::DefineFunc {
                        body,
                        env,
                        captures,
                        ..
                    } => {
                        if let Some(res) = inst.result
                            && let Some(ik) = func_interop_kind(module, *body)
                        {
                            roles.insert(res, ik.into_metro_role());
                        }
                        for &(cap_sym, cap_val) in captures {
                            let pcv = peel_movs(module, cap_val);
                            if let Some(&r) = roles.get(&cap_val).or_else(|| roles.get(&pcv)) {
                                named_capture_roles.insert((*body, cap_sym), r);
                            }
                        }
                        let ch = resolve_env_chain(module, *env, &current_chain, &val_chains);
                        child_jobs.push((*body, ch));
                    }
                    Op::Call {
                        callee,
                        args,
                        kind: CallKind::Direct | CallKind::Dynamic,
                        ..
                    } if !args.is_empty() => {
                        let pc = peel_movs(module, *callee);
                        let c_role = roles
                            .get(callee)
                            .or_else(|| roles.get(&pc))
                            .copied()
                            .or_else(|| {
                                (args.len() == 1)
                                    .then(|| {
                                        classify_interop_callee_in_class(
                                            module,
                                            Some(fd.class_id),
                                            *callee,
                                        )
                                        .map(InteropWrapperKind::into_metro_role)
                                    })
                                    .flatten()
                            });
                        let arg0 = args[0];
                        let pa0 = peel_movs(module, arg0);
                        let arg_role = roles.get(&arg0).or_else(|| roles.get(&pa0)).copied();
                        match c_role {
                            Some(
                                MetroRole::RequireFn
                                | MetroRole::ImportDefaultFn
                                | MetroRole::ImportAllFn,
                            ) => {
                                let resolved_id = match arg_role {
                                    Some(MetroRole::DepTarget(tid)) => Some(tid),
                                    _ => const_u32_from_val(module, arg0),
                                };
                                if let Some(target_id) = resolved_id {
                                    rewrites.push((iid, RewriteAction::Require(target_id)));
                                    if let Some(res) = inst.result {
                                        let next_role =
                                            if matches!(c_role, Some(MetroRole::RequireFn))
                                                && let Some(&ik) = interop_modules.get(&target_id)
                                            {
                                                ik.into_metro_role()
                                            } else {
                                                MetroRole::RewrittenRequire
                                            };
                                        roles.insert(res, next_role);
                                    }
                                } else if args.len() == 1
                                    && matches!(
                                        c_role,
                                        Some(MetroRole::ImportDefaultFn | MetroRole::ImportAllFn)
                                    )
                                    && arg_role == Some(MetroRole::RewrittenRequire)
                                    && let Some(res) = inst.result
                                {
                                    rewrites.push((iid, RewriteAction::ForwardValue(arg0)));
                                    roles.insert(res, MetroRole::RewrittenRequire);
                                }
                            }
                            Some(MetroRole::InteropDefaultFn | MetroRole::InteropWildcardFn)
                                if args.len() == 1 =>
                            {
                                if let Some(MetroRole::DepTarget(target_id)) = arg_role {
                                    rewrites.push((iid, RewriteAction::Require(target_id)));
                                    if let Some(res) = inst.result {
                                        roles.insert(res, MetroRole::RewrittenRequire);
                                    }
                                } else if arg_role == Some(MetroRole::RewrittenRequire)
                                    && let Some(res) = inst.result
                                {
                                    rewrites.push((iid, RewriteAction::ForwardValue(arg0)));
                                    roles.insert(res, MetroRole::RewrittenRequire);
                                }
                            }
                            _ => {}
                        }
                    }
                    _ => {}
                }
            }
        }

        for job in child_jobs.into_iter().rev() {
            if !visited_funcs.contains(&job.0) {
                work.push(job);
            }
        }
    }

    let mut rewritten = 0usize;
    for (iid, action) in rewrites {
        match action {
            RewriteAction::Require(target_id) => {
                let spec_val = alloc_const_u32_value(module, target_id);
                if let Some(inst) = module.inst_mut(iid) {
                    inst.op = Op::RequireModule {
                        specifier: spec_val,
                    };
                    rewritten += 1;
                }
            }
            RewriteAction::ForwardValue(src) => {
                if let Some(inst) = module.inst_mut(iid)
                    && inst.result.is_some()
                {
                    inst.op = Op::Mov { src };
                }
            }
        }
    }
    rewritten
}

pub(super) fn rewrite_global_r_calls(module: &mut Module) -> usize {
    let mut sites: Vec<(InstId, u32)> = Vec::new();
    for fd in &module.functions {
        if fd.is_external || fd.blocks.is_empty() {
            continue;
        }
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(Inst {
                    op:
                        Op::Call {
                            callee,
                            args,
                            kind: CallKind::Direct | CallKind::Dynamic,
                            ..
                        },
                    ..
                }) = module.inst(iid)
                else {
                    continue;
                };
                if args.is_empty() || !is_global_named_callee(module, fd, *callee, "__r") {
                    continue;
                }
                if let Some(target_id) = const_u32_from_val(module, args[0]) {
                    sites.push((iid, target_id));
                }
            }
        }
    }
    let count = sites.len();
    for (iid, target_id) in sites {
        let spec_val = alloc_const_u32_value(module, target_id);
        if let Some(inst) = module.inst_mut(iid) {
            inst.op = Op::RequireModule {
                specifier: spec_val,
            };
        }
    }
    count
}

fn alloc_const_u32_value(module: &mut Module, id: u32) -> ValueId {
    let cid = module.consts.intern(Const::Int32(id));
    let vid = ValueId::new(module.values.len() as u32);
    module.values.push(Value {
        def: ValueDef::Const(cid),
        ty: Ty::Any,
    });
    vid
}

fn resolve_env_chain(
    module: &Module,
    env: EnvBase,
    current_chain: &[u32],
    val_chains: &BTreeMap<ValueId, Vec<u32>>,
) -> Vec<u32> {
    match env {
        EnvBase::Current => current_chain.to_vec(),
        EnvBase::Value(v) => {
            let pv = peel_movs(module, v);
            val_chains
                .get(&v)
                .or_else(|| val_chains.get(&pv))
                .cloned()
                .unwrap_or_default()
        }
    }
}

fn target_env_id(
    module: &Module,
    env: EnvBase,
    level: u16,
    current_chain: &[u32],
    val_chains: &BTreeMap<ValueId, Vec<u32>>,
) -> Option<u32> {
    let ch = match env {
        EnvBase::Current => current_chain,
        EnvBase::Value(v) => {
            let pv = peel_movs(module, v);
            val_chains
                .get(&v)
                .or_else(|| val_chains.get(&pv))?
                .as_slice()
        }
    };
    let idx = ch.len().checked_sub(1 + level as usize)?;
    ch.get(idx).copied()
}

pub(crate) fn is_global_named_callee(
    module: &Module,
    fd: &FunctionData,
    callee: ValueId,
    want: &str,
) -> bool {
    let root = peel_movs(module, callee);
    let Some(ValueDef::Inst(iid)) = module.value(root).map(|v| v.def) else {
        return false;
    };
    match module.inst(iid).map(|i| &i.op) {
        Some(Op::TryGetGlobal { name, .. }) => sym_str(module, *name) == want,
        Some(Op::LoadProp { object, name }) => {
            sym_str(module, *name) == want && is_global_like_obj(module, fd, *object)
        }
        Some(Op::LoadPropDyn { object, key }) => {
            const_string_from_val(module, *key).as_deref() == Some(want)
                && is_global_like_obj(module, fd, *object)
        }
        _ => false,
    }
}

fn is_global_like_obj(module: &Module, fd: &FunctionData, val: ValueId) -> bool {
    let root = peel_movs(module, val);
    match module.value(root).map(|v| v.def) {
        Some(ValueDef::Param(slot)) => {
            let h = FrameSlots::of(module, fd).formal_offset();
            (slot as usize) == h
        }
        Some(ValueDef::Inst(iid)) => match module.inst(iid).map(|i| &i.op) {
            Some(Op::LoadGlobalObject) => true,
            Some(Op::TryGetGlobal { name, .. }) => {
                matches!(sym_str(module, *name), "global" | "globalThis" | "window")
            }
            _ => false,
        },
        _ => false,
    }
}

pub(crate) fn peel_closure_func(module: &Module, mut v: ValueId) -> Option<FuncId> {
    let mut visited = BTreeSet::new();
    while visited.insert(v) {
        match module.value(v)?.def {
            ValueDef::Const(cid) => {
                return match module.consts.get(cid) {
                    Some(Const::MethodRef { func, .. }) => Some(*func),
                    _ => None,
                };
            }
            ValueDef::Inst(iid) => match &module.inst(iid)?.op {
                Op::Mov { src }
                | Op::AllocClosure { func: src }
                | Op::CreateGenerator { func: src }
                | Op::CreateAsyncGenerator { func: src }
                | Op::DefineMethod { func: src, .. } => {
                    v = *src;
                }
                Op::DefineFunc { body, .. } => return Some(*body),
                Op::LoadConst(cid) => {
                    return match module.consts.get(*cid) {
                        Some(Const::MethodRef { func, .. }) => Some(*func),
                        _ => None,
                    };
                }
                _ => return None,
            },
            ValueDef::Param(_) | ValueDef::ExceptionParam(_) => return None,
        }
    }
    None
}

pub(crate) fn const_u32_from_val(module: &Module, val: ValueId) -> Option<u32> {
    let root = peel_movs(module, val);
    match module.value(root)?.def {
        ValueDef::Const(cid) => const_u32_from_const(module, cid),
        ValueDef::Inst(iid) => match &module.inst(iid)?.op {
            Op::LoadConst(cid) => const_u32_from_const(module, *cid),
            _ => None,
        },
        ValueDef::Param(_) | ValueDef::ExceptionParam(_) => None,
    }
}

pub(crate) fn const_u32_from_const(module: &Module, cid: ConstId) -> Option<u32> {
    match module.consts.get(cid)? {
        Const::Int32(n) => Some(*n),
        Const::Int8(n) => Some(u32::from(*n)),
        Const::Int64(n) => u32::try_from(*n).ok(),
        Const::UInt64(n) => u32::try_from(*n).ok(),
        Const::Number(bits) => {
            let f = f64::from_bits(*bits);
            if f.is_finite() && f >= 0.0 && f <= f64::from(u32::MAX) && f.fract() == 0.0 {
                Some(f as u32)
            } else {
                None
            }
        }
        Const::Float32(bits) => {
            let f = f32::from_bits(*bits);
            if f.is_finite() && f >= 0.0 && f64::from(f) <= f64::from(u32::MAX) && f.fract() == 0.0
            {
                Some(f as u32)
            } else {
                None
            }
        }
        Const::String(s) => sym_str(module, *s).parse::<u32>().ok(),
        _ => None,
    }
}

pub(super) fn fold_interop_require_calls(module: &mut Module) {
    let mut sites: Vec<(InstId, ValueId)> = Vec::new();
    for fd in &module.functions {
        if fd.is_external || fd.blocks.is_empty() {
            continue;
        }
        let owner_cid = Some(fd.class_id);
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                if inst.result.is_none() {
                    continue;
                }
                if let Op::Call {
                    callee,
                    args,
                    kind: CallKind::Direct | CallKind::Dynamic,
                    ..
                } = &inst.op
                    && args.len() == 1
                    && classify_interop_callee_in_class(module, owner_cid, *callee).is_some()
                    && peels_to_require_module(module, owner_cid, args[0])
                {
                    sites.push((iid, args[0]));
                }
            }
        }
    }
    for (iid, src) in sites {
        if let Some(inst) = module.inst_mut(iid)
            && inst.result.is_some()
        {
            inst.op = Op::Mov { src };
        }
    }
}

fn peels_to_require_module(module: &Module, owner_cid: Option<ClassId>, mut val: ValueId) -> bool {
    for step in 0..=MAX_INTEROP_PEEL_STEPS {
        let root = peel_movs(module, val);
        let Some(ValueDef::Inst(iid)) = module.value(root).map(|v| v.def) else {
            return false;
        };
        match module.inst(iid).map(|i| &i.op) {
            Some(Op::RequireModule { .. }) => return true,
            Some(Op::Call {
                callee,
                args,
                kind: CallKind::Direct | CallKind::Dynamic,
                ..
            }) if step < MAX_INTEROP_PEEL_STEPS
                && args.len() == 1
                && classify_interop_callee_in_class(module, owner_cid, *callee).is_some() =>
            {
                val = args[0];
            }
            _ => return false,
        }
    }
    false
}

fn prop_interop_role(obj_role: Option<MetroRole>, prop: &str) -> Option<MetroRole> {
    if prop == "default" {
        return match obj_role {
            Some(MetroRole::ImportDefaultFn | MetroRole::InteropDefaultFn) => {
                Some(MetroRole::InteropDefaultFn)
            }
            Some(MetroRole::ImportAllFn | MetroRole::InteropWildcardFn) => {
                Some(MetroRole::InteropWildcardFn)
            }
            _ => None,
        };
    }
    classify_interop_wrapper_name(prop).map(InteropWrapperKind::into_metro_role)
}

fn func_interop_kind(module: &Module, fid: FuncId) -> Option<InteropWrapperKind> {
    let fd = module.func(fid)?;
    classify_interop_wrapper_name(sym_str(module, fd.name))
}

pub(crate) fn const_string_sym_str(module: &Module, val: ValueId) -> Option<&str> {
    let root = peel_movs(module, val);
    let cid = match module.value(root)?.def {
        ValueDef::Const(cid) => cid,
        ValueDef::Inst(iid) => match &module.inst(iid)?.op {
            Op::LoadConst(cid) => *cid,
            _ => return None,
        },
        ValueDef::Param(_) | ValueDef::ExceptionParam(_) => return None,
    };
    match module.consts.get(cid)? {
        Const::String(s) => module.sym.resolve(*s),
        _ => None,
    }
}

pub(crate) fn const_string_from_val(module: &Module, val: ValueId) -> Option<String> {
    const_string_sym_str(module, val).map(str::to_owned)
}

#[inline]
pub(crate) fn sym_str(module: &Module, sym: Sym) -> &str {
    module.sym.resolve(sym).unwrap_or("")
}

#[must_use]
pub(crate) fn classify_interop_wrapper_name(raw: &str) -> Option<InteropWrapperKind> {
    let trimmed = crate::specifier::strip_rn_descriptor(raw.trim());
    let base = strip_interop_ext(trimmed);
    let s = base.strip_suffix(".default").unwrap_or(base);
    if s.is_empty() {
        return None;
    }
    if s == "_$$_IMPORT_DEFAULT"
        || s == "interopRequireDefault"
        || s.ends_with("_interopRequireDefault")
        || s.ends_with(".interopRequireDefault")
        || s.ends_with("/interopRequireDefault")
        || s.ends_with("importDefault")
        || s.ends_with("ImportDefault")
    {
        return Some(InteropWrapperKind::Default);
    }
    if s == "_$$_IMPORT_ALL"
        || s == "interopRequireWildcard"
        || s.ends_with("_interopRequireWildcard")
        || s.ends_with(".interopRequireWildcard")
        || s.ends_with("/interopRequireWildcard")
        || s.ends_with("importAll")
        || s.ends_with("ImportAll")
    {
        return Some(InteropWrapperKind::Wildcard);
    }
    None
}

fn strip_interop_ext(path: &str) -> &str {
    for ext in &[".tsx", ".ts", ".jsx", ".mjs", ".cjs", ".js"] {
        if let Some(stem) = path.strip_suffix(ext) {
            return stem;
        }
    }
    path
}

#[must_use]
pub(crate) fn classify_interop_callee_in_class(
    module: &Module,
    owner_cid: Option<ClassId>,
    mut callee: ValueId,
) -> Option<InteropWrapperKind> {
    for _step in 0..MAX_INTEROP_PEEL_STEPS {
        let root = peel_movs(module, callee);
        if let Some(fid) = peel_closure_func(module, root) {
            return func_interop_kind(module, fid);
        }
        let ValueDef::Inst(iid) = module.value(root)?.def else {
            return None;
        };
        match &module.inst(iid)?.op {
            Op::TryGetGlobal { name, .. } => {
                return classify_interop_wrapper_name(sym_str(module, *name));
            }
            Op::LoadProp { object, name } => {
                let prop = sym_str(module, *name);
                if prop == "default" {
                    callee = *object;
                    continue;
                }
                return classify_interop_wrapper_name(prop);
            }
            Op::LoadPropDyn { object, key } => {
                let prop = const_string_sym_str(module, *key)?;
                if prop == "default" {
                    callee = *object;
                    continue;
                }
                return classify_interop_wrapper_name(prop);
            }
            Op::RequireModule { specifier } => {
                let raw = require_specifier_raw_name(module, *specifier)?;
                return classify_interop_wrapper_name(raw);
            }
            Op::LoadModuleVar { index, kind } if !kind.is_local() => {
                return esm_import_interop_kind(module, owner_cid?, *index);
            }
            _ => return None,
        }
    }
    None
}

fn require_specifier_raw_name(module: &Module, specifier: ValueId) -> Option<&str> {
    if let Some(s) = const_string_sym_str(module, specifier)
        && !s.bytes().all(|b| b.is_ascii_digit())
    {
        return Some(s);
    }
    let mid = const_u32_from_val(module, specifier)?;
    let rec = module.module_records.iter().find(|r| {
        matches!(
            r.kind,
            ModuleRecordKind::Metro { module_id }
                | ModuleRecordKind::Cjs {
                    module_id: Some(module_id),
                } if module_id == mid
        )
    })?;
    module.sym.resolve(rec.name)
}

fn esm_import_interop_kind(module: &Module, cid: ClassId, slot: u32) -> Option<InteropWrapperKind> {
    let imports = if let Some(esm) = module.class_es_module(cid) {
        &esm.imports
    } else if cid == ClassId::new(0) {
        &module.imports
    } else {
        return None;
    };
    let mut reg_idx = 0u32;
    for decl in imports {
        if let ImportDecl::Regular {
            local_name,
            import_name,
            module_request,
        } = decl
        {
            if reg_idx == slot {
                return classify_interop_wrapper_name(sym_str(module, *module_request))
                    .or_else(|| classify_interop_wrapper_name(sym_str(module, *import_name)))
                    .or_else(|| classify_interop_wrapper_name(sym_str(module, *local_name)));
            }
            reg_idx += 1;
        }
    }
    None
}

/// Iteratively peel up to [`MAX_INTEROP_PEEL_STEPS`] 1-arg Babel/Metro interop
/// wrapper calls (`_interopRequireDefault`, `_interopRequireWildcard`,
/// `importDefault`, `importAll`), plus `.default` property loads directly on
/// default-interop wrapper results.
#[must_use]
pub(crate) fn peel_interop_wrapper_val(
    module: &Module,
    owner_cid: Option<ClassId>,
    mut val: ValueId,
) -> ValueId {
    for _step in 0..MAX_INTEROP_PEEL_STEPS {
        let root = peel_movs(module, val);
        let Some(ValueDef::Inst(iid)) = module.value(root).map(|v| v.def) else {
            return root;
        };
        match module.inst(iid).map(|i| &i.op) {
            Some(Op::Call {
                callee,
                args,
                kind: CallKind::Direct | CallKind::Dynamic,
                ..
            }) if args.len() == 1
                && classify_interop_callee_in_class(module, owner_cid, *callee).is_some() =>
            {
                val = args[0];
            }
            Some(Op::LoadProp { object, name })
                if sym_str(module, *name) == "default"
                    && is_default_interop_call(module, owner_cid, *object) =>
            {
                val = *object;
            }
            Some(Op::LoadPropDyn { object, key })
                if const_string_sym_str(module, *key) == Some("default")
                    && is_default_interop_call(module, owner_cid, *object) =>
            {
                val = *object;
            }
            _ => return root,
        }
    }
    peel_movs(module, val)
}

fn is_default_interop_call(module: &Module, owner_cid: Option<ClassId>, val: ValueId) -> bool {
    let root = peel_movs(module, val);
    let Some(ValueDef::Inst(iid)) = module.value(root).map(|v| v.def) else {
        return false;
    };
    matches!(
        module.inst(iid).map(|i| &i.op),
        Some(Op::Call {
            callee,
            args,
            kind: CallKind::Direct | CallKind::Dynamic,
            ..
        }) if args.len() == 1
            && classify_interop_callee_in_class(module, owner_cid, *callee)
                == Some(InteropWrapperKind::Default)
    )
}
