//! Engine-neutral whole-module static constant-string carrier and pure-primitive
//! value analysis (`Constants.KEY`, TypeScript `export enum` IIFEs,
//! `#static_initializer`, cross-record `LoadModuleVar`, `GetModuleNamespace`,
//! `DynamicImport`, and `GetLexVar`; `ADR-26` §3).

mod init_cfg;
mod ns_imports;

use std::collections::{HashMap, HashSet};

use erek_ir::{
    BlockId, CallKind, ClassId, Const, ConstId, FuncId, FunctionKind, InstId, LexEnvKind,
    LitMethodKind, Module, Op, Sym, Ty, ValueDef, ValueId,
};

use crate::dataflow::callable::const_string_sym;
use crate::dataflow::heap::peel_movs;
use crate::dataflow::lex_env::StaticLexEnvIndex;
use crate::frame::frame_slots_of;
use crate::module_link::{ModuleLinkTable, ModuleSlotRef};

use self::init_cfg::{
    ClosedIifeDiscovery, InitCfgInfo, compute_non_cyclic_esm_classes, discover_closed_iifes,
};
use self::ns_imports::NsImportIndex;

pub(super) const MAX_MAY_CARRIER_SITES: usize = 4;

/// Static class accessor lookup key `(class_site, is_static, prop)`.
pub type AccessorKey = (InstId, bool, Sym);

/// Static class accessor pair `(getter, setter)`.
pub type AccessorPair = (Option<FuncId>, Option<FuncId>);

type PropInitSitesMap = HashMap<(InstId, Sym), Vec<(FuncId, BlockId, u32)>>;

/// Whether `v` (peeled across `Mov` chains) resolves to `undefined`, `null`, or `hole`.
#[must_use]
pub fn is_nullish_val(module: &Module, v: ValueId) -> bool {
    let pv = peel_movs(module, v);
    let cid = match module.value(pv).map(|val| val.def) {
        Some(ValueDef::Const(c)) => Some(c),
        Some(ValueDef::Inst(iid)) => match module.inst(iid).map(|i| &i.op) {
            Some(Op::LoadConst(c)) => Some(*c),
            _ => None,
        },
        _ => None,
    };
    cid.is_some_and(|c| {
        matches!(
            module.consts.get(c),
            Some(Const::Undefined | Const::Null | Const::LitNull(_) | Const::Hole)
        )
    })
}

/// Peel `Op::Mov` and TDZ `Op::ThrowUndefinedIfHole*` guards with an explicit cycle bound.
#[must_use]
pub fn peel_movs_and_hole_checks(module: &Module, mut cur: ValueId) -> ValueId {
    let mut visited = HashSet::new();
    while visited.len() < 16 && visited.insert(cur) {
        let Some(ValueDef::Inst(iid)) = module.value(cur).map(|v| v.def) else {
            break;
        };
        match module.inst(iid).map(|i| &i.op) {
            Some(
                Op::Mov { src }
                | Op::ThrowUndefinedIfHole { value: src, .. }
                | Op::ThrowUndefinedIfHoleWithName { value: src, .. },
            ) => cur = *src,
            _ => break,
        }
    }
    cur
}

/// Whole-module constant-string carrier resolution table (`ValueId -> Sym`).
#[derive(Clone, Debug, Default)]
pub struct ConstStringAnalysis {
    const_str_vals: HashMap<ValueId, Sym>,
}

impl ConstStringAnalysis {
    /// Wrap a precomputed `ValueId -> Sym` constant-string map.
    #[must_use]
    pub fn from_map(const_str_vals: HashMap<ValueId, Sym>) -> Self {
        Self { const_str_vals }
    }

    /// Borrow the underlying `ValueId -> Sym` map of proven constant-string values.
    #[must_use]
    #[inline]
    pub fn map(&self) -> &HashMap<ValueId, Sym> {
        &self.const_str_vals
    }

    /// Build the whole-module constant-string carrier table using standard
    /// ECMAScript class inheritance and accessor tables.
    #[must_use]
    pub fn build(module: &Module, links: &ModuleLinkTable) -> Self {
        let lex_env = StaticLexEnvIndex::build(module, links);
        let es_model =
            crate::callgraph::ReactiveModelIndex::from_es_accessors_only(module, links, &lex_env);
        Self::build_with_lex_env(
            module,
            links,
            &lex_env,
            &es_model.class_super_site,
            &es_model.accessor_lookup,
            &HashSet::new(),
        )
    }

    /// Build the whole-module constant-string carrier table reusing an existing
    /// [`StaticLexEnvIndex`], class inheritance map, accessor lookup table, and
    /// identity class-decorator call set.
    #[must_use]
    pub fn build_with_lex_env(
        module: &Module,
        links: &ModuleLinkTable,
        lex_env: &StaticLexEnvIndex,
        class_super_site: &HashMap<InstId, InstId>,
        accessor_lookup: &HashMap<AccessorKey, AccessorPair>,
        decorator_passthrough_calls: &HashSet<InstId>,
    ) -> Self {
        build_const_string_carriers(
            module,
            links,
            lex_env,
            class_super_site,
            accessor_lookup,
            decorator_passthrough_calls,
        )
    }

    /// Resolve `k` to an interned constant string [`Sym`], checking whole-module
    /// constant-string carriers and `Mov` / TDZ hole-check guards before falling
    /// back to local `Const::String` / `LoadConst`.
    #[must_use]
    #[inline]
    pub fn const_string_sym(&self, module: &Module, k: ValueId) -> Option<Sym> {
        if let Some(&sym) = self.const_str_vals.get(&k) {
            return Some(sym);
        }
        let peeled = peel_movs_and_hole_checks(module, k);
        self.const_str_vals
            .get(&peeled)
            .copied()
            .or_else(|| const_string_sym(module, k))
            .or_else(|| const_string_sym(module, peeled))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ValLat<T: Copy + Eq> {
    Unvisited,
    Const(T),
    Poisoned,
}

impl<T: Copy + Eq> ValLat<T> {
    #[inline]
    pub(super) fn join(&mut self, incoming: Self) -> bool {
        let next = match (*self, incoming) {
            (Self::Poisoned, _) | (_, Self::Poisoned) => Self::Poisoned,
            (Self::Unvisited, x) => x,
            (x, Self::Unvisited) => x,
            (Self::Const(a), Self::Const(b)) => {
                if a == b {
                    Self::Const(a)
                } else {
                    Self::Poisoned
                }
            }
        };
        if *self != next {
            *self = next;
            true
        } else {
            false
        }
    }
}

fn is_pure_primitive_const(module: &Module, cid: ConstId) -> bool {
    matches!(
        module.consts.get(cid),
        Some(
            Const::Undefined
                | Const::Hole
                | Const::Null
                | Const::LitNull(_)
                | Const::Bool(_)
                | Const::Int8(_)
                | Const::Int32(_)
                | Const::Float32(_)
                | Const::Number(_)
                | Const::Int64(_)
                | Const::UInt64(_)
                | Const::String(_)
                | Const::BigInt(_)
                | Const::Accessor(_)
                | Const::MethodAffiliate(_)
                | Const::BuiltinTypeIndex(_)
                | Const::EtsImplements(_)
        )
    )
}

fn is_definitely_numeric_const(module: &Module, val: ValueId) -> bool {
    let pv = peel_movs(module, val);
    let cid = match module.value(pv).map(|v| v.def) {
        Some(ValueDef::Const(c)) => Some(c),
        Some(ValueDef::Inst(iid)) => match module.inst(iid).map(|i| &i.op) {
            Some(Op::LoadConst(c)) => Some(*c),
            _ => None,
        },
        _ => None,
    };
    cid.is_some_and(|c| {
        matches!(
            module.consts.get(c),
            Some(
                Const::Int8(_)
                    | Const::Int32(_)
                    | Const::Float32(_)
                    | Const::Number(_)
                    | Const::Int64(_)
                    | Const::UInt64(_)
            )
        )
    })
}

fn is_numeric_prop_sym(module: &Module, sym: Sym) -> bool {
    let Some(s) = module.sym.resolve(sym) else {
        return false;
    };
    if matches!(s, "NaN" | "Infinity" | "-Infinity") {
        return true;
    }
    matches!(s.as_bytes(), [b'0'..=b'9', ..] | [b'-', b'0'..=b'9', ..])
}

/// Whether every definition reaching `val` across `Mov` and `Phi` is provably a
/// primitive scalar/string value (never a heap object or callable).
#[must_use]
pub fn is_definitely_pure_primitive_val(module: &Module, val: ValueId) -> bool {
    let mut stack = vec![val];
    let mut visited = HashSet::new();
    let mut saw_leaf = false;
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur) {
            continue;
        }
        let Some(v) = module.value(cur) else {
            return false;
        };
        if matches!(v.ty, Ty::DynPrim(_)) {
            saw_leaf = true;
            continue;
        }
        match v.def {
            ValueDef::Const(cid) => {
                if is_pure_primitive_const(module, cid) {
                    saw_leaf = true;
                } else {
                    return false;
                }
            }
            ValueDef::Param(_) | ValueDef::ExceptionParam(_) => return false,
            ValueDef::Inst(iid) => {
                let Some(inst) = module.inst(iid) else {
                    return false;
                };
                match &inst.op {
                    Op::Mov { src } => stack.push(*src),
                    Op::Phi { entries } => {
                        if entries.is_empty() {
                            return false;
                        }
                        for (_, inc) in entries {
                            if *inc != cur {
                                stack.push(*inc);
                            }
                        }
                    }
                    Op::LoadConst(cid) => {
                        if is_pure_primitive_const(module, *cid) {
                            saw_leaf = true;
                        } else {
                            return false;
                        }
                    }
                    Op::BinaryOp { .. }
                    | Op::UnaryOp { .. }
                    | Op::Compare { .. }
                    | Op::DeleteProp { .. }
                    | Op::TestProp { .. }
                    | Op::TestPrivate { .. }
                    | Op::NextPropName { .. }
                    | Op::GetResumeMode { .. } => {
                        saw_leaf = true;
                    }
                    _ => return false,
                }
            }
        }
    }
    saw_leaf
}

fn lex_kind_tag(kind: LexEnvKind) -> u8 {
    match kind {
        LexEnvKind::Plain => 0,
        LexEnvKind::Sendable => 1,
        LexEnvKind::Patch => 2,
    }
}

fn extract_class_static_methods(
    module: &Module,
    cls: &erek_ir::DefineClassData,
) -> Vec<(Sym, FuncId, bool)> {
    let mut out = Vec::new();
    match module.consts.get(cls.members) {
        Some(Const::ArrayLiteral(items)) => {
            let tail_count = items.last().and_then(|&cid| match module.consts.get(cid) {
                Some(Const::Int8(v)) if (*v as i8) >= 0 => Some(*v as usize),
                Some(Const::Int32(v)) if (*v as i32) >= 0 => Some(*v as usize),
                Some(Const::Number(bits)) => {
                    let v = f64::from_bits(*bits);
                    (v.is_finite() && v >= 0.0).then_some(v as usize)
                }
                _ => None,
            });
            let mut pending_name: Option<Sym> = None;
            let mut pair_idx = 0usize;
            for &item_cid in items {
                match module.consts.get(item_cid) {
                    Some(Const::String(s)) => pending_name = Some(*s),
                    Some(Const::MethodRef {
                        func: mfid,
                        kind: lit_kind,
                    }) => {
                        let (is_static, is_acc) = match cls.member_attrs.get(pair_idx) {
                            Some(attr) => (
                                attr.is_static,
                                matches!(attr.kind, FunctionKind::Getter | FunctionKind::Setter),
                            ),
                            None => (
                                tail_count.is_some_and(|n| pair_idx >= n),
                                matches!(lit_kind, LitMethodKind::Getter | LitMethodKind::Setter),
                            ),
                        };
                        if let Some(sym) = pending_name.take()
                            && is_static
                        {
                            out.push((sym, *mfid, is_acc));
                        }
                        pair_idx += 1;
                    }
                    _ => {}
                }
            }
        }
        Some(Const::ObjectLiteral { keys, values }) => {
            for (idx, (&k_cid, &v_cid)) in keys.iter().zip(values.iter()).enumerate() {
                if let (
                    Some(Const::String(sym)),
                    Some(Const::MethodRef {
                        func: mfid,
                        kind: lit_kind,
                    }),
                ) = (module.consts.get(k_cid), module.consts.get(v_cid))
                {
                    let (is_static, is_acc) = match cls.member_attrs.get(idx) {
                        Some(attr) => (
                            attr.is_static,
                            matches!(attr.kind, FunctionKind::Getter | FunctionKind::Setter),
                        ),
                        None => (
                            false,
                            matches!(lit_kind, LitMethodKind::Getter | LitMethodKind::Setter),
                        ),
                    };
                    if is_static {
                        out.push((*sym, *mfid, is_acc));
                    }
                }
            }
        }
        _ => {}
    }
    out
}

/// Build a whole-module sound constant-string table (`ValueId -> Sym`) resolving
/// direct string constants, `Mov` / `ThrowUndefinedIfHole*` / `Phi`, unmutated
/// `LexEnv` slots, unmutated `ModuleVar` exports/imports, and unmutated constant
/// carrier properties (`Constants.SELECT_PARAMS`, `ObjectLiteral`, `export enum` IIFEs).
fn build_const_string_carriers(
    module: &Module,
    links: &ModuleLinkTable,
    lex_env: &StaticLexEnvIndex,
    class_super_site: &HashMap<InstId, InstId>,
    accessor_lookup: &HashMap<AccessorKey, AccessorPair>,
    decorator_passthrough_calls: &HashSet<InstId>,
) -> ConstStringAnalysis {
    let has_named_main = module
        .functions
        .iter()
        .any(|fd| crate::module_link::is_singleton_init_func(module, fd));
    let single_fn_module = !has_named_main && module.functions.len() == 1;
    let non_cyclic_esm_classes = compute_non_cyclic_esm_classes(module, links);

    let ClosedIifeDiscovery {
        calls_of: closed_iife_calls,
        fn_wrappers: closed_iife_wrappers,
        define_method_iife_carriers,
    } = discover_closed_iifes(module, decorator_passthrough_calls);
    let mut pure_non_ext_calls = decorator_passthrough_calls.clone();
    let mut iife_cfgs: HashMap<FuncId, InitCfgInfo> = HashMap::new();
    for (&iife_fid, call_iids) in &closed_iife_calls {
        if let Some(ifd) = module.func(iife_fid)
            && let Some(icfg) = InitCfgInfo::build(module, &ifd.blocks, decorator_passthrough_calls)
        {
            if !icfg.has_any_call {
                for &ciid in call_iids {
                    pure_non_ext_calls.insert(ciid);
                }
            }
            iife_cfgs.insert(iife_fid, icfg);
        }
    }

    // 1. Pre-index block/init positions, normal-exit post-dominator CFGs for
    //    `func_main_0` / `<cctor>`, TDZ guards, lex/module init status, and
    //    static methods on `DefineClass` sites.
    let mut init_cfgs: HashMap<FuncId, InitCfgInfo> = iife_cfgs;
    let mut init_func_ids: Vec<FuncId> = Vec::new();
    let mut inst_pos: Vec<Option<(FuncId, BlockId, u32, bool)>> = vec![None; module.insts.len()];
    let mut tdz_guarded: HashSet<ValueId> = HashSet::new();
    let mut unmapped_lex_puts: HashSet<(ClassId, u8, u16)> = HashSet::new();
    let mut init_lex_slots: HashSet<(u32, u16)> = HashSet::new();
    let mut same_block_lex_init: HashSet<InstId> = HashSet::new();
    let mut init_mod_slots: HashSet<ModuleSlotRef> = HashSet::new();
    let mut mod_store_sites: HashMap<ModuleSlotRef, Vec<(FuncId, BlockId, u32)>> = HashMap::new();
    let mut has_lex_put: HashSet<(u32, u16)> = HashSet::new();
    let mut has_mod_store: HashSet<ModuleSlotRef> = HashSet::new();
    let mut lex_readers_by_slot: HashMap<(u32, u16), Vec<FuncId>> = HashMap::new();
    let mut init_fn_pub_or_closure_insts: HashMap<FuncId, Vec<(BlockId, u32)>> = HashMap::new();
    let mut init_fn_ext_pubs: HashMap<FuncId, Vec<(BlockId, u32)>> = HashMap::new();

    let mut init_calls_before: HashMap<InstId, u32> = HashMap::new();
    let mut carrier_sites: HashSet<InstId> = HashSet::new();
    let mut subclassed_sites: HashSet<InstId> = HashSet::new();
    let mut static_methods_of_cls: HashMap<(InstId, Sym), Vec<FuncId>> = HashMap::new();
    let mut poisoned_carrier_props: HashSet<(InstId, Sym)> = HashSet::new();
    let mut non_exclusive_static_funcs: HashSet<FuncId> = HashSet::new();

    for &(cls_site, is_static, prop) in accessor_lookup.keys() {
        if is_static {
            poisoned_carrier_props.insert((cls_site, prop));
        }
    }

    for (fi, fd) in module.functions.iter().enumerate() {
        if fd.is_external || fd.blocks.is_empty() {
            continue;
        }
        let fid = FuncId::new(fi as u32);
        let is_init_fn = single_fn_module || crate::module_link::is_singleton_init_func(module, fd);
        if is_init_fn && let Some(cfg) = InitCfgInfo::build(module, &fd.blocks, &pure_non_ext_calls)
        {
            init_cfgs.insert(fid, cfg);
            init_func_ids.push(fid);
        }
        let entry_bb = fd.blocks[0];
        let entry_uncond = module.block(entry_bb).is_some_and(|bb| bb.preds.is_empty());

        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            let in_uncond_entry = b == entry_bb && entry_uncond;
            let in_uncond_init_entry = is_init_fn && in_uncond_entry;
            let is_postdom_init_block = is_init_fn
                && init_cfgs
                    .get(&fid)
                    .is_some_and(|cfg| cfg.is_postdom_nonloop(b));
            let mut used_before_tdz: HashSet<ValueId> = HashSet::new();
            let mut seen_closure_or_call = false;
            let mut call_counter = 0u32;
            let mut block_lex_puts: HashSet<(u32, u16)> = HashSet::new();

            for (ord, &iid) in bb.insts.iter().enumerate() {
                let ord_u32 = ord as u32;
                if let Some(slot) = inst_pos.get_mut(iid.index()) {
                    *slot = Some((fid, b, ord_u32, in_uncond_init_entry));
                }
                if in_uncond_init_entry {
                    init_calls_before.insert(iid, call_counter);
                }
                let Some(inst) = module.inst(iid) else {
                    continue;
                };

                // TDZ check tracking within `bb`.
                match &inst.op {
                    Op::ThrowUndefinedIfHole { value, .. }
                    | Op::ThrowUndefinedIfHoleWithName { value, .. } => {
                        let root = peel_movs(module, *value);
                        if !used_before_tdz.contains(&root) {
                            tdz_guarded.insert(root);
                            tdz_guarded.insert(*value);
                        }
                        if let Some(r) = inst.result {
                            tdz_guarded.insert(r);
                        }
                    }
                    Op::Mov { src } => {
                        if tdz_guarded.contains(src)
                            && let Some(r) = inst.result
                        {
                            tdz_guarded.insert(r);
                        }
                    }
                    _ => {
                        inst.op.for_each_operand(|ov| {
                            used_before_tdz.insert(ov);
                            used_before_tdz.insert(peel_movs(module, ov));
                        });
                    }
                }

                let mut is_pub_or_closure_in_init = false;
                match &inst.op {
                    Op::AllocObject { .. } => {
                        carrier_sites.insert(iid);
                    }
                    Op::DefineClass(cls) | Op::DefineSendableClass(cls) => {
                        carrier_sites.insert(iid);
                        if let Some(&sup_cs) = class_super_site.get(&iid) {
                            subclassed_sites.insert(sup_cs);
                        }
                        for (msym, mfid, is_acc) in extract_class_static_methods(module, cls) {
                            poisoned_carrier_props.insert((iid, msym));
                            if is_acc {
                                non_exclusive_static_funcs.insert(mfid);
                            } else {
                                let list = static_methods_of_cls.entry((iid, msym)).or_default();
                                if !list.contains(&mfid) {
                                    list.push(mfid);
                                }
                            }
                        }
                    }
                    Op::NewLexEnv { .. } | Op::NewLexEnvWithName { .. } => {
                        seen_closure_or_call = false;
                    }
                    Op::DefineFunc { body, .. } => {
                        non_exclusive_static_funcs.insert(*body);
                        if !closed_iife_calls.contains_key(body) {
                            seen_closure_or_call = true;
                            is_pub_or_closure_in_init = true;
                        }
                    }
                    Op::LoadConst(cid) => {
                        if let Some(Const::MethodRef { func: mfid, .. }) = module.consts.get(*cid) {
                            non_exclusive_static_funcs.insert(*mfid);
                            if !closed_iife_calls.contains_key(mfid) {
                                is_pub_or_closure_in_init = true;
                            }
                        }
                    }
                    Op::PutLexVar { slot, kind, .. } => {
                        let eids = lex_env.env_ids_at(iid);
                        if *kind == LexEnvKind::Patch || eids.is_empty() {
                            unmapped_lex_puts.insert((fd.class_id, lex_kind_tag(*kind), *slot));
                        } else {
                            for &eid in eids {
                                has_lex_put.insert((eid, *slot));
                                if (in_uncond_entry
                                    || is_postdom_init_block
                                    || !seen_closure_or_call)
                                    && eids.len() == 1
                                {
                                    init_lex_slots.insert((eid, *slot));
                                }
                            }
                            if let [eid] = eids {
                                block_lex_puts.insert((*eid, *slot));
                            }
                        }
                    }
                    Op::GetLexVar { slot, kind, .. } if *kind != LexEnvKind::Patch => {
                        let eids = lex_env.env_ids_at(iid);
                        for &eid in eids {
                            let readers = lex_readers_by_slot.entry((eid, *slot)).or_default();
                            if !readers.contains(&fid) {
                                readers.push(fid);
                            }
                        }
                        if let [eid] = eids
                            && block_lex_puts.contains(&(*eid, *slot))
                        {
                            same_block_lex_init.insert(iid);
                        }
                    }
                    Op::StoreModuleVar { index, .. } => {
                        is_pub_or_closure_in_init = true;
                        if is_init_fn {
                            init_fn_ext_pubs.entry(fid).or_default().push((b, ord_u32));
                        }
                        let sr = ModuleSlotRef {
                            class_id: fd.class_id,
                            slot: *index,
                        };
                        has_mod_store.insert(sr);
                        mod_store_sites
                            .entry(sr)
                            .or_default()
                            .push((fid, b, ord_u32));
                        let postdom_mod_ok = is_init_fn
                            && init_cfgs.get(&fid).is_some_and(|cfg| {
                                cfg.is_postdom_nonloop(b)
                                    && cfg.no_call_after(b, ord_u32)
                                    && (cfg.no_call_before(b, ord_u32)
                                        || non_cyclic_esm_classes.contains(&fd.class_id))
                            });
                        if (in_uncond_init_entry && call_counter == 0) || postdom_mod_ok {
                            init_mod_slots.insert(sr);
                        }
                    }
                    Op::StoreGlobal { .. }
                    | Op::StoreGlobalRecord { .. }
                    | Op::TryStoreGlobal { .. } => {
                        if is_init_fn {
                            init_fn_ext_pubs.entry(fid).or_default().push((b, ord_u32));
                        }
                    }
                    Op::Call { .. } if !pure_non_ext_calls.contains(&iid) => {
                        seen_closure_or_call = true;
                        call_counter += 1;
                    }
                    Op::RequireModule { .. } => {
                        seen_closure_or_call = true;
                        call_counter += 1;
                    }
                    _ => {}
                }

                inst.op.for_each_operand(|ov| {
                    if let Some(ValueDef::Const(cid)) = module.value(ov).map(|v| v.def)
                        && let Some(Const::MethodRef { func: mfid, .. }) = module.consts.get(cid)
                    {
                        non_exclusive_static_funcs.insert(*mfid);
                        if !closed_iife_calls.contains_key(mfid) {
                            is_pub_or_closure_in_init = true;
                        }
                    }
                });
                if is_init_fn && is_pub_or_closure_in_init {
                    init_fn_pub_or_closure_insts
                        .entry(fid)
                        .or_default()
                        .push((b, ord_u32));
                }
            }
        }
    }

    let ns_imports = NsImportIndex::build(module, links);
    let poisoned_mod_classes = &ns_imports.poisoned_mod_classes;

    let local_mod_load_dominated = |sr: ModuleSlotRef, load_iid: InstId| -> bool {
        let Some((ld_fn, ld_bb, ld_ord, _)) = inst_pos.get(load_iid.index()).copied().flatten()
        else {
            return false;
        };
        let Some(stores) = mod_store_sites.get(&sr) else {
            return false;
        };
        for &(st_fn, st_bb, st_ord) in stores {
            if st_fn == ld_fn {
                let dom_ok = if st_bb == ld_bb {
                    ld_ord > st_ord
                } else {
                    init_cfgs
                        .get(&st_fn)
                        .is_some_and(|cfg| cfg.strictly_dominates_block(st_bb, ld_bb))
                };
                if !dom_ok {
                    return false;
                }
            }
        }
        true
    };

    // 2. Propagate carrier sites (`val_carriers` may-sets + `must_carrier` lattice)
    //    if at least one `AllocObject` / `DefineClass` exists.
    //
    //    Soundness invariant: `must_carrier` ONLY governs which allocation site `cs`
    //    can be dereferenced at `Op::LoadProp` / `Op::LoadPropDyn` (`eval_carrier_prop_load`).
    //    Because `undefined.K` / `null.K` / `hole.K` unconditionally throws `TypeError` /
    //    `ReferenceError` in ECMAScript/ArkTS (`RequireObjectCoercible`), nullish constants
    //    have zero normal-execution object-carrier contribution (`ValLat::Unvisited`).
    let mut val_carriers: HashMap<ValueId, Vec<InstId>> = HashMap::new();
    let mut overflow_vals: HashSet<ValueId> = HashSet::new();
    let mut disqualified_carriers: HashSet<InstId> = HashSet::new();
    let mut must_carrier: Vec<ValLat<InstId>> = vec![ValLat::Poisoned; module.values.len()];

    if !carrier_sites.is_empty() {
        for (vi, mc_slot) in must_carrier.iter_mut().enumerate() {
            if is_nullish_val(module, ValueId::new(vi as u32)) {
                *mc_slot = ValLat::Unvisited;
            }
        }

        let mut carrier_flow_insts: Vec<(ClassId, InstId)> = Vec::new();
        let mut static_method_owners: HashMap<FuncId, Vec<InstId>> = HashMap::new();
        for (&(cls_site, _), mfids) in &static_methods_of_cls {
            for &mfid in mfids {
                let list = static_method_owners.entry(mfid).or_default();
                if !list.contains(&cls_site) {
                    list.push(cls_site);
                }
            }
        }
        for (&mfid, owners) in &static_method_owners {
            if let Some(mfd) = module.func(mfid)
                && let Some(slots) = frame_slots_of(module, mfid)
                && mfd.params.len() >= slots.implicit_count()
                && let Some(this_idx) = slots.this_index()
                && let Some(&this_vid) = mfd.params.get(this_idx)
            {
                if owners.len() <= MAX_MAY_CARRIER_SITES {
                    val_carriers.insert(this_vid, owners.clone());
                } else {
                    for &cs in owners {
                        disqualified_carriers.insert(cs);
                    }
                }
                if let [only_cs] = owners.as_slice()
                    && !subclassed_sites.contains(only_cs)
                    && !non_exclusive_static_funcs.contains(&mfid)
                {
                    must_carrier[this_vid.index()] = ValLat::Const(*only_cs);
                }
            }
        }

        let mut sorted_iifes: Vec<(FuncId, Vec<InstId>)> = closed_iife_calls
            .iter()
            .map(|(&f, cs)| (f, cs.clone()))
            .collect();
        sorted_iifes.sort_unstable_by_key(|&(f, _)| f);
        for &(iife_fid, ref call_iids) in &sorted_iifes {
            if let Some(ifd) = module.func(iife_fid)
                && let Some(slots) = frame_slots_of(module, iife_fid)
            {
                if let Some(this_idx) = slots.this_index()
                    && let Some(&tv) = ifd.params.get(this_idx)
                {
                    must_carrier[tv.index()] = ValLat::Unvisited;
                }
                for &pv in ifd.params.iter().skip(slots.implicit_count()) {
                    must_carrier[pv.index()] = ValLat::Unvisited;
                }
            }
            for &ciid in call_iids {
                if let Some(r) = module.inst(ciid).and_then(|i| i.result) {
                    must_carrier[r.index()] = ValLat::Unvisited;
                }
            }
        }

        for fd in &module.functions {
            if fd.is_external || fd.blocks.is_empty() {
                continue;
            }
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::AllocObject { .. }
                        | Op::DefineClass(_)
                        | Op::DefineSendableClass(_) => {
                            if let Some(r) = inst.result {
                                val_carriers.insert(r, vec![iid]);
                                must_carrier[r.index()] = ValLat::Const(iid);
                            }
                        }
                        Op::Mov { .. }
                        | Op::ThrowUndefinedIfHole { .. }
                        | Op::ThrowUndefinedIfHoleWithName { .. }
                        | Op::Phi { .. }
                        | Op::GetLexVar { .. }
                        | Op::LoadModuleVar { .. } => {
                            if let Some(r) = inst.result {
                                must_carrier[r.index()] = ValLat::Unvisited;
                                carrier_flow_insts.push((fd.class_id, iid));
                            }
                        }
                        Op::PutLexVar { .. } | Op::StoreModuleVar { .. } => {
                            carrier_flow_insts.push((fd.class_id, iid));
                        }
                        Op::LoadProp { object, .. } if ns_imports.has_ns_base(*object) => {
                            if let Some(r) = inst.result {
                                must_carrier[r.index()] = ValLat::Unvisited;
                                carrier_flow_insts.push((fd.class_id, iid));
                            }
                        }
                        Op::Call { .. } if decorator_passthrough_calls.contains(&iid) => {
                            if let Some(r) = inst.result {
                                must_carrier[r.index()] = ValLat::Unvisited;
                                carrier_flow_insts.push((fd.class_id, iid));
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        let push_may =
            |dst: &mut Vec<InstId>, cs: InstId, disq: &mut HashSet<InstId>, changed: &mut bool| {
                if dst.contains(&cs) {
                    return;
                }
                if dst.len() >= MAX_MAY_CARRIER_SITES {
                    disq.insert(cs);
                    for &existing in dst.iter() {
                        disq.insert(existing);
                    }
                    return;
                }
                dst.push(cs);
                *changed = true;
            };

        let mut lex_may: HashMap<(u32, u16), Vec<InstId>> = HashMap::new();
        let mut mod_may: HashMap<ModuleSlotRef, Vec<InstId>> = HashMap::new();
        let mut lex_must: HashMap<(u32, u16), ValLat<InstId>> = HashMap::new();
        let mut mod_must: HashMap<ModuleSlotRef, ValLat<InstId>> = HashMap::new();

        let mut changed = true;
        let mut iter = 0usize;
        while changed && iter < 20 {
            changed = false;
            iter += 1;
            for &(class_id, iid) in &carrier_flow_insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::Mov { src }
                    | Op::ThrowUndefinedIfHole { value: src, .. }
                    | Op::ThrowUndefinedIfHoleWithName { value: src, .. } => {
                        if let Some(r) = inst.result {
                            if overflow_vals.contains(src) && overflow_vals.insert(r) {
                                changed = true;
                            }
                            if let Some(src_cs) = val_carriers.get(src).cloned() {
                                let dst = val_carriers.entry(r).or_default();
                                for cs in src_cs {
                                    push_may(dst, cs, &mut disqualified_carriers, &mut changed);
                                }
                            }
                            let inc = must_carrier[src.index()];
                            changed |= must_carrier[r.index()].join(inc);
                        }
                    }
                    Op::Phi { entries } => {
                        if let Some(r) = inst.result {
                            if entries.is_empty() {
                                changed |= must_carrier[r.index()].join(ValLat::Poisoned);
                                continue;
                            }
                            for (_, inc_v) in entries {
                                if let Some(src_cs) = val_carriers.get(inc_v).cloned() {
                                    let dst = val_carriers.entry(r).or_default();
                                    for cs in src_cs {
                                        push_may(dst, cs, &mut disqualified_carriers, &mut changed);
                                    }
                                }
                                let inc = must_carrier[inc_v.index()];
                                changed |= must_carrier[r.index()].join(inc);
                            }
                        }
                    }
                    Op::Call { args, .. } if decorator_passthrough_calls.contains(&iid) => {
                        if let Some(r) = inst.result {
                            if let [arg0] = args.as_slice() {
                                if let Some(src_cs) = val_carriers.get(arg0).cloned() {
                                    let dst = val_carriers.entry(r).or_default();
                                    for cs in src_cs {
                                        push_may(dst, cs, &mut disqualified_carriers, &mut changed);
                                    }
                                }
                                let inc = must_carrier[arg0.index()];
                                changed |= must_carrier[r.index()].join(inc);
                            } else {
                                changed |= must_carrier[r.index()].join(ValLat::Poisoned);
                            }
                        }
                    }
                    Op::PutLexVar {
                        slot, value, kind, ..
                    } if *kind != LexEnvKind::Patch => {
                        if is_nullish_val(module, *value) {
                            continue;
                        }
                        let eids = lex_env.env_ids_at(iid);
                        let src_cs = val_carriers.get(value).cloned();
                        let v_lat = must_carrier[value.index()];
                        for &eid in eids {
                            if let Some(cs_list) = &src_cs {
                                let dst = lex_may.entry((eid, *slot)).or_default();
                                for &cs in cs_list {
                                    push_may(dst, cs, &mut disqualified_carriers, &mut changed);
                                }
                            }
                            changed |= lex_must
                                .entry((eid, *slot))
                                .or_insert(ValLat::Unvisited)
                                .join(v_lat);
                        }
                    }
                    Op::GetLexVar { slot, kind, .. } => {
                        if let Some(r) = inst.result {
                            let eids = lex_env.env_ids_at(iid);
                            if *kind == LexEnvKind::Patch
                                || unmapped_lex_puts.contains(&(
                                    class_id,
                                    lex_kind_tag(*kind),
                                    *slot,
                                ))
                                || eids.is_empty()
                                || eids.iter().any(|&eid| !has_lex_put.contains(&(eid, *slot)))
                            {
                                changed |= must_carrier[r.index()].join(ValLat::Poisoned);
                                continue;
                            }
                            for &eid in eids {
                                if let Some(cs_list) = lex_may.get(&(eid, *slot)).cloned() {
                                    let dst = val_carriers.entry(r).or_default();
                                    for cs in cs_list {
                                        push_may(dst, cs, &mut disqualified_carriers, &mut changed);
                                    }
                                }
                                let inc = lex_must
                                    .get(&(eid, *slot))
                                    .copied()
                                    .unwrap_or(ValLat::Unvisited);
                                changed |= must_carrier[r.index()].join(inc);
                            }
                        }
                    }
                    Op::StoreModuleVar { index, value } => {
                        if is_nullish_val(module, *value) {
                            continue;
                        }
                        let sr = ModuleSlotRef {
                            class_id,
                            slot: *index,
                        };
                        if let Some(cs_list) = val_carriers.get(value).cloned() {
                            let dst = mod_may.entry(sr).or_default();
                            for cs in cs_list {
                                push_may(dst, cs, &mut disqualified_carriers, &mut changed);
                            }
                        }
                        let v_lat = must_carrier[value.index()];
                        changed |= mod_must.entry(sr).or_insert(ValLat::Unvisited).join(v_lat);
                    }
                    Op::LoadModuleVar { index, kind } => {
                        if let Some(r) = inst.result {
                            let slots: Vec<ModuleSlotRef> = if kind.is_local() {
                                vec![ModuleSlotRef {
                                    class_id,
                                    slot: *index,
                                }]
                            } else if let Some(t) = links.external_load(class_id, *index)
                                && !t.unresolved_external
                                && t.namespace_classes.is_empty()
                            {
                                t.slots.clone()
                            } else {
                                Vec::new()
                            };
                            for &sr in &slots {
                                if let Some(cs_list) = mod_may.get(&sr).cloned() {
                                    let dst = val_carriers.entry(r).or_default();
                                    for cs in cs_list {
                                        push_may(dst, cs, &mut disqualified_carriers, &mut changed);
                                    }
                                }
                            }
                            if slots.is_empty()
                                || slots.iter().any(|sr| {
                                    !has_mod_store.contains(sr)
                                        || poisoned_mod_classes.contains(&sr.class_id)
                                })
                            {
                                changed |= must_carrier[r.index()].join(ValLat::Poisoned);
                            } else {
                                for sr in slots {
                                    let inc =
                                        mod_must.get(&sr).copied().unwrap_or(ValLat::Unvisited);
                                    changed |= must_carrier[r.index()].join(inc);
                                }
                            }
                        }
                    }
                    Op::LoadProp { object, name } => {
                        if let Some(r) = inst.result {
                            changed |= ns_imports.eval_ns_carrier_load(
                                module,
                                links,
                                &has_mod_store,
                                &mod_may,
                                &mod_must,
                                &mut val_carriers,
                                &mut must_carrier,
                                &mut disqualified_carriers,
                                *object,
                                *name,
                                r,
                            );
                        }
                    }
                    _ => {}
                }
            }

            // Propagate carriers into closed IIFE parameters and out of closed IIFE returns.
            for &(iife_fid, ref call_iids) in &sorted_iifes {
                let Some(ifd) = module.func(iife_fid) else {
                    continue;
                };
                let Some(slots) = frame_slots_of(module, iife_fid) else {
                    continue;
                };
                let formal_base = slots.implicit_count();
                let this_param = slots
                    .this_index()
                    .and_then(|ti| ifd.params.get(ti).copied());
                let formals: Vec<ValueId> = ifd.params.iter().skip(formal_base).copied().collect();

                for &ciid in call_iids {
                    let Some(Op::Call { this, args, .. }) = module.inst(ciid).map(|i| &i.op) else {
                        continue;
                    };
                    if let (Some(tp), Some(tv)) = (this_param, *this)
                        && !is_nullish_val(module, tv)
                    {
                        if let Some(src_cs) = val_carriers.get(&tv).cloned() {
                            let dst = val_carriers.entry(tp).or_default();
                            for cs in src_cs {
                                push_may(dst, cs, &mut disqualified_carriers, &mut changed);
                            }
                        }
                        let inc = must_carrier[tv.index()];
                        changed |= must_carrier[tp.index()].join(inc);
                    }
                    for (k, &pv) in formals.iter().enumerate() {
                        if let Some(&av) = args.get(k)
                            && !is_nullish_val(module, av)
                        {
                            if let Some(src_cs) = val_carriers.get(&av).cloned() {
                                let dst = val_carriers.entry(pv).or_default();
                                for cs in src_cs {
                                    push_may(dst, cs, &mut disqualified_carriers, &mut changed);
                                }
                            }
                            let inc = must_carrier[av.index()];
                            changed |= must_carrier[pv.index()].join(inc);
                        }
                    }
                }

                let has_result_caller = call_iids
                    .iter()
                    .any(|&ciid| module.inst(ciid).and_then(|i| i.result).is_some());
                if has_result_caller {
                    let mut ret_may: Vec<InstId> = Vec::new();
                    let mut ret_lat = ValLat::Unvisited;
                    for &b in &ifd.blocks {
                        let Some(bb) = module.block(b) else { continue };
                        for &riid in &bb.insts {
                            if let Some(Op::Return { value: Some(rv) }) =
                                module.inst(riid).map(|i| &i.op)
                                && !is_nullish_val(module, *rv)
                            {
                                if let Some(src_cs) = val_carriers.get(rv) {
                                    for &cs in src_cs {
                                        if !ret_may.contains(&cs)
                                            && ret_may.len() <= MAX_MAY_CARRIER_SITES
                                        {
                                            ret_may.push(cs);
                                        }
                                    }
                                }
                                let _ = ret_lat.join(must_carrier[rv.index()]);
                            }
                        }
                    }
                    for &ciid in call_iids {
                        if let Some(cr) = module.inst(ciid).and_then(|i| i.result) {
                            if !ret_may.is_empty() {
                                let dst = val_carriers.entry(cr).or_default();
                                for &cs in &ret_may {
                                    push_may(dst, cs, &mut disqualified_carriers, &mut changed);
                                }
                            }
                            changed |= must_carrier[cr.index()].join(ret_lat);
                        }
                    }
                }
            }
        }
    }

    // Identify `(iife_fid, cs)` pairs where `cs` never escapes `iife_fid`'s local
    // frame (never passed to any `Op::Call`, global/module store, or cross-function
    // `PutLexVar`), so helper calls like `Singleton.getInstance()` inside `#static_initializer`
    // cannot observe or mutate `cs`.
    let mut iife_non_escaping_carriers: HashSet<(FuncId, InstId)> = HashSet::new();
    if !val_carriers.is_empty() && !closed_iife_calls.is_empty() {
        for (&iife_fid, call_iids) in &closed_iife_calls {
            let Some(ifd) = module.func(iife_fid) else {
                continue;
            };
            let mut cand_cs: Vec<InstId> = Vec::new();
            for &ciid in call_iids {
                if let Some(Op::Call { this, args, .. }) = module.inst(ciid).map(|i| &i.op) {
                    for v in this.iter().chain(args.iter()) {
                        if let Some(cs_list) = val_carriers.get(v) {
                            for &cs in cs_list {
                                if !cand_cs.contains(&cs) {
                                    cand_cs.push(cs);
                                }
                            }
                        }
                    }
                }
            }
            for cs in cand_cs {
                let mut ok = true;
                'blk: for &b in &ifd.blocks {
                    let Some(bb) = module.block(b) else {
                        ok = false;
                        break;
                    };
                    for &iid in &bb.insts {
                        let Some(inst) = module.inst(iid) else {
                            continue;
                        };
                        let mut matching_ovs: Vec<ValueId> = Vec::new();
                        inst.op.for_each_operand(|ov| {
                            if val_carriers.get(&ov).is_some_and(|l| l.contains(&cs))
                                && !matching_ovs.contains(&ov)
                            {
                                matching_ovs.push(ov);
                            }
                        });
                        for ov in matching_ovs {
                            let use_ok = match &inst.op {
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
                                Op::LoadProp { object, name } => {
                                    *object == ov && module.sym.resolve(*name) != Some("__proto__")
                                }
                                Op::LoadPropDyn { object, key } => *object == ov && *key != ov,
                                Op::LoadPropIdx { object, .. } => *object == ov,
                                Op::StoreProp { object, value, .. }
                                | Op::StoreOwnPropName { object, value, .. }
                                | Op::StorePropIdx { object, value, .. }
                                | Op::StoreOwnPropIdx { object, value, .. } => {
                                    *object == ov && *value != ov
                                }
                                Op::StorePropDyn { object, key, value }
                                | Op::StoreOwnPropDyn {
                                    object, key, value, ..
                                } => *object == ov && *value != ov && *key != ov,
                                Op::DefineMethod {
                                    object,
                                    name,
                                    func: mval,
                                    ..
                                } => {
                                    *object == ov
                                        && *mval != ov
                                        && module.sym.resolve(*name) != Some("__proto__")
                                }
                                Op::PutLexVar {
                                    slot, value, kind, ..
                                } => {
                                    *value == ov
                                        && *kind != LexEnvKind::Patch
                                        && !unmapped_lex_puts.contains(&(
                                            ifd.class_id,
                                            lex_kind_tag(*kind),
                                            *slot,
                                        ))
                                        && !lex_env.env_ids_at(iid).is_empty()
                                        && lex_env.env_ids_at(iid).iter().all(|&eid| {
                                            lex_readers_by_slot.get(&(eid, *slot)).is_none_or(
                                                |rs| rs.iter().all(|&rf| rf == iife_fid),
                                            )
                                        })
                                }
                                Op::Return { value: Some(rv) } => *rv == ov,
                                _ => false,
                            };
                            if !use_ok {
                                ok = false;
                                break 'blk;
                            }
                        }
                    }
                }
                if ok {
                    iife_non_escaping_carriers.insert((iife_fid, cs));
                }
            }
        }
    }

    // Pre-collect per-carrier external publication points inside `cs_fn` (`StoreModuleVar`,
    // cross-function `PutLexVar`, and non-pure `Op::Call` using `cs`) for post-dominating init validation.
    let mut cs_mod_pubs: HashMap<InstId, Vec<(BlockId, u32)>> = HashMap::new();
    let mut cs_cross_lex_pubs: HashMap<InstId, Vec<(BlockId, u32, bool)>> = HashMap::new();
    let mut cs_call_uses: HashMap<InstId, Vec<(BlockId, u32)>> = HashMap::new();

    if !val_carriers.is_empty() && !init_func_ids.is_empty() {
        for &fid in &init_func_ids {
            let Some(fd) = module.func(fid) else { continue };
            let f_cid = fd.class_id;
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for (ord, &iid) in bb.insts.iter().enumerate() {
                    let ord_u32 = ord as u32;
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::StoreModuleVar { value, .. } => {
                            if let Some(cs_list) = val_carriers.get(value) {
                                for &cs in cs_list {
                                    if inst_pos
                                        .get(cs.index())
                                        .copied()
                                        .flatten()
                                        .is_some_and(|(cf, ..)| cf == fid)
                                    {
                                        cs_mod_pubs.entry(cs).or_default().push((b, ord_u32));
                                    }
                                }
                            }
                        }
                        Op::PutLexVar {
                            slot, value, kind, ..
                        } if *kind != LexEnvKind::Patch => {
                            let Some(cs_list) = val_carriers.get(value) else {
                                continue;
                            };
                            let eids = lex_env.env_ids_at(iid);
                            let mut has_other_fn = false;
                            let mut all_same_cls = true;
                            for &eid in eids {
                                if let Some(readers) = lex_readers_by_slot.get(&(eid, *slot)) {
                                    for &rf in readers {
                                        if rf != fid && !closed_iife_calls.contains_key(&rf) {
                                            has_other_fn = true;
                                            if module.func(rf).map(|rfd| rfd.class_id)
                                                != Some(f_cid)
                                            {
                                                all_same_cls = false;
                                            }
                                        }
                                    }
                                }
                            }
                            if has_other_fn {
                                for &cs in cs_list {
                                    if inst_pos
                                        .get(cs.index())
                                        .copied()
                                        .flatten()
                                        .is_some_and(|(cf, ..)| cf == fid)
                                    {
                                        cs_cross_lex_pubs.entry(cs).or_default().push((
                                            b,
                                            ord_u32,
                                            all_same_cls,
                                        ));
                                    }
                                }
                            }
                        }
                        Op::Call { callee, .. } if !pure_non_ext_calls.contains(&iid) => {
                            let iife_callee = closed_iife_wrappers.get(callee).copied();
                            inst.op.for_each_operand(|ov| {
                                if let Some(cs_list) = val_carriers.get(&ov) {
                                    for &cs in cs_list {
                                        if iife_callee.is_some_and(|ifid| {
                                            iife_non_escaping_carriers.contains(&(ifid, cs))
                                        }) {
                                            continue;
                                        }
                                        if inst_pos
                                            .get(cs.index())
                                            .copied()
                                            .flatten()
                                            .is_some_and(|(cf, ..)| cf == fid)
                                        {
                                            let list = cs_call_uses.entry(cs).or_default();
                                            if !list.contains(&(b, ord_u32)) {
                                                list.push((b, ord_u32));
                                            }
                                        }
                                    }
                                }
                            });
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    let check_pubs_in_cs_fn = |cfg: &InitCfgInfo,
                               cs_fn: FuncId,
                               cs: InstId,
                               eff_bb: BlockId,
                               eff_ord: u32,
                               allow_early_pub: bool,
                               cs_isolated_in_iife: bool|
     -> bool {
        if let Some(mpubs) = cs_mod_pubs.get(&cs) {
            for &(pb, po) in mpubs {
                if cfg.strictly_dominates_inst(eff_bb, eff_ord, pb, po) {
                    continue;
                }
                if !(allow_early_pub && cfg.no_call_between(pb, po, eff_bb, eff_ord)) {
                    return false;
                }
            }
        }
        if let Some(lpubs) = cs_cross_lex_pubs.get(&cs) {
            for &(pb, po, all_same_cls) in lpubs {
                if cfg.strictly_dominates_inst(eff_bb, eff_ord, pb, po) {
                    continue;
                }
                if allow_early_pub && cfg.no_call_between(pb, po, eff_bb, eff_ord) {
                    continue;
                }
                if !all_same_cls {
                    return false;
                }
                let isolated_before_any_export_or_call = cs_isolated_in_iife
                    && cfg.no_call_before(eff_bb, eff_ord)
                    && init_fn_ext_pubs.get(&cs_fn).is_none_or(|ep| {
                        ep.iter()
                            .all(|&(eb, eo)| cfg.strictly_dominates_inst(eff_bb, eff_ord, eb, eo))
                    })
                    && cs_call_uses.get(&cs).is_none_or(|cu| {
                        cu.iter()
                            .all(|&(cb, co)| cfg.strictly_dominates_inst(eff_bb, eff_ord, cb, co))
                    });
                if isolated_before_any_export_or_call {
                    continue;
                }
                let hazards_after = init_fn_pub_or_closure_insts.get(&cs_fn).is_none_or(|hz| {
                    hz.iter()
                        .all(|&(hb, ho)| cfg.strictly_dominates_inst(eff_bb, eff_ord, hb, ho))
                }) && cs_call_uses.get(&cs).is_none_or(|cu| {
                    cu.iter()
                        .all(|&(cb, co)| cfg.strictly_dominates_inst(eff_bb, eff_ord, cb, co))
                });
                if !hazards_after {
                    return false;
                }
            }
        }
        true
    };

    let valid_carrier_init_sites = |cs: InstId,
                                    store_iid: InstId|
     -> Option<Vec<(FuncId, BlockId, u32)>> {
        let (cs_fn, cs_bb, cs_ord, _) = inst_pos.get(cs.index()).copied().flatten()?;
        let (st_fn, st_bb, st_ord, _) = inst_pos.get(store_iid.index()).copied().flatten()?;
        if is_valid_same_block_carrier_init(&inst_pos, &init_calls_before, cs, store_iid) {
            return Some(vec![(st_fn, st_bb, st_ord)]);
        }
        let cfg = init_cfgs.get(&cs_fn)?;
        if st_fn == cs_fn {
            if !cfg.must_reach_before_normal_exit(cs_bb, cs_ord, st_bb, st_ord) {
                return None;
            }
            if !check_pubs_in_cs_fn(cfg, cs_fn, cs, st_bb, st_ord, true, false) {
                return None;
            }
            return Some(vec![(st_fn, st_bb, st_ord)]);
        }

        // Store inside a single-call closed IIFE / `#static_initializer` invoked from `cs_fn`.
        let [call_iid] = closed_iife_calls.get(&st_fn)?.as_slice() else {
            return None;
        };
        let (call_fn, call_bb, call_ord, _) = inst_pos.get(call_iid.index()).copied().flatten()?;
        if call_fn != cs_fn {
            return None;
        }
        let iife_cfg = init_cfgs.get(&st_fn)?;
        if !iife_cfg.is_postdom_nonloop(st_bb) {
            return None;
        }
        let cs_isolated_in_iife = iife_non_escaping_carriers.contains(&(st_fn, cs));
        if !iife_cfg.no_call_before(st_bb, st_ord) && !cs_isolated_in_iife {
            return None;
        }
        if !cfg.must_reach_before_normal_exit(cs_bb, cs_ord, call_bb, call_ord) {
            return None;
        }
        let allow_early_pub = !iife_cfg.has_any_call
            || (iife_cfg.no_call_before(st_bb, st_ord) && iife_cfg.no_call_after(st_bb, st_ord));
        if !check_pubs_in_cs_fn(
            cfg,
            cs_fn,
            cs,
            call_bb,
            call_ord,
            allow_early_pub,
            cs_isolated_in_iife,
        ) {
            return None;
        }
        Some(vec![(cs_fn, call_bb, call_ord), (st_fn, st_bb, st_ord)])
    };

    // 3. Disqualify escaped/dynamically-mutated carrier sites and harvest valid
    //    unconditional static/own property stores onto `(carrier_site, prop)`.
    let mut valid_carrier_stores: Vec<(InstId, Sym, ValueId)> = Vec::new();
    let mut has_carrier_init: HashSet<(InstId, Sym)> = HashSet::new();
    let mut init_sites_of_prop: PropInitSitesMap = HashMap::new();
    let mut indexed_mutated_carriers: HashSet<InstId> = HashSet::new();

    for &cs in &carrier_sites {
        if let Some(Op::AllocObject { shape }) = module.inst(cs).map(|i| &i.op)
            && let Some(Const::ObjectLiteral { keys, values }) = module.consts.get(*shape)
        {
            for (&k_cid, &v_cid) in keys.iter().zip(values.iter()) {
                if let Some(Const::String(ksym)) = module.consts.get(k_cid) {
                    if matches!(module.consts.get(v_cid), Some(Const::String(_))) {
                        has_carrier_init.insert((cs, *ksym));
                    } else {
                        poisoned_carrier_props.insert((cs, *ksym));
                    }
                }
            }
        }
    }

    let heritage_chain_clean_for_static = |start_cs: InstId, prop: Sym| -> bool {
        let mut cur = start_cs;
        let mut steps = 0usize;
        loop {
            let Some(Op::DefineClass(cls) | Op::DefineSendableClass(cls)) =
                module.inst(cur).map(|i| &i.op)
            else {
                return false;
            };
            if accessor_lookup.contains_key(&(cur, true, prop)) {
                return false;
            }
            if cls.heritage.is_none_or(|hv| is_nullish_val(module, hv)) {
                return true;
            }
            if steps >= 32 {
                return false;
            }
            match class_super_site.get(&cur) {
                Some(&sup) => {
                    cur = sup;
                    steps += 1;
                }
                None => return false,
            }
        }
    };

    if !val_carriers.is_empty() {
        for (fi, fd) in module.functions.iter().enumerate() {
            if fd.is_external || fd.blocks.is_empty() {
                continue;
            }
            let fid = FuncId::new(fi as u32);
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    let mut used_carriers: Vec<(ValueId, Vec<InstId>)> = Vec::new();
                    inst.op.for_each_operand(|ov| {
                        if let Some(cs_list) = val_carriers.get(&ov)
                            && !used_carriers.iter().any(|&(v, _)| v == ov)
                        {
                            used_carriers.push((ov, cs_list.clone()));
                        }
                    });
                    if used_carriers.is_empty() {
                        continue;
                    }

                    for (ov, cs_list) in used_carriers {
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
                            Op::Return { value: Some(rv) } if *rv == ov => {
                                closed_iife_calls.contains_key(&fid)
                            }
                            Op::PutLexVar {
                                slot, value, kind, ..
                            } if *value == ov => {
                                *kind != LexEnvKind::Patch
                                    && !unmapped_lex_puts.contains(&(
                                        fd.class_id,
                                        lex_kind_tag(*kind),
                                        *slot,
                                    ))
                                    && !lex_env.env_ids_at(iid).is_empty()
                            }
                            Op::StoreModuleVar { index, value } if *value == ov => {
                                let sr = ModuleSlotRef {
                                    class_id: fd.class_id,
                                    slot: *index,
                                };
                                links.has_multi_record_esm()
                                    && !links.has_unknown_dynamic_import()
                                    && !ns_imports.untracked_dyn_import_slots.contains(&sr)
                            }
                            Op::LoadProp { object, name } if *object == ov => {
                                module.sym.resolve(*name) != Some("__proto__")
                            }
                            Op::LoadPropDyn { object, key } if *object == ov && *key != ov => {
                                if const_string_sym(module, *key).is_none() {
                                    for &cs in &cs_list {
                                        if define_method_iife_carriers.contains(&cs) {
                                            disqualified_carriers.insert(cs);
                                        }
                                    }
                                }
                                true
                            }
                            Op::LoadPropIdx { object, .. } if *object == ov => true,
                            Op::StorePropIdx { object, value, .. }
                            | Op::StoreOwnPropIdx { object, value, .. }
                                if *object == ov && *value != ov =>
                            {
                                for &cs in &cs_list {
                                    indexed_mutated_carriers.insert(cs);
                                }
                                true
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
                                let is_own_op = matches!(inst.op, Op::StoreOwnPropName { .. });
                                let meta_bad = matches!(
                                    module.sym.resolve(*name),
                                    Some("__proto__" | "prototype")
                                );
                                if meta_bad {
                                    false
                                } else {
                                    for &cs in &cs_list {
                                        let prop_ok = is_own_op
                                            || matches!(
                                                module.inst(cs).map(|i| &i.op),
                                                Some(Op::AllocObject { .. })
                                            )
                                            || heritage_chain_clean_for_static(cs, *name);
                                        if must_carrier[ov.index()] == ValLat::Const(cs)
                                            && prop_ok
                                            && let Some(sites) = valid_carrier_init_sites(cs, iid)
                                        {
                                            has_carrier_init.insert((cs, *name));
                                            valid_carrier_stores.push((cs, *name, *value));
                                            init_sites_of_prop
                                                .entry((cs, *name))
                                                .or_default()
                                                .extend(sites);
                                        } else {
                                            poisoned_carrier_props.insert((cs, *name));
                                        }
                                    }
                                    true
                                }
                            }
                            Op::DefineMethod {
                                object,
                                name,
                                func: mval,
                                ..
                            } if *object == ov && *mval != ov => {
                                if module.sym.resolve(*name) == Some("__proto__") {
                                    false
                                } else {
                                    for &cs in &cs_list {
                                        poisoned_carrier_props.insert((cs, *name));
                                    }
                                    true
                                }
                            }
                            Op::StorePropDyn { object, key, value }
                            | Op::StoreOwnPropDyn {
                                object, key, value, ..
                            } if *object == ov && *value != ov && *key != ov => {
                                if let Some(ksym) = const_string_sym(module, *key) {
                                    if matches!(
                                        module.sym.resolve(ksym),
                                        Some("__proto__" | "prototype")
                                    ) {
                                        false
                                    } else {
                                        let is_own_op =
                                            matches!(inst.op, Op::StoreOwnPropDyn { .. });
                                        for &cs in &cs_list {
                                            let prop_ok = is_own_op
                                                || matches!(
                                                    module.inst(cs).map(|i| &i.op),
                                                    Some(Op::AllocObject { .. })
                                                )
                                                || heritage_chain_clean_for_static(cs, ksym);
                                            if must_carrier[ov.index()] == ValLat::Const(cs)
                                                && prop_ok
                                                && let Some(sites) =
                                                    valid_carrier_init_sites(cs, iid)
                                            {
                                                has_carrier_init.insert((cs, ksym));
                                                valid_carrier_stores.push((cs, ksym, *value));
                                                init_sites_of_prop
                                                    .entry((cs, ksym))
                                                    .or_default()
                                                    .extend(sites);
                                            } else {
                                                poisoned_carrier_props.insert((cs, ksym));
                                            }
                                        }
                                        true
                                    }
                                } else if is_definitely_numeric_const(module, *key) {
                                    for &cs in &cs_list {
                                        indexed_mutated_carriers.insert(cs);
                                    }
                                    true
                                } else {
                                    false
                                }
                            }
                            Op::DeleteProp { object, key } if *object == ov && *key != ov => {
                                if let Some(ksym) = const_string_sym(module, *key) {
                                    for &cs in &cs_list {
                                        poisoned_carrier_props.insert((cs, ksym));
                                    }
                                    true
                                } else {
                                    false
                                }
                            }
                            Op::DefineGetterSetterByValue {
                                obj,
                                key,
                                getter,
                                setter,
                                ..
                            } if *obj == ov && *getter != ov && *setter != ov && *key != ov => {
                                if let Some(ksym) = const_string_sym(module, *key) {
                                    for &cs in &cs_list {
                                        poisoned_carrier_props.insert((cs, ksym));
                                    }
                                    true
                                } else {
                                    false
                                }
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
                            } => {
                                *callee == ov && this.is_none_or(|t| t != ov) && !args.contains(&ov)
                            }
                            Op::Call {
                                callee,
                                this,
                                args,
                                kind: CallKind::Direct | CallKind::Dynamic,
                            } if decorator_passthrough_calls.contains(&iid) => {
                                *callee != ov && *this != Some(ov) && args.as_slice() == [ov]
                            }
                            Op::Call {
                                callee,
                                this,
                                args,
                                kind: CallKind::Direct | CallKind::Dynamic,
                            } if closed_iife_wrappers.contains_key(callee) => {
                                let iife_fid = closed_iife_wrappers[callee];
                                if let Some(ifd) = module.func(iife_fid)
                                    && let Some(slots) = frame_slots_of(module, iife_fid)
                                {
                                    let formal_cap =
                                        ifd.params.len().saturating_sub(slots.implicit_count());
                                    let this_ok = *this != Some(ov) || slots.this_index().is_some();
                                    let args_ok = args
                                        .iter()
                                        .enumerate()
                                        .all(|(idx, &av)| av != ov || idx < formal_cap);
                                    *callee != ov && this_ok && args_ok
                                } else {
                                    false
                                }
                            }
                            Op::Call {
                                callee,
                                this: Some(this_arg),
                                args,
                                kind: CallKind::Direct | CallKind::Dynamic,
                            } if *this_arg == ov && *callee != ov && !args.contains(&ov) => {
                                let pcal = peel_movs_and_hole_checks(module, *callee);
                                if let Some(ValueDef::Inst(liid)) =
                                    module.value(pcal).map(|v| v.def)
                                    && let Some(Op::LoadProp { object: lobj, name }) =
                                        module.inst(liid).map(|i| &i.op)
                                {
                                    let plobj = peel_movs_and_hole_checks(module, *lobj);
                                    let pov = peel_movs_and_hole_checks(module, ov);
                                    let same_carrier_base = plobj == pov
                                        || (cs_list.len() == 1
                                            && must_carrier
                                                .get(plobj.index())
                                                .copied()
                                                .unwrap_or(ValLat::Poisoned)
                                                == ValLat::Const(cs_list[0]));
                                    same_carrier_base
                                        && cs_list.iter().all(|&cs| {
                                            static_methods_of_cls.get(&(cs, *name)).is_some_and(
                                                |mfids| {
                                                    !mfids.is_empty()
                                                        && mfids.iter().all(|&mfid| {
                                                            frame_slots_of(module, mfid).is_some()
                                                        })
                                                },
                                            )
                                        })
                                } else {
                                    false
                                }
                            }
                            _ => false,
                        };

                        if !safe {
                            for cs in cs_list {
                                disqualified_carriers.insert(cs);
                            }
                        }
                    }
                }
            }
        }
    }

    // 4. Solve constant-string values (`ValLat<Sym>`) to monotone fixed point.
    let mut str_state: Vec<ValLat<Sym>> = vec![ValLat::Poisoned; module.values.len()];
    for (vi, val) in module.values.iter().enumerate() {
        if let ValueDef::Const(cid) = val.def
            && let Some(Const::String(sym)) = module.consts.get(cid)
        {
            str_state[vi] = ValLat::Const(*sym);
        }
    }

    let mut sorted_str_iifes: Vec<(FuncId, Vec<InstId>)> = closed_iife_calls
        .iter()
        .map(|(&f, cs)| (f, cs.clone()))
        .collect();
    sorted_str_iifes.sort_unstable_by_key(|&(f, _)| f);
    for &(iife_fid, ref call_iids) in &sorted_str_iifes {
        if let Some(ifd) = module.func(iife_fid)
            && let Some(slots) = frame_slots_of(module, iife_fid)
        {
            for &pv in ifd.params.iter().skip(slots.implicit_count()) {
                str_state[pv.index()] = ValLat::Unvisited;
            }
        }
        for &ciid in call_iids {
            if let Some(r) = module.inst(ciid).and_then(|i| i.result) {
                str_state[r.index()] = ValLat::Unvisited;
            }
        }
    }

    let mut str_insts: Vec<(ClassId, InstId)> = Vec::new();
    for fd in &module.functions {
        if fd.is_external || fd.blocks.is_empty() {
            continue;
        }
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::LoadConst(cid) => {
                        if let Some(r) = inst.result
                            && let Some(Const::String(sym)) = module.consts.get(*cid)
                        {
                            str_state[r.index()] = ValLat::Const(*sym);
                        }
                    }
                    Op::Mov { .. }
                    | Op::ThrowUndefinedIfHole { .. }
                    | Op::ThrowUndefinedIfHoleWithName { .. }
                    | Op::Phi { .. }
                    | Op::GetLexVar { .. }
                    | Op::LoadModuleVar { .. }
                    | Op::LoadProp { .. }
                    | Op::LoadPropDyn { .. } => {
                        if let Some(r) = inst.result {
                            str_state[r.index()] = ValLat::Unvisited;
                            str_insts.push((fd.class_id, iid));
                        }
                    }
                    Op::PutLexVar { .. } | Op::StoreModuleVar { .. } => {
                        str_insts.push((fd.class_id, iid));
                    }
                    _ => {}
                }
            }
        }
    }

    let mut prop_str: HashMap<(InstId, Sym), ValLat<Sym>> = HashMap::new();
    for &cs in &carrier_sites {
        if disqualified_carriers.contains(&cs) {
            continue;
        }
        if let Some(Op::AllocObject { shape }) = module.inst(cs).map(|i| &i.op)
            && let Some(Const::ObjectLiteral { keys, values }) = module.consts.get(*shape)
        {
            for (&k_cid, &v_cid) in keys.iter().zip(values.iter()) {
                if let Some(Const::String(ksym)) = module.consts.get(k_cid) {
                    let inc = match module.consts.get(v_cid) {
                        Some(Const::String(vsym)) => ValLat::Const(*vsym),
                        _ => ValLat::Poisoned,
                    };
                    prop_str
                        .entry((cs, *ksym))
                        .or_insert(ValLat::Unvisited)
                        .join(inc);
                }
            }
        }
    }
    for &key in &poisoned_carrier_props {
        prop_str.insert(key, ValLat::Poisoned);
    }

    let mut lex_str: HashMap<(u32, u16), ValLat<Sym>> = HashMap::new();
    let mut mod_str: HashMap<ModuleSlotRef, ValLat<Sym>> = HashMap::new();

    let mut changed = true;
    let mut iter = 0usize;
    while changed && iter < 20 {
        changed = false;
        iter += 1;

        for &(cs, prop, val_id) in &valid_carrier_stores {
            if disqualified_carriers.contains(&cs) || poisoned_carrier_props.contains(&(cs, prop)) {
                continue;
            }
            let inc = str_state[val_id.index()];
            changed |= prop_str
                .entry((cs, prop))
                .or_insert(ValLat::Unvisited)
                .join(inc);
        }

        for &(iife_fid, ref call_iids) in &sorted_str_iifes {
            let Some(ifd) = module.func(iife_fid) else {
                continue;
            };
            let Some(slots) = frame_slots_of(module, iife_fid) else {
                continue;
            };
            let formal_base = slots.implicit_count();
            for (k, &pv) in ifd.params.iter().skip(formal_base).enumerate() {
                for &ciid in call_iids {
                    let inc = match module.inst(ciid).map(|i| &i.op) {
                        Some(Op::Call { args, .. }) => args
                            .get(k)
                            .map_or(ValLat::Poisoned, |&av| str_state[av.index()]),
                        _ => ValLat::Poisoned,
                    };
                    changed |= str_state[pv.index()].join(inc);
                }
            }
            let has_res = call_iids
                .iter()
                .any(|&ciid| module.inst(ciid).and_then(|i| i.result).is_some());
            if has_res {
                let mut ret_lat = ValLat::Unvisited;
                let mut saw_ret = false;
                for &b in &ifd.blocks {
                    let Some(bb) = module.block(b) else { continue };
                    for &riid in &bb.insts {
                        if let Some(Op::Return { value }) = module.inst(riid).map(|i| &i.op) {
                            saw_ret = true;
                            let inc = value.map_or(ValLat::Poisoned, |rv| str_state[rv.index()]);
                            let _ = ret_lat.join(inc);
                        }
                    }
                }
                if !saw_ret {
                    ret_lat = ValLat::Poisoned;
                }
                for &ciid in call_iids {
                    if let Some(cr) = module.inst(ciid).and_then(|i| i.result) {
                        changed |= str_state[cr.index()].join(ret_lat);
                    }
                }
            }
        }

        for &(class_id, iid) in &str_insts {
            let Some(inst) = module.inst(iid) else {
                continue;
            };
            match &inst.op {
                Op::Mov { src }
                | Op::ThrowUndefinedIfHole { value: src, .. }
                | Op::ThrowUndefinedIfHoleWithName { value: src, .. } => {
                    if let Some(r) = inst.result {
                        let inc = str_state[src.index()];
                        changed |= str_state[r.index()].join(inc);
                    }
                }
                Op::Phi { entries } => {
                    if let Some(r) = inst.result {
                        if entries.is_empty() {
                            changed |= str_state[r.index()].join(ValLat::Poisoned);
                        } else {
                            for (_, inc_v) in entries {
                                let inc = str_state[inc_v.index()];
                                changed |= str_state[r.index()].join(inc);
                            }
                        }
                    }
                }
                Op::PutLexVar {
                    slot, value, kind, ..
                } if *kind != LexEnvKind::Patch => {
                    let inc = str_state[value.index()];
                    for &eid in lex_env.env_ids_at(iid) {
                        changed |= lex_str
                            .entry((eid, *slot))
                            .or_insert(ValLat::Unvisited)
                            .join(inc);
                    }
                }
                Op::GetLexVar { slot, kind, .. } => {
                    if let Some(r) = inst.result {
                        let eids = lex_env.env_ids_at(iid);
                        let init_ok = tdz_guarded.contains(&r)
                            || same_block_lex_init.contains(&iid)
                            || eids
                                .iter()
                                .all(|&eid| init_lex_slots.contains(&(eid, *slot)));
                        if *kind == LexEnvKind::Patch
                            || unmapped_lex_puts.contains(&(class_id, lex_kind_tag(*kind), *slot))
                            || eids.is_empty()
                            || !init_ok
                            || eids.iter().any(|&eid| !has_lex_put.contains(&(eid, *slot)))
                        {
                            changed |= str_state[r.index()].join(ValLat::Poisoned);
                        } else {
                            for &eid in eids {
                                let inc = lex_str
                                    .get(&(eid, *slot))
                                    .copied()
                                    .unwrap_or(ValLat::Unvisited);
                                changed |= str_state[r.index()].join(inc);
                            }
                        }
                    }
                }
                Op::StoreModuleVar { index, value } => {
                    let sr = ModuleSlotRef {
                        class_id,
                        slot: *index,
                    };
                    let inc = str_state[value.index()];
                    changed |= mod_str.entry(sr).or_insert(ValLat::Unvisited).join(inc);
                }
                Op::LoadModuleVar { index, kind } => {
                    if let Some(r) = inst.result {
                        let slots: Vec<ModuleSlotRef> = if kind.is_local() {
                            vec![ModuleSlotRef {
                                class_id,
                                slot: *index,
                            }]
                        } else if let Some(t) = links.external_load(class_id, *index)
                            && !t.unresolved_external
                            && t.namespace_classes.is_empty()
                        {
                            t.slots.clone()
                        } else {
                            Vec::new()
                        };
                        let init_ok = tdz_guarded.contains(&r)
                            || (slots.iter().all(|sr| init_mod_slots.contains(sr))
                                && (!kind.is_local()
                                    || slots.iter().all(|&sr| local_mod_load_dominated(sr, iid))));
                        if slots.is_empty()
                            || !init_ok
                            || slots.iter().any(|sr| {
                                !has_mod_store.contains(sr)
                                    || poisoned_mod_classes.contains(&sr.class_id)
                            })
                        {
                            changed |= str_state[r.index()].join(ValLat::Poisoned);
                        } else {
                            for sr in slots {
                                let inc = mod_str.get(&sr).copied().unwrap_or(ValLat::Unvisited);
                                changed |= str_state[r.index()].join(inc);
                            }
                        }
                    }
                }
                Op::LoadProp { object, name } => {
                    if let Some(r) = inst.result {
                        let inc = if let Some(ns_inc) = ns_imports.eval_ns_str_load(
                            module,
                            links,
                            class_id,
                            iid,
                            r,
                            *object,
                            *name,
                            &tdz_guarded,
                            &init_mod_slots,
                            &has_mod_store,
                            &mod_str,
                            local_mod_load_dominated,
                        ) {
                            ns_inc
                        } else {
                            eval_carrier_prop_load(
                                module,
                                &must_carrier,
                                &disqualified_carriers,
                                &poisoned_carrier_props,
                                &indexed_mutated_carriers,
                                &has_carrier_init,
                                &init_sites_of_prop,
                                &init_cfgs,
                                &inst_pos,
                                &prop_str,
                                *object,
                                *name,
                                iid,
                            )
                        };
                        changed |= str_state[r.index()].join(inc);
                    }
                }
                Op::LoadPropDyn { object, key } => {
                    if let Some(r) = inst.result {
                        let inc = match const_string_sym(module, *key) {
                            Some(ksym) => eval_carrier_prop_load(
                                module,
                                &must_carrier,
                                &disqualified_carriers,
                                &poisoned_carrier_props,
                                &indexed_mutated_carriers,
                                &has_carrier_init,
                                &init_sites_of_prop,
                                &init_cfgs,
                                &inst_pos,
                                &prop_str,
                                *object,
                                ksym,
                                iid,
                            ),
                            None => ValLat::Poisoned,
                        };
                        changed |= str_state[r.index()].join(inc);
                    }
                }
                _ => {}
            }
        }
    }

    let mut const_str_vals = HashMap::new();
    for (vi, lat) in str_state.into_iter().enumerate() {
        if let ValLat::Const(sym) = lat {
            const_str_vals.insert(ValueId::new(vi as u32), sym);
        }
    }

    ConstStringAnalysis { const_str_vals }
}

fn is_valid_same_block_carrier_init(
    inst_pos: &[Option<(FuncId, BlockId, u32, bool)>],
    init_calls_before: &HashMap<InstId, u32>,
    cs: InstId,
    store_iid: InstId,
) -> bool {
    let Some((_, cs_bb, cs_ord, cs_in_init)) = inst_pos.get(cs.index()).copied().flatten() else {
        return false;
    };
    let Some((_, st_bb, st_ord, st_in_init)) = inst_pos.get(store_iid.index()).copied().flatten()
    else {
        return false;
    };
    cs_in_init
        && st_in_init
        && cs_bb == st_bb
        && st_ord > cs_ord
        && init_calls_before.get(&cs) == init_calls_before.get(&store_iid)
}

#[expect(
    clippy::too_many_arguments,
    reason = "evaluates one LoadProp/LoadPropDyn against precomputed carrier dominance and property lattices"
)]
fn eval_carrier_prop_load(
    module: &Module,
    must_carrier: &[ValLat<InstId>],
    disqualified_carriers: &HashSet<InstId>,
    poisoned_carrier_props: &HashSet<(InstId, Sym)>,
    indexed_mutated_carriers: &HashSet<InstId>,
    has_carrier_init: &HashSet<(InstId, Sym)>,
    init_sites_of_prop: &PropInitSitesMap,
    init_cfgs: &HashMap<FuncId, InitCfgInfo>,
    inst_pos: &[Option<(FuncId, BlockId, u32, bool)>],
    prop_str: &HashMap<(InstId, Sym), ValLat<Sym>>,
    object: ValueId,
    prop: Sym,
    load_iid: InstId,
) -> ValLat<Sym> {
    let ValLat::Const(cs) = must_carrier
        .get(object.index())
        .copied()
        .unwrap_or(ValLat::Poisoned)
    else {
        return ValLat::Poisoned;
    };
    if disqualified_carriers.contains(&cs)
        || poisoned_carrier_props.contains(&(cs, prop))
        || !has_carrier_init.contains(&(cs, prop))
        || matches!(
            module.sym.resolve(prop),
            Some("__proto__" | "prototype" | "constructor")
        )
        || (indexed_mutated_carriers.contains(&cs) && is_numeric_prop_sym(module, prop))
    {
        return ValLat::Poisoned;
    }
    if let Some(init_sites) = init_sites_of_prop.get(&(cs, prop))
        && let Some((ld_fn, ld_bb, ld_ord, _)) = inst_pos.get(load_iid.index()).copied().flatten()
    {
        for &(st_fn, st_bb, st_ord) in init_sites {
            if ld_fn == st_fn {
                let dom_ok = if ld_bb == st_bb {
                    ld_ord > st_ord
                } else {
                    init_cfgs
                        .get(&st_fn)
                        .is_some_and(|cfg| cfg.strictly_dominates_block(st_bb, ld_bb))
                };
                if !dom_ok {
                    return ValLat::Poisoned;
                }
            }
        }
    }
    prop_str
        .get(&(cs, prop))
        .copied()
        .unwrap_or(ValLat::Poisoned)
}
