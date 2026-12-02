//! Synthetic `#private` class-field, ArkUI `@Provide`, and Rung-2 lexical-slot
//! symbol namespaces (`PrivateFieldIndex`; `#97`) plus `NewLexEnv` escape-cone
//! queries (`#99`).

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

use erek_analysis::callgraph::func_or_lit_defines_prop;
use erek_analysis::dataflow::StaticLexEnvIndex;
use erek_analysis::dataflow::heap::{AllocSiteSet, FieldKey};
use erek_analysis::dataflow::ifds::CallGraphOracle;
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::cfg::{ExceptionHandlerMap, augmented_succs_throwing, block_succs, compute_rpo_with};
use erek_ir::{
    BlockId, CallKind, ClassId, Const, ConstId, EnvBase, FuncId, FunctionData, FunctionKind,
    InstId, LexEnvKind, Module, Op, Sym, ValueDef, ValueId,
};

use crate::fact::TaintFact;
use crate::names::call_base_value;
use crate::oracle::Oracle;

use super::{FuncBitSet, ParamBinding, SiteClass, TaintProblem, param_binding};

/// Synthetic symbol tag for `#private` class slots (`0x8000_0000..=0x9FFF_FFFF`).
pub(super) const PRIVATE_SYM_TAG: u32 = 0x8000_0000;
/// Synthetic symbol tag for ArkUI `@Provide` / `@Consume` aliases (`0xA000_0000..=0xBFFF_FFFF`).
pub(super) const PROVIDE_SYM_TAG: u32 = 0xA000_0000;
/// Synthetic symbol tag for Rung-2 `NewLexEnv` slots (`0xC000_0000..=0xC000_FFFF`).
pub(super) const LEX_SYM_TAG: u32 = 0xC000_0000;
/// Wildcard synthetic symbol for dynamic `globalThis[dynKey]` heap-escape seeds (`0xDFFF_FFFF`).
pub(super) const DYN_GLOBAL_ANY_SYM: Sym = Sym::new(LEX_SYM_TAG | 0x1FFF_FFFF);
/// Synthetic 28-bit symbol tag for ArkUI `AppStorage` channels (`0xE000_0000..=0xEFFF_FFFF`).
pub(super) const APP_STORAGE_SYM_TAG: u32 = 0xE000_0000;
/// Synthetic 28-bit symbol tag for ArkUI `LocalStorage` channels (`0xF000_0000..=0xFFFF_FFFF`).
pub(super) const LOCAL_STORAGE_SYM_TAG: u32 = 0xF000_0000;

/// Wildcard 29-bit lexical scope ID for unresolved `GetLexVar` / `PutLexVar` (`#97`).
pub(super) const LEX_ENV_WILDCARD_ID: u32 = 0x1FFF_FFFF;

/// Clamp a `u32` `StaticLexEnvIndex` scope ID into the non-wildcard 29-bit payload range.
#[inline]
pub(super) fn normalize_lex_env_id(eid: u32) -> u32 {
    eid.min(0x1FFF_FFFE)
}

#[inline]
pub(crate) fn is_synthetic_slot_sym(sym: Sym) -> bool {
    (sym.index() as u32) >= PRIVATE_SYM_TAG
}

#[inline]
pub(super) fn lex_slot_sym(slot: u16) -> Sym {
    Sym::new(LEX_SYM_TAG | u32::from(slot))
}

#[inline]
pub(super) fn extract_lex_slot(fact: &TaintFact) -> Option<u16> {
    match fact.fields.elements().first() {
        Some(&FieldKey::Named(sym)) if (sym.index() as u32) & 0xFFFF_0000 == LEX_SYM_TAG => {
            Some((sym.index() as u32 & 0xFFFF) as u16)
        }
        _ => None,
    }
}

/// Pre-indexed `Op::GetLexVar` readers across `active_funcs` plus whole-module
/// lexical-nesting children (`#99`).
pub(super) struct LexEnvReaderIndex {
    lex_children: Vec<Vec<FuncId>>,
    by_site_slot: HashMap<(InstId, u16), Vec<FuncId>>,
    by_site_any: HashMap<InstId, Vec<FuncId>>,
    imp_class_slot: HashMap<(Option<ClassId>, u16), Vec<FuncId>>,
    imp_class_any: HashMap<Option<ClassId>, Vec<FuncId>>,
    imp_all_slot: HashMap<u16, Vec<FuncId>>,
    imp_all_any: Vec<FuncId>,
    dirty_rung2_site_slots: HashSet<(InstId, u16)>,
    clean_rung2_slot_memo: std::cell::RefCell<super::DetHashMap<(InstId, u16), bool>>,
}

fn collect_const_method_refs(module: &Module, root_cid: ConstId, out: &mut Vec<FuncId>) {
    let mut stack = vec![root_cid];
    let mut seen: Vec<ConstId> = Vec::new();
    while let Some(cid) = stack.pop() {
        if seen.contains(&cid) || seen.len() >= 128 {
            continue;
        }
        seen.push(cid);
        match module.consts.get(cid) {
            Some(Const::MethodRef { func, .. }) => out.push(*func),
            Some(Const::ArrayLiteral(items)) => {
                for &ic in items {
                    stack.push(ic);
                }
            }
            Some(Const::ObjectLiteral { keys, values }) => {
                for &kc in keys {
                    stack.push(kc);
                }
                for &vc in values {
                    stack.push(vc);
                }
            }
            Some(Const::LiteralBufferRef(inner)) => stack.push(*inner),
            _ => {}
        }
    }
}

fn const_contains_method_ref(module: &Module, root_cid: ConstId) -> bool {
    let mut stack = vec![root_cid];
    let mut seen: Vec<ConstId> = Vec::new();
    while let Some(cid) = stack.pop() {
        if seen.contains(&cid) || seen.len() >= 128 {
            continue;
        }
        seen.push(cid);
        match module.consts.get(cid) {
            Some(Const::MethodRef { .. }) => return true,
            Some(Const::ArrayLiteral(items)) => {
                for &ic in items {
                    stack.push(ic);
                }
            }
            Some(Const::ObjectLiteral { keys, values }) => {
                for &kc in keys {
                    stack.push(kc);
                }
                for &vc in values {
                    stack.push(vc);
                }
            }
            Some(Const::LiteralBufferRef(inner)) => stack.push(*inner),
            _ => {}
        }
    }
    false
}

fn func_disqualifies_local_env_scope(module: &Module, fd: &FunctionData) -> bool {
    if matches!(
        fd.kind,
        FunctionKind::Generator | FunctionKind::AsyncGenerator
    ) {
        return true;
    }
    let mut ssa_env_vals: HashSet<ValueId> = HashSet::new();
    for &b in &fd.blocks {
        let Some(bb) = module.block(b) else { continue };
        for &iid in &bb.insts {
            let Some(inst) = module.inst(iid) else {
                continue;
            };
            match &inst.op {
                Op::CreateGenerator { .. }
                | Op::CreateAsyncGenerator { .. }
                | Op::DefineClass(_)
                | Op::DefineSendableClass(_)
                | Op::DefineMethod { .. }
                | Op::DefineGetterSetterByValue { .. } => return true,
                Op::LoadConst(cid) if const_contains_method_ref(module, *cid) => return true,
                Op::AllocObject { shape } if const_contains_method_ref(module, *shape) => {
                    return true;
                }
                Op::AllocArray { shape: Some(shape) }
                    if const_contains_method_ref(module, *shape) =>
                {
                    return true;
                }
                Op::NewLexEnv { .. } | Op::NewLexEnvWithName { .. } | Op::GetEnv { .. } => {
                    if let Some(rv) = inst.result {
                        ssa_env_vals.insert(rv);
                    }
                }
                _ => {}
            }
            let mut has_const_mref = false;
            inst.op.for_each_operand(|ov| {
                if !has_const_mref
                    && let Some(ValueDef::Const(cid)) = module.value(ov).map(|v| v.def)
                    && const_contains_method_ref(module, cid)
                {
                    has_const_mref = true;
                }
            });
            if has_const_mref {
                return true;
            }
        }
    }
    if !ssa_env_vals.is_empty() {
        let mut changed = true;
        while changed {
            changed = false;
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    let Some(rv) = inst.result else { continue };
                    let propagates = match &inst.op {
                        Op::Mov { src } => ssa_env_vals.contains(src),
                        Op::Phi { entries } => {
                            entries.iter().any(|(_, inc)| ssa_env_vals.contains(inc))
                        }
                        _ => false,
                    };
                    if propagates {
                        changed |= ssa_env_vals.insert(rv);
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
                    Op::Mov { .. }
                    | Op::Phi { .. }
                    | Op::GetEnv { .. }
                    | Op::GetLexVar { .. }
                    | Op::NewLexEnv { .. }
                    | Op::NewLexEnvWithName { .. } => {}
                    Op::PutLexVar { value, .. } => {
                        if ssa_env_vals.contains(value) {
                            return true;
                        }
                    }
                    Op::DefineFunc { captures, .. } => {
                        if captures.iter().any(|&(_, cv)| ssa_env_vals.contains(&cv)) {
                            return true;
                        }
                    }
                    _ => {
                        let mut escapes = false;
                        inst.op.for_each_operand(|ov| {
                            if ssa_env_vals.contains(&ov) {
                                escapes = true;
                            }
                        });
                        if escapes {
                            return true;
                        }
                    }
                }
            }
        }
    }
    false
}

fn is_pure_callback_gap_summary_name(name: &str) -> bool {
    matches!(
        name,
        "Promise.prototype.then"
            | "Promise.prototype.catch"
            | "Promise.prototype.finally"
            | "Array.prototype.forEach"
            | "Array.prototype.map"
            | "Array.prototype.filter"
            | "Array.prototype.some"
            | "Array.prototype.every"
            | "Array.prototype.find"
            | "Array.prototype.findIndex"
            | "Array.prototype.flatMap"
            | "Array.prototype.reduce"
            | "Array.prototype.reduceRight"
            | "Array.prototype.sort"
    )
}

/// Resolved lexical-environment sites (`NewLexEnv` / `NewLexEnvWithName`) and
/// completeness flag for an `EnvBase` + `level` query (`#107`).
#[derive(Clone, Debug, Default)]
pub(super) struct ResolvedLexEnvSites {
    pub(super) sites: AllocSiteSet,
    pub(super) has_unknown: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum LocalFrameItem {
    Inst(InstId),
    EntryPlus(FuncId, u16),
    Unknown,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct LocalFrameChain {
    frames: Vec<BTreeSet<LocalFrameItem>>,
    overflowed: bool,
}

impl LocalFrameChain {
    const MAX_DEPTH: usize = 32;

    fn seed_for_func(fid: FuncId) -> Self {
        let mut frames = Vec::with_capacity(Self::MAX_DEPTH);
        for d in (0..Self::MAX_DEPTH).rev() {
            frames.push(BTreeSet::from([LocalFrameItem::EntryPlus(fid, d as u16)]));
        }
        Self {
            frames,
            overflowed: false,
        }
    }

    fn push_inst(&mut self, iid: InstId) {
        self.frames
            .push(BTreeSet::from([LocalFrameItem::Inst(iid)]));
        if self.frames.len() > Self::MAX_DEPTH {
            let overflow = self.frames.len() - Self::MAX_DEPTH;
            for evicted in self.frames.drain(0..overflow) {
                if evicted.iter().any(|item| {
                    matches!(
                        item,
                        LocalFrameItem::Inst(_)
                            | LocalFrameItem::EntryPlus(_, 0)
                            | LocalFrameItem::Unknown
                    )
                }) {
                    self.overflowed = true;
                }
            }
        }
    }

    fn pop_frame(&mut self) {
        let _ = self.frames.pop();
        if self.overflowed {
            self.frames
                .insert(0, BTreeSet::from([LocalFrameItem::Unknown]));
        } else if self.frames.is_empty() {
            self.overflowed = true;
            self.frames.push(BTreeSet::from([LocalFrameItem::Unknown]));
        }
    }

    fn top(&self) -> Option<&BTreeSet<LocalFrameItem>> {
        self.frames.last()
    }

    fn join_into(&mut self, other: &Self) -> bool {
        if other.frames.is_empty() && !other.overflowed {
            return false;
        }
        if self.frames.is_empty() && !self.overflowed {
            *self = other.clone();
            return true;
        }
        let max_len = self.frames.len().max(other.frames.len());
        let mut merged = Vec::with_capacity(max_len);
        for from_top in (0..max_len).rev() {
            let mut set = BTreeSet::new();
            if from_top < self.frames.len() {
                set.extend(&self.frames[self.frames.len() - 1 - from_top]);
            } else if self.overflowed {
                set.insert(LocalFrameItem::Unknown);
            }
            if from_top < other.frames.len() {
                set.extend(&other.frames[other.frames.len() - 1 - from_top]);
            } else if other.overflowed {
                set.insert(LocalFrameItem::Unknown);
            }
            merged.push(set);
        }
        let next_overflowed = self.overflowed || other.overflowed;
        if self.frames != merged || self.overflowed != next_overflowed {
            self.frames = merged;
            self.overflowed = next_overflowed;
            true
        } else {
            false
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct LocalEnvStacks {
    plain: LocalFrameChain,
    sendable: LocalFrameChain,
    patch: LocalFrameChain,
}

impl LocalEnvStacks {
    fn seed_for_func(fid: FuncId) -> Self {
        Self {
            plain: LocalFrameChain::seed_for_func(fid),
            sendable: LocalFrameChain::seed_for_func(fid),
            patch: LocalFrameChain::seed_for_func(fid),
        }
    }

    fn chain(&self, kind: LexEnvKind) -> &LocalFrameChain {
        match kind {
            LexEnvKind::Plain => &self.plain,
            LexEnvKind::Sendable => &self.sendable,
            LexEnvKind::Patch => &self.patch,
        }
    }

    fn chain_mut(&mut self, kind: LexEnvKind) -> &mut LocalFrameChain {
        match kind {
            LexEnvKind::Plain => &mut self.plain,
            LexEnvKind::Sendable => &mut self.sendable,
            LexEnvKind::Patch => &mut self.patch,
        }
    }

    fn join_into(&mut self, other: &Self) -> bool {
        let c1 = self.plain.join_into(&other.plain);
        let c2 = self.sendable.join_into(&other.sendable);
        let c3 = self.patch.join_into(&other.patch);
        c1 || c2 || c3
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum ExplicitScopeKey {
    Inst(InstId),
    ImplicitFunc(FuncId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum EnvHopTask {
    Base {
        at_func: FuncId,
        at_inst: InstId,
        base: EnvBase,
        kind: LexEnvKind,
        hops: u16,
    },
    Value {
        val: ValueId,
        kind: LexEnvKind,
        hops: u16,
    },
    Inst {
        site: InstId,
        kind: LexEnvKind,
        hops: u16,
    },
    FuncEntry {
        fid: FuncId,
        kind: LexEnvKind,
        hops: u16,
    },
}

/// Whole-module explicit SSA lexical-environment resolver (`EnvBase::Value` +
/// `Op::GetEnv`; `#107`, `ADR-26`).
///
/// Zero-cost (`empty()`) when the module contains only `EnvBase::Current` and
/// zero `Op::GetEnv` instructions.
#[derive(Clone, Debug, Default)]
pub(super) struct ExplicitLexEnvIndex {
    has_explicit_ssa: bool,
    by_inst: HashMap<InstId, ResolvedLexEnvSites>,
    env_ids_by_inst: HashMap<InstId, Box<[u32]>>,
    non_site_env_insts: HashSet<InstId>,
    value_env_sites: HashSet<InstId>,
    non_lex_escaped_sites: HashSet<InstId>,
    extra_lex_children: HashMap<FuncId, Vec<FuncId>>,
}

impl ExplicitLexEnvIndex {
    pub(super) fn empty() -> Self {
        Self::default()
    }

    #[inline]
    pub(super) fn has_explicit_ssa(&self) -> bool {
        self.has_explicit_ssa
    }

    #[inline]
    pub(super) fn get(&self, inst: InstId) -> Option<&ResolvedLexEnvSites> {
        self.by_inst.get(&inst)
    }

    #[inline]
    pub(super) fn env_ids_at(&self, inst: InstId) -> &[u32] {
        self.env_ids_by_inst.get(&inst).map_or(&[], Box::as_ref)
    }

    #[inline]
    pub(super) fn has_non_site_env_at(&self, inst: InstId) -> bool {
        self.non_site_env_insts.contains(&inst)
    }

    #[inline]
    pub(super) fn uses_value_env_site(&self, site: InstId) -> bool {
        self.value_env_sites.contains(&site)
    }

    #[inline]
    pub(super) fn site_escapes_non_lex(&self, site: InstId) -> bool {
        self.non_lex_escaped_sites.contains(&site)
    }

    #[inline]
    pub(super) fn is_site_non_lex_escaped(&self, site: InstId) -> bool {
        self.site_escapes_non_lex(site)
    }

    #[inline]
    pub(super) fn extra_children_of(&self, owner: FuncId) -> &[FuncId] {
        self.extra_lex_children
            .get(&owner)
            .map_or(&[], Vec::as_slice)
    }

    pub(super) fn build(module: &Module, links: &ModuleLinkTable) -> Self {
        let has_explicit_ssa = module.insts.iter().any(|inst| match &inst.op {
            Op::GetEnv { .. } => true,
            Op::NewLexEnv { parent, .. } | Op::NewLexEnvWithName { parent, .. } => {
                parent.as_value().is_some()
            }
            Op::GetLexVar { env, .. } | Op::PutLexVar { env, .. } | Op::DefineFunc { env, .. } => {
                env.as_value().is_some()
            }
            _ => false,
        });
        if !has_explicit_ssa {
            return Self::empty();
        }

        let n_funcs = module.functions.len();
        let mut val_funcs: Vec<BTreeSet<FuncId>> = vec![BTreeSet::new(); module.values.len()];
        let mut copy_edges: Vec<Vec<ValueId>> = vec![Vec::new(); module.values.len()];
        let mut val_queue: VecDeque<ValueId> = VecDeque::new();

        for (vi, val) in module.values.iter().enumerate() {
            if let ValueDef::Const(cid) = val.def
                && let Some(Const::MethodRef { func, .. }) = module.consts.get(cid)
            {
                let vid = ValueId::new(vi as u32);
                val_funcs[vi].insert(*func);
                val_queue.push_back(vid);
            }
        }
        for fd in &module.functions {
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::DefineFunc { body, .. } => {
                            if let Some(res) = inst.result
                                && let Some(set) = val_funcs.get_mut(res.index())
                                && set.insert(*body)
                            {
                                val_queue.push_back(res);
                            }
                        }
                        Op::LoadConst(cid) => {
                            if let Some(Const::MethodRef { func, .. }) = module.consts.get(*cid)
                                && let Some(res) = inst.result
                                && let Some(set) = val_funcs.get_mut(res.index())
                                && set.insert(*func)
                            {
                                val_queue.push_back(res);
                            }
                        }
                        Op::Mov { src }
                        | Op::AllocClosure { func: src }
                        | Op::CreateGenerator { func: src }
                        | Op::CreateAsyncGenerator { func: src }
                        | Op::DefineMethod { func: src, .. } => {
                            if let Some(res) = inst.result
                                && let Some(outs) = copy_edges.get_mut(src.index())
                            {
                                outs.push(res);
                            }
                        }
                        Op::Phi { entries } => {
                            if let Some(res) = inst.result {
                                for (_, incoming) in entries {
                                    if let Some(outs) = copy_edges.get_mut(incoming.index()) {
                                        outs.push(res);
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        while let Some(v) = val_queue.pop_front() {
            let cur = val_funcs.get(v.index()).cloned().unwrap_or_default();
            if cur.is_empty() {
                continue;
            }
            let outs = copy_edges.get(v.index()).cloned().unwrap_or_default();
            for dst in outs {
                if let Some(dst_set) = val_funcs.get_mut(dst.index()) {
                    let before = dst_set.len();
                    dst_set.extend(cur.iter().copied());
                    if dst_set.len() > before {
                        val_queue.push_back(dst);
                    }
                }
            }
        }

        // Precompute `(creator_fid, creator_iid, env_base)` per function.
        let mut creators_of_func: Vec<Vec<(FuncId, InstId, EnvBase)>> = vec![Vec::new(); n_funcs];
        let mut const_funcs_buf: Vec<FuncId> = Vec::new();
        let mut push_creator = |child: FuncId, cfid: FuncId, ciid: InstId, cenv: EnvBase| {
            let ci = child.index();
            if ci < n_funcs && child != cfid {
                let list = &mut creators_of_func[ci];
                if !list.contains(&(cfid, ciid, cenv)) {
                    list.push((cfid, ciid, cenv));
                }
            }
        };
        for (fi, fd) in module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::DefineFunc { body, env, .. } => {
                            push_creator(*body, fid, iid, *env);
                        }
                        Op::DefineGetterSetterByValue { getter, setter, .. } => {
                            if let Some(fset) = val_funcs.get(getter.index()) {
                                for &cf in fset {
                                    push_creator(cf, fid, iid, EnvBase::Current);
                                }
                            }
                            if let Some(fset) = val_funcs.get(setter.index()) {
                                for &cf in fset {
                                    push_creator(cf, fid, iid, EnvBase::Current);
                                }
                            }
                        }
                        Op::DefineClass(cls) | Op::DefineSendableClass(cls) => {
                            push_creator(cls.ctor, fid, iid, EnvBase::Current);
                            const_funcs_buf.clear();
                            collect_const_method_refs(module, cls.members, &mut const_funcs_buf);
                            for &cf in &const_funcs_buf {
                                push_creator(cf, fid, iid, EnvBase::Current);
                            }
                        }
                        Op::LoadConst(cid) | Op::AllocObject { shape: cid } => {
                            const_funcs_buf.clear();
                            collect_const_method_refs(module, *cid, &mut const_funcs_buf);
                            for &cf in &const_funcs_buf {
                                push_creator(cf, fid, iid, EnvBase::Current);
                            }
                        }
                        Op::AllocArray { shape: Some(cid) } => {
                            const_funcs_buf.clear();
                            collect_const_method_refs(module, *cid, &mut const_funcs_buf);
                            for &cf in &const_funcs_buf {
                                push_creator(cf, fid, iid, EnvBase::Current);
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        // Precompute intraprocedural pre-instruction `EnvBase::Current` top frames.
        let mut pre_inst_stacks: HashMap<InstId, LocalEnvStacks> = HashMap::new();
        for (fi, fd) in module.functions.iter().enumerate() {
            if fd.blocks.is_empty() {
                continue;
            }
            let fid = FuncId::new(fi as u32);
            let exc_map = ExceptionHandlerMap::build(module, fid);
            let rpo = match fd.entry() {
                Some(entry) => compute_rpo_with(entry, &fd.blocks, |b| match &exc_map {
                    Some(em) => augmented_succs_throwing(module, em, b),
                    None => block_succs(module, b),
                }),
                None => continue,
            };
            if rpo.is_empty() {
                continue;
            }
            let mut block_to_idx: HashMap<BlockId, usize> = HashMap::with_capacity(rpo.len());
            for (bi, &b) in rpo.iter().enumerate() {
                block_to_idx.insert(b, bi);
            }
            let mut block_in = vec![LocalEnvStacks::default(); rpo.len()];
            block_in[0] = LocalEnvStacks::seed_for_func(fid);
            let mut in_work = vec![true; rpo.len()];
            let mut work: VecDeque<usize> = (0..rpo.len()).collect();
            while let Some(bi) = work.pop_front() {
                in_work[bi] = false;
                let b = rpo[bi];
                let mut state = block_in[bi].clone();
                let handlers: &[BlockId] = match &exc_map {
                    Some(em) => em.handlers_of(b),
                    None => &[],
                };
                if let Some(bb) = module.block(b) {
                    for &iid in &bb.insts {
                        let Some(inst) = module.inst(iid) else {
                            continue;
                        };
                        if !handlers.is_empty()
                            && !inst.op.is_phi()
                            && inst.op.effects_in(module).may_throw
                        {
                            for &hb in handlers {
                                if let Some(&hbi) = block_to_idx.get(&hb)
                                    && block_in[hbi].join_into(&state)
                                    && !in_work[hbi]
                                {
                                    in_work[hbi] = true;
                                    work.push_back(hbi);
                                }
                            }
                        }
                        match &inst.op {
                            Op::NewLexEnv {
                                parent: EnvBase::Current,
                                kind,
                                ..
                            } => {
                                state.chain_mut(*kind).push_inst(iid);
                            }
                            Op::NewLexEnvWithName {
                                parent: EnvBase::Current,
                                ..
                            } => {
                                state.chain_mut(LexEnvKind::Plain).push_inst(iid);
                            }
                            Op::PopLexEnv => {
                                state.chain_mut(LexEnvKind::Plain).pop_frame();
                            }
                            _ => {}
                        }
                    }
                }
                for sb in block_succs(module, b) {
                    if let Some(&sbi) = block_to_idx.get(&sb)
                        && block_in[sbi].join_into(&state)
                        && !in_work[sbi]
                    {
                        in_work[sbi] = true;
                        work.push_back(sbi);
                    }
                }
            }

            for (bi, &b) in rpo.iter().enumerate() {
                let mut state = block_in[bi].clone();
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    if matches!(
                        inst.op,
                        Op::NewLexEnv { .. }
                            | Op::NewLexEnvWithName { .. }
                            | Op::GetEnv { .. }
                            | Op::GetLexVar { .. }
                            | Op::PutLexVar { .. }
                            | Op::DefineFunc { .. }
                            | Op::DefineClass(_)
                            | Op::DefineSendableClass(_)
                            | Op::DefineGetterSetterByValue { .. }
                            | Op::LoadConst(_)
                            | Op::AllocObject { .. }
                            | Op::AllocArray { shape: Some(_) }
                            | Op::LoadPrivate { .. }
                            | Op::StorePrivate { .. }
                            | Op::DefinePrivate { .. }
                    ) {
                        pre_inst_stacks.insert(iid, state.clone());
                    }
                    match &inst.op {
                        Op::NewLexEnv {
                            parent: EnvBase::Current,
                            kind,
                            ..
                        } => {
                            state.chain_mut(*kind).push_inst(iid);
                        }
                        Op::NewLexEnvWithName {
                            parent: EnvBase::Current,
                            ..
                        } => {
                            state.chain_mut(LexEnvKind::Plain).push_inst(iid);
                        }
                        Op::PopLexEnv => {
                            state.chain_mut(LexEnvKind::Plain).pop_frame();
                        }
                        _ => {}
                    }
                }
            }
        }

        let solve_query = |init_task: EnvHopTask| -> (BTreeSet<ExplicitScopeKey>, bool, bool) {
            let mut out_keys: BTreeSet<ExplicitScopeKey> = BTreeSet::new();
            let mut has_unknown = false;
            let mut has_non_site_env = false;
            let mut visited: HashSet<EnvHopTask> = HashSet::new();
            let mut stack: Vec<EnvHopTask> = vec![init_task];
            let mut steps = 0usize;

            while let Some(task) = stack.pop() {
                if !visited.insert(task) {
                    continue;
                }
                steps += 1;
                if steps > 512 {
                    has_unknown = true;
                    has_non_site_env = true;
                    break;
                }
                match task {
                    EnvHopTask::Base {
                        at_func,
                        at_inst,
                        base,
                        kind,
                        hops,
                    } => match base {
                        EnvBase::Value(val) => {
                            stack.push(EnvHopTask::Value { val, kind, hops });
                        }
                        EnvBase::Current => {
                            if let Some(st) = pre_inst_stacks.get(&at_inst) {
                                let chain = st.chain(kind);
                                if let Some(top) = chain.top() {
                                    if top.is_empty() {
                                        has_unknown = true;
                                        has_non_site_env = true;
                                    } else {
                                        for &item in top {
                                            match item {
                                                LocalFrameItem::Inst(s) => {
                                                    stack.push(EnvHopTask::Inst {
                                                        site: s,
                                                        kind,
                                                        hops,
                                                    });
                                                }
                                                LocalFrameItem::EntryPlus(f, rem) => {
                                                    stack.push(EnvHopTask::FuncEntry {
                                                        fid: f,
                                                        kind,
                                                        hops: rem.saturating_add(hops),
                                                    });
                                                }
                                                LocalFrameItem::Unknown => {
                                                    has_unknown = true;
                                                    has_non_site_env = true;
                                                }
                                            }
                                        }
                                    }
                                } else {
                                    has_unknown = true;
                                    has_non_site_env = true;
                                }
                            } else {
                                stack.push(EnvHopTask::FuncEntry {
                                    fid: at_func,
                                    kind,
                                    hops,
                                });
                            }
                        }
                    },
                    EnvHopTask::Value { val, kind, hops } => {
                        let pv = crate::names::peel_movs_fast(module, val);
                        let Some(vinfo) = module.value(pv) else {
                            has_unknown = true;
                            continue;
                        };
                        match vinfo.def {
                            ValueDef::Inst(diid) => match module.inst(diid).map(|i| &i.op) {
                                Some(Op::NewLexEnv { .. } | Op::NewLexEnvWithName { .. }) => {
                                    stack.push(EnvHopTask::Inst {
                                        site: diid,
                                        kind,
                                        hops,
                                    });
                                }
                                Some(Op::GetEnv { env, level }) => {
                                    let Some(dfid) = links.inst_func(module, diid) else {
                                        has_unknown = true;
                                        continue;
                                    };
                                    stack.push(EnvHopTask::Base {
                                        at_func: dfid,
                                        at_inst: diid,
                                        base: *env,
                                        kind: LexEnvKind::Plain,
                                        hops: hops.saturating_add(*level),
                                    });
                                }
                                Some(Op::Phi { entries }) => {
                                    if entries.is_empty() {
                                        has_unknown = true;
                                    } else {
                                        for (_, inc) in entries.iter().rev() {
                                            stack.push(EnvHopTask::Value {
                                                val: *inc,
                                                kind,
                                                hops,
                                            });
                                        }
                                    }
                                }
                                _ => {
                                    has_unknown = true;
                                }
                            },
                            ValueDef::Param(_)
                            | ValueDef::Const(_)
                            | ValueDef::ExceptionParam(_) => {
                                has_unknown = true;
                            }
                        }
                    }
                    EnvHopTask::Inst { site, kind, hops } => {
                        if hops == 0 {
                            out_keys.insert(ExplicitScopeKey::Inst(site));
                        } else {
                            match module.inst(site).map(|i| &i.op) {
                                Some(
                                    Op::NewLexEnv { parent, .. }
                                    | Op::NewLexEnvWithName { parent, .. },
                                ) => {
                                    let Some(sfid) = links.inst_func(module, site) else {
                                        has_unknown = true;
                                        continue;
                                    };
                                    stack.push(EnvHopTask::Base {
                                        at_func: sfid,
                                        at_inst: site,
                                        base: *parent,
                                        kind,
                                        hops: hops - 1,
                                    });
                                }
                                _ => {
                                    has_unknown = true;
                                }
                            }
                        }
                    }
                    EnvHopTask::FuncEntry { fid, kind, hops } => {
                        if kind == LexEnvKind::Patch {
                            has_non_site_env = true;
                            if hops == 0 {
                                out_keys.insert(ExplicitScopeKey::ImplicitFunc(fid));
                            } else {
                                has_unknown = true;
                            }
                            continue;
                        }
                        let creators = creators_of_func
                            .get(fid.index())
                            .map_or(&[][..], Vec::as_slice);
                        if creators.is_empty() {
                            has_non_site_env = true;
                            if hops == 0 {
                                out_keys.insert(ExplicitScopeKey::ImplicitFunc(fid));
                            } else {
                                has_unknown = true;
                            }
                        } else {
                            for &(cfid, ciid, cenv) in creators.iter().rev() {
                                stack.push(EnvHopTask::Base {
                                    at_func: cfid,
                                    at_inst: ciid,
                                    base: cenv,
                                    kind,
                                    hops,
                                });
                            }
                        }
                    }
                }
            }
            if out_keys.is_empty() {
                has_unknown = true;
            }
            (out_keys, has_unknown, has_non_site_env)
        };

        let mut scope_key_to_id: BTreeMap<ExplicitScopeKey, u32> = BTreeMap::new();
        let mut intern_scope_key = |key: ExplicitScopeKey| -> u32 {
            if let Some(&id) = scope_key_to_id.get(&key) {
                return id;
            }
            let next = (scope_key_to_id.len() as u64).min(0x1FFF_FFFE) as u32;
            scope_key_to_id.insert(key, next);
            next
        };

        let mut by_inst: HashMap<InstId, ResolvedLexEnvSites> = HashMap::new();
        let mut env_ids_by_inst: HashMap<InstId, Box<[u32]>> = HashMap::new();
        let mut non_site_env_insts: HashSet<InstId> = HashSet::new();
        let mut value_env_sites: HashSet<InstId> = HashSet::new();
        let mut val_to_sites: HashMap<ValueId, BTreeSet<InstId>> = HashMap::new();

        for (fi, fd) in module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::NewLexEnv { .. } | Op::NewLexEnvWithName { .. } => {
                            if let Some(rv) = inst.result {
                                val_to_sites.entry(rv).or_default().insert(iid);
                            }
                        }
                        Op::GetEnv { env, level } => {
                            let (keys, query_has_unknown, has_non_site_env) =
                                solve_query(EnvHopTask::Base {
                                    at_func: fid,
                                    at_inst: iid,
                                    base: *env,
                                    kind: LexEnvKind::Plain,
                                    hops: *level,
                                });
                            let mut sites = AllocSiteSet::new();
                            for &k in &keys {
                                if let ExplicitScopeKey::Inst(s) = k {
                                    sites.insert(s);
                                    value_env_sites.insert(s);
                                }
                            }
                            if let Some(rv) = inst.result {
                                let entry = val_to_sites.entry(rv).or_default();
                                for s in sites.iter() {
                                    entry.insert(s);
                                }
                            }
                            if has_non_site_env {
                                non_site_env_insts.insert(iid);
                            }
                            let sites_has_unknown =
                                query_has_unknown || has_non_site_env || sites.is_empty();
                            by_inst.insert(
                                iid,
                                ResolvedLexEnvSites {
                                    sites,
                                    has_unknown: sites_has_unknown,
                                },
                            );
                        }
                        Op::GetLexVar {
                            env, level, kind, ..
                        }
                        | Op::PutLexVar {
                            env, level, kind, ..
                        } => {
                            let (keys, query_has_unknown, has_non_site_env) =
                                solve_query(EnvHopTask::Base {
                                    at_func: fid,
                                    at_inst: iid,
                                    base: *env,
                                    kind: *kind,
                                    hops: *level,
                                });
                            let mut sites = AllocSiteSet::new();
                            let mut ids: Vec<u32> = Vec::with_capacity(keys.len());
                            for &k in &keys {
                                match k {
                                    ExplicitScopeKey::Inst(s) => {
                                        sites.insert(s);
                                        if env.as_value().is_some() {
                                            value_env_sites.insert(s);
                                        }
                                    }
                                    ExplicitScopeKey::ImplicitFunc(_) => {}
                                }
                                let id = intern_scope_key(k);
                                if !ids.contains(&id) {
                                    ids.push(id);
                                }
                            }
                            if !ids.is_empty() && !query_has_unknown {
                                env_ids_by_inst.insert(iid, ids.into_boxed_slice());
                            }
                            if has_non_site_env {
                                non_site_env_insts.insert(iid);
                            }
                            let sites_has_unknown =
                                query_has_unknown || has_non_site_env || sites.is_empty();
                            by_inst.insert(
                                iid,
                                ResolvedLexEnvSites {
                                    sites,
                                    has_unknown: sites_has_unknown,
                                },
                            );
                        }
                        Op::LoadPrivate { level, .. }
                        | Op::StorePrivate { level, .. }
                        | Op::DefinePrivate { level, .. } => {
                            let (keys, query_has_unknown, has_non_site_env) =
                                solve_query(EnvHopTask::Base {
                                    at_func: fid,
                                    at_inst: iid,
                                    base: EnvBase::Current,
                                    kind: LexEnvKind::Plain,
                                    hops: *level,
                                });
                            let mut sites = AllocSiteSet::new();
                            for &k in &keys {
                                if let ExplicitScopeKey::Inst(s) = k {
                                    sites.insert(s);
                                }
                            }
                            if has_non_site_env {
                                non_site_env_insts.insert(iid);
                            }
                            let sites_has_unknown =
                                query_has_unknown || has_non_site_env || sites.is_empty();
                            by_inst.insert(
                                iid,
                                ResolvedLexEnvSites {
                                    sites,
                                    has_unknown: sites_has_unknown,
                                },
                            );
                        }
                        _ => {}
                    }
                }
            }
        }

        // Propagate `val_to_sites` across `Mov` and `Phi` to detect non-lexical SSA escapes
        // and cross-function `DefineFunc { env: EnvBase::Value(..) }` lexical children.
        if !val_to_sites.is_empty() {
            let mut copy_q: VecDeque<ValueId> = val_to_sites.keys().copied().collect();
            let mut ssa_copy_outs: HashMap<ValueId, Vec<ValueId>> = HashMap::new();
            for fd in &module.functions {
                for &b in &fd.blocks {
                    let Some(bb) = module.block(b) else { continue };
                    for &iid in &bb.insts {
                        let Some(inst) = module.inst(iid) else {
                            continue;
                        };
                        let Some(rv) = inst.result else { continue };
                        match &inst.op {
                            Op::Mov { src } => {
                                ssa_copy_outs.entry(*src).or_default().push(rv);
                            }
                            Op::Phi { entries } => {
                                for (_, inc) in entries {
                                    ssa_copy_outs.entry(*inc).or_default().push(rv);
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            while let Some(v) = copy_q.pop_front() {
                let Some(cur_sites) = val_to_sites.get(&v).cloned() else {
                    continue;
                };
                if let Some(outs) = ssa_copy_outs.get(&v) {
                    for &dst in outs {
                        let dst_set = val_to_sites.entry(dst).or_default();
                        let before = dst_set.len();
                        dst_set.extend(cur_sites.iter().copied());
                        if dst_set.len() > before {
                            copy_q.push_back(dst);
                        }
                    }
                }
            }
        }

        let mut non_lex_escaped_sites: HashSet<InstId> = HashSet::new();
        let mut extra_lex_children: HashMap<FuncId, Vec<FuncId>> = HashMap::new();
        if !val_to_sites.is_empty() {
            for (fi, fd) in module.functions.iter().enumerate() {
                let fid = FuncId::new(fi as u32);
                for &b in &fd.blocks {
                    let Some(bb) = module.block(b) else { continue };
                    for &iid in &bb.insts {
                        let Some(inst) = module.inst(iid) else {
                            continue;
                        };
                        match &inst.op {
                            Op::Mov { .. }
                            | Op::Phi { .. }
                            | Op::GetEnv { .. }
                            | Op::GetLexVar { .. } => {}
                            Op::NewLexEnv { parent, .. } | Op::NewLexEnvWithName { parent, .. } => {
                                if let EnvBase::Value(ev) = parent
                                    && let Some(sites) = val_to_sites.get(ev)
                                {
                                    value_env_sites.extend(sites.iter().copied());
                                }
                            }
                            Op::PutLexVar { env, value, .. } => {
                                if let EnvBase::Value(ev) = env
                                    && let Some(sites) = val_to_sites.get(ev)
                                {
                                    value_env_sites.extend(sites.iter().copied());
                                }
                                if let Some(sites) = val_to_sites.get(value) {
                                    non_lex_escaped_sites.extend(sites.iter().copied());
                                }
                            }
                            Op::DefineFunc {
                                body,
                                env,
                                captures,
                                ..
                            } => {
                                if let EnvBase::Value(ev) = env
                                    && let Some(sites) = val_to_sites.get(ev)
                                {
                                    for &s in sites {
                                        value_env_sites.insert(s);
                                        if let Some(owner_f) = links.inst_func(module, s)
                                            && owner_f != *body
                                            && owner_f != fid
                                        {
                                            let ch = extra_lex_children.entry(owner_f).or_default();
                                            if !ch.contains(body) {
                                                ch.push(*body);
                                            }
                                        }
                                    }
                                }
                                for &(_, cv) in captures {
                                    if let Some(sites) = val_to_sites.get(&cv) {
                                        non_lex_escaped_sites.extend(sites.iter().copied());
                                    }
                                }
                            }
                            _ => {
                                inst.op.for_each_operand(|ov| {
                                    if let Some(sites) = val_to_sites.get(&ov) {
                                        non_lex_escaped_sites.extend(sites.iter().copied());
                                    }
                                });
                            }
                        }
                    }
                }
            }
        }
        value_env_sites.extend(non_lex_escaped_sites.iter().copied());

        Self {
            has_explicit_ssa: true,
            by_inst,
            env_ids_by_inst,
            non_site_env_insts,
            value_env_sites,
            non_lex_escaped_sites,
            extra_lex_children,
        }
    }
}

/// Pre-indexed canonical synthetic [`Sym`]s for `#private` class fields
/// (`LoadPrivate`, `StorePrivate`, `DefinePrivate`), keyed by
/// `(Option<NewLexEnv InstId>, owning ClassId, slot)` so private fields never
/// collide with string property names or across distinct private slots.
pub(super) struct PrivateFieldIndex {
    by_inst: HashMap<InstId, Vec<Sym>>,
}

impl PrivateFieldIndex {
    pub(super) fn build(
        module: &Module,
        links: &ModuleLinkTable,
        lex_env: &StaticLexEnvIndex,
        explicit_lex_env: &ExplicitLexEnvIndex,
    ) -> Self {
        let mut key_to_sym: BTreeMap<(Option<InstId>, ClassId, u16), Sym> = BTreeMap::new();
        let mut next_priv = 0u32;
        let mut intern_priv = |key: (Option<InstId>, ClassId, u16)| -> Sym {
            if let Some(&s) = key_to_sym.get(&key) {
                return s;
            }
            let sym = Sym::new(PRIVATE_SYM_TAG | (next_priv & 0x1FFF_FFFF));
            next_priv += 1;
            key_to_sym.insert(key, sym);
            sym
        };

        let mut by_inst: HashMap<InstId, Vec<Sym>> = HashMap::new();
        for (fi, fd) in module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            let cid = links.func_class(fid).unwrap_or(fd.class_id);
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    let (Op::LoadPrivate { slot, .. }
                    | Op::StorePrivate { slot, .. }
                    | Op::DefinePrivate { slot, .. }) = &inst.op
                    else {
                        continue;
                    };
                    let sites = lex_env.explicit_sites_at(iid);
                    let mut syms = Vec::new();
                    for &s in sites {
                        let sym = intern_priv((Some(s), cid, *slot));
                        if !syms.contains(&sym) {
                            syms.push(sym);
                        }
                    }
                    if let Some(exp) = explicit_lex_env.get(iid) {
                        for s in exp.sites.iter() {
                            let sym = intern_priv((Some(s), cid, *slot));
                            if !syms.contains(&sym) {
                                syms.push(sym);
                            }
                        }
                    }
                    if syms.is_empty() {
                        syms.push(intern_priv((None, cid, *slot)));
                    }
                    by_inst.insert(iid, syms);
                }
            }
        }
        Self { by_inst }
    }

    pub(super) fn empty() -> Self {
        Self {
            by_inst: HashMap::new(),
        }
    }

    #[inline]
    pub(super) fn syms_at(&self, inst: InstId) -> &[Sym] {
        self.by_inst.get(&inst).map_or(&[], Vec::as_slice)
    }
}

impl<'m> TaintProblem<'m> {
    #[inline]
    pub(super) fn is_env_alloc_site(&self, site: InstId) -> bool {
        matches!(
            self.module.inst(site).map(|i| &i.op),
            Some(Op::NewLexEnv { .. } | Op::NewLexEnvWithName { .. })
        ) || self.oracle.borrow().is_env_site(site)
    }

    #[inline]
    pub(super) fn lex_env_ids_at(&self, inst: InstId) -> &[u32] {
        if self.explicit_lex_env.has_explicit_ssa() {
            return self.explicit_lex_env.env_ids_at(inst);
        }
        self.static_lex_env.env_ids_at(inst)
    }

    /// Resolve `NewLexEnv` / `NewLexEnvWithName` allocation sites and completeness
    /// for `(iid, env, level)` across `Oracle::lex_env_at`, `StaticLexEnvIndex`,
    /// `ExplicitLexEnvIndex`, and Rung-2 SSA points-to (`#107`).
    pub(super) fn resolve_lex_env_sites(
        &self,
        iid: InstId,
        env: EnvBase,
        level: u16,
    ) -> ResolvedLexEnvSites {
        if !self.explicit_lex_env.has_explicit_ssa() && matches!(env, EnvBase::Current) {
            if let Some(info) = self.oracle.borrow().lex_env_at(iid, level) {
                if !info.has_unknown && !info.sites.is_empty() {
                    return ResolvedLexEnvSites {
                        sites: info.sites,
                        has_unknown: false,
                    };
                }
                let mut sites = info.sites;
                let static_sites = self.static_lex_env.explicit_sites_at(iid);
                for &s in static_sites {
                    sites.insert(s);
                }
                return ResolvedLexEnvSites {
                    has_unknown: sites.is_empty(),
                    sites,
                };
            }
            let static_sites = self.static_lex_env.explicit_sites_at(iid);
            let mut sites = AllocSiteSet::new();
            for &s in static_sites {
                sites.insert(s);
            }
            return ResolvedLexEnvSites {
                has_unknown: sites.is_empty(),
                sites,
            };
        }

        let mut sites = AllocSiteSet::new();
        let mut has_unknown = true;
        let exp_opt = self.explicit_lex_env.get(iid);
        let non_site = self.explicit_lex_env.has_non_site_env_at(iid);
        if let Some(exp) = exp_opt {
            sites.union_with(&exp.sites);
            has_unknown = exp.has_unknown;
        }
        match env {
            EnvBase::Current => {
                if let Some(info) = self.oracle.borrow().lex_env_at(iid, level) {
                    if !info.has_unknown
                        && !info.sites.is_empty()
                        && !non_site
                        && exp_opt.is_none_or(|e| !e.has_unknown)
                    {
                        let mut merged = info.sites;
                        merged.union_with(&sites);
                        return ResolvedLexEnvSites {
                            sites: merged,
                            has_unknown: false,
                        };
                    }
                    sites.union_with(&info.sites);
                }
                for &s in self.static_lex_env.explicit_sites_at(iid) {
                    sites.insert(s);
                }
                if !sites.is_empty() && exp_opt.is_none() && !non_site {
                    has_unknown = false;
                }
            }
            EnvBase::Value(ev) => {
                if level == 0 && !self.in_path_replay {
                    let (known, r2_scanned, r0_info) = {
                        let oracle = self.oracle.borrow();
                        (
                            oracle.known_sites_at(ev, iid),
                            oracle.rung2_scanned_concrete_sites(ev),
                            oracle.site_info_at(ev, iid),
                        )
                    };
                    for s in known.iter() {
                        if self.is_env_alloc_site(s) {
                            sites.insert(s);
                        }
                    }
                    if let Some(ref sc) = r2_scanned {
                        let mut any_env = false;
                        for s in sc.iter() {
                            if self.is_env_alloc_site(s) {
                                sites.insert(s);
                                any_env = true;
                            }
                        }
                        if any_env && !r0_info.has_unknown && !non_site {
                            has_unknown = false;
                        }
                    }
                    if let Some(cs) = self.closed_param_sites(ev) {
                        let mut all_env = !cs.is_empty();
                        for s in cs.iter() {
                            if self.is_env_alloc_site(s) {
                                sites.insert(s);
                            } else {
                                all_env = false;
                            }
                        }
                        if all_env && !non_site {
                            has_unknown = false;
                        }
                    }
                }
            }
        }
        if sites.is_empty() || non_site {
            has_unknown = true;
        }
        ResolvedLexEnvSites { sites, has_unknown }
    }

    /// Whether `PutLexVar` at `iid` with `(env, sites)` should emit `Heap(env_site)`
    /// slot facts (always on Rung 2; also on Rung 0/1 when `env` is `EnvBase::Value`
    /// or targets an explicit SSA-captured `NewLexEnv` site; `#107`).
    #[inline]
    pub(super) fn should_emit_heap_for_lex_put(
        &self,
        env: EnvBase,
        sites: &AllocSiteSet,
        is_rung2: bool,
    ) -> bool {
        if sites.is_empty() {
            return false;
        }
        is_rung2
            || env.as_value().is_some()
            || (self.explicit_lex_env.has_explicit_ssa()
                && sites
                    .iter()
                    .any(|s| self.explicit_lex_env.uses_value_env_site(s)))
    }

    pub(super) fn func_may_hold_env_site(&self, func: FuncId, site: InstId) -> bool {
        if !self.is_env_alloc_site(site) {
            return false;
        }
        if self.in_path_replay || self.explicit_lex_env.site_escapes_non_lex(site) {
            return true;
        }
        let Some(owner) = self.links.inst_func(self.module, site) else {
            return true;
        };
        if self.is_func_main_0_site(site) || Some(owner) == self.harness.fid || func == owner {
            return true;
        }
        self.lexical_descendants_of(owner).get(func.index())
    }

    #[inline]
    pub(super) fn is_get_lex_var_imprecise(
        &self,
        iid: InstId,
        env: EnvBase,
        level: u16,
        is_rung2: bool,
    ) -> bool {
        if env.as_value().is_some() || self.explicit_lex_env.has_explicit_ssa() {
            let res = self.resolve_lex_env_sites(iid, env, level);
            return res.has_unknown || res.sites.is_empty();
        }
        if !is_rung2 {
            return true;
        }
        self.oracle
            .borrow()
            .lex_env_at(iid, level)
            .is_none_or(|e| e.has_unknown || e.sites.is_empty())
            && self.static_lex_env.explicit_sites_at(iid).is_empty()
    }

    pub(super) fn ensure_lex_env_reader_index(&self) {
        if self.lex_env_reader_index.borrow().is_some() {
            return;
        }
        let is_rung2 = matches!(*self.oracle.borrow(), Oracle::Rung2(..));
        let has_r2_closed = self.oracle.borrow().has_rung2_closed_dispatch();
        let multi_esm = self.links.has_multi_record_esm();
        let mut by_site_slot: HashMap<(InstId, u16), Vec<FuncId>> = HashMap::new();
        let mut by_site_any: HashMap<InstId, Vec<FuncId>> = HashMap::new();
        let mut imp_class_slot: HashMap<(Option<ClassId>, u16), Vec<FuncId>> = HashMap::new();
        let mut imp_class_any: HashMap<Option<ClassId>, Vec<FuncId>> = HashMap::new();
        let mut imp_all_slot: HashMap<u16, Vec<FuncId>> = HashMap::new();
        let mut imp_all_any: Vec<FuncId> = Vec::new();
        let mut dirty_rung2_site_slots: HashSet<(InstId, u16)> = HashSet::new();

        fn push_dedup<K: Eq + std::hash::Hash>(
            map: &mut HashMap<K, Vec<FuncId>>,
            key: K,
            fid: FuncId,
        ) {
            let list = map.entry(key).or_default();
            if list.last() != Some(&fid) {
                list.push(fid);
            }
        }

        let n_funcs = self.module.functions.len();
        let mut lex_children: Vec<Vec<FuncId>> = vec![Vec::new(); n_funcs];
        for (fi, f) in self.module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            if Some(fid) == self.harness.fid || f.blocks.is_empty() {
                continue;
            }
            let mut children: Vec<FuncId> = Vec::new();
            for &b in &f.blocks {
                let Some(bb) = self.module.block(b) else {
                    continue;
                };
                for &iid in &bb.insts {
                    let Some(inst) = self.module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::DefineFunc { body, .. } => children.push(*body),
                        Op::LoadConst(cid) => {
                            collect_const_method_refs(self.module, *cid, &mut children);
                        }
                        Op::DefineClass(cls) | Op::DefineSendableClass(cls) => {
                            children.push(cls.ctor);
                            collect_const_method_refs(self.module, cls.members, &mut children);
                        }
                        Op::AllocObject { shape } => {
                            collect_const_method_refs(self.module, *shape, &mut children);
                        }
                        Op::AllocArray { shape: Some(shape) } => {
                            collect_const_method_refs(self.module, *shape, &mut children);
                        }
                        _ => {}
                    }
                    inst.op.for_each_operand(|ov| {
                        if let Some(ValueDef::Const(cid)) = self.module.value(ov).map(|v| v.def) {
                            collect_const_method_refs(self.module, cid, &mut children);
                        }
                    });
                }
            }
            for &extra_c in self.explicit_lex_env.extra_children_of(fid) {
                children.push(extra_c);
            }
            children.retain(|&c| c != fid && Some(c) != self.harness.fid && c.index() < n_funcs);
            children.sort_unstable();
            children.dedup();
            lex_children[fi] = children;
        }

        for (fi, f) in self.module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            if Some(fid) == self.harness.fid || f.blocks.is_empty() || !self.active_funcs.get(fi) {
                continue;
            }
            let f_cid_opt = self.links.func_class(fid);
            for &b in &f.blocks {
                let Some(bb) = self.module.block(b) else {
                    continue;
                };
                for &iid in &bb.insts {
                    let Some(inst) = self.module.inst(iid) else {
                        continue;
                    };
                    let Op::GetLexVar {
                        env,
                        level,
                        slot: gslot,
                        ..
                    } = &inst.op
                    else {
                        continue;
                    };
                    let resolved = self.resolve_lex_env_sites(iid, *env, *level);
                    for s in resolved.sites.iter() {
                        push_dedup(&mut by_site_slot, (s, *gslot), fid);
                        push_dedup(&mut by_site_any, s, fid);
                    }
                    if has_r2_closed {
                        let ga_clean = !resolved.has_unknown && !resolved.sites.is_empty();
                        if ga_clean {
                            let res_scanned = inst.result.is_none_or(|gr| {
                                self.oracle
                                    .borrow()
                                    .rung2_scanned_concrete_sites(gr)
                                    .is_some()
                            });
                            if !res_scanned {
                                for s in resolved.sites.iter() {
                                    dirty_rung2_site_slots.insert((s, *gslot));
                                }
                            }
                        } else if !resolved.sites.is_empty() {
                            for s in resolved.sites.iter() {
                                dirty_rung2_site_slots.insert((s, *gslot));
                            }
                        }
                    }
                    if self.is_get_lex_var_imprecise(iid, *env, *level, is_rung2) {
                        if multi_esm {
                            push_dedup(&mut imp_class_slot, (f_cid_opt, *gslot), fid);
                            push_dedup(&mut imp_class_any, f_cid_opt, fid);
                        } else {
                            push_dedup(&mut imp_all_slot, *gslot, fid);
                            if imp_all_any.last() != Some(&fid) {
                                imp_all_any.push(fid);
                            }
                        }
                    }
                }
            }
        }
        *self.lex_env_reader_index.borrow_mut() = Some(LexEnvReaderIndex {
            lex_children,
            by_site_slot,
            by_site_any,
            imp_class_slot,
            imp_class_any,
            imp_all_slot,
            imp_all_any,
            dirty_rung2_site_slots,
            clean_rung2_slot_memo: std::cell::RefCell::new(super::DetHashMap::default()),
        });
    }

    pub(super) fn is_lex_slot_rung2_clean(&self, env_site: InstId, slot: u16) -> bool {
        if self.in_path_replay || !self.oracle.borrow().has_rung2_closed_dispatch() {
            return false;
        }
        if !matches!(
            self.module.inst(env_site).map(|i| &i.op),
            Some(Op::NewLexEnv { .. } | Op::NewLexEnvWithName { .. })
        ) {
            return false;
        }
        self.ensure_lex_env_reader_index();
        {
            let idx_b = self.lex_env_reader_index.borrow();
            if let Some(idx) = idx_b.as_ref()
                && let Some(&cached) = idx.clean_rung2_slot_memo.borrow().get(&(env_site, slot))
            {
                return cached;
            }
        }
        let ans = {
            let idx_b = self.lex_env_reader_index.borrow();
            if let Some(idx) = idx_b.as_ref() {
                if idx.dirty_rung2_site_slots.contains(&(env_site, slot)) {
                    false
                } else {
                    let cand_imprecise: Option<Vec<FuncId>> = if self.links.has_multi_record_esm() {
                        let cid = self.links.inst_class(self.module, env_site);
                        idx.imp_class_slot.get(&(cid, slot)).cloned()
                    } else {
                        idx.imp_all_slot.get(&slot).cloned()
                    };
                    drop(idx_b);
                    !cand_imprecise.is_some_and(|funcs| {
                        funcs
                            .into_iter()
                            .any(|f| self.func_may_hold_env_site(f, env_site))
                    })
                }
            } else {
                false
            }
        };
        let idx_b = self.lex_env_reader_index.borrow();
        if let Some(idx) = idx_b.as_ref() {
            idx.clean_rung2_slot_memo
                .borrow_mut()
                .insert((env_site, slot), ans);
        }
        ans
    }

    pub(super) fn lexical_descendants_of(&self, owner: FuncId) -> FuncBitSet {
        if let Some(cached) = self.lex_descendants_memo.borrow().get(&owner) {
            return cached.clone();
        }
        self.ensure_lex_env_reader_index();
        let n_funcs = self.module.functions.len();
        let mut desc = FuncBitSet::new(n_funcs);
        {
            let idx_borrow = self.lex_env_reader_index.borrow();
            if let Some(idx) = idx_borrow.as_ref() {
                let mut queue = VecDeque::new();
                if let Some(ch) = idx.lex_children.get(owner.index()) {
                    for &c in ch {
                        if c != owner && c.index() < n_funcs && desc.set(c.index()) {
                            queue.push_back(c);
                        }
                    }
                }
                while let Some(cur) = queue.pop_front() {
                    if let Some(ch) = idx.lex_children.get(cur.index()) {
                        for &c in ch {
                            if c != owner && c.index() < n_funcs && desc.set(c.index()) {
                                queue.push_back(c);
                            }
                        }
                    }
                }
            }
        }
        self.lex_descendants_memo
            .borrow_mut()
            .insert(owner, desc.clone());
        desc
    }

    pub(super) fn owner_local_env_call_scope(&self, owner: FuncId) -> Option<FuncBitSet> {
        if self.in_path_replay {
            return None;
        }
        let n_funcs = self.module.functions.len();
        if owner.index() >= n_funcs
            || self.func_is_main_0.get(owner.index())
            || Some(owner) == self.harness.fid
        {
            return None;
        }
        if let Some(cached) = self.owner_local_env_scope_memo.borrow().get(&owner) {
            return cached.clone();
        }
        let ans = self.owner_local_env_call_scope_uncached(owner);
        self.owner_local_env_scope_memo
            .borrow_mut()
            .insert(owner, ans.clone());
        ans
    }

    fn owner_local_env_call_scope_uncached(&self, owner: FuncId) -> Option<FuncBitSet> {
        const MAX_CALL_DEPTH: u8 = 5;
        const MAX_VISITED_FUNCS: usize = 64;

        let n_funcs = self.module.functions.len();
        let fd_owner = self.module.func(owner)?;
        if func_disqualifies_local_env_scope(self.module, fd_owner) {
            return None;
        }
        self.ensure_lex_env_reader_index();
        let desc = self.lexical_descendants_of(owner);
        if desc.is_empty() {
            return Some(FuncBitSet::new(n_funcs));
        }

        // Verify every lexical descendant `d` (including nested render closures inside
        // `observeComponentCreation2` / `ifElseBranchUpdateFunction` / `forEachUpdateFunction`)
        // is bounded in count, non-generator/non-class, and does not read its own N66
        // `params[0]` (`funcObj`).
        let mut desc_vec: Vec<FuncId> = Vec::new();
        for d_idx in 0..n_funcs {
            if !desc.get(d_idx) {
                continue;
            }
            if desc_vec.len() >= MAX_VISITED_FUNCS {
                return None;
            }
            let d = FuncId::new(d_idx as u32);
            desc_vec.push(d);
            let fd_d = self.module.func(d)?;
            if func_disqualifies_local_env_scope(self.module, fd_d) {
                return None;
            }
            let ParamBinding::Precise {
                this_slot,
                formal_base,
            } = param_binding(self.module, d)
            else {
                return None;
            };
            if formal_base >= 1
                && this_slot != Some(0)
                && let Some(&p0) = fd_d.params.first()
            {
                for &b in &fd_d.blocks {
                    let Some(bb) = self.module.block(b) else {
                        continue;
                    };
                    for &iid in &bb.insts {
                        if self
                            .module
                            .inst(iid)
                            .is_some_and(|inst| inst.op.has_operand(p0))
                        {
                            return None;
                        }
                    }
                }
            }
        }

        let collect_closure_seeds = |fd: &erek_ir::FunctionData| -> Option<HashSet<ValueId>> {
            let mut seeds: HashSet<ValueId> = HashSet::new();
            for &b in &fd.blocks {
                let Some(bb) = self.module.block(b) else {
                    continue;
                };
                for &iid in &bb.insts {
                    let Some(inst) = self.module.inst(iid) else {
                        continue;
                    };
                    if matches!(inst.op, Op::DefineFunc { .. } | Op::AllocClosure { .. }) {
                        let rv = inst.result?;
                        seeds.insert(rv);
                    }
                }
            }
            Some(seeds)
        };

        let owner_seeds = collect_closure_seeds(fd_owner)?;
        if owner_seeds.is_empty() {
            return None;
        }

        let is_local_alloc_in = |fid: FuncId, v: ValueId| -> bool {
            let pv = crate::names::peel_movs_fast(self.module, v);
            let Some(ValueDef::Inst(diid)) = self.module.value(pv).map(|val| val.def) else {
                return false;
            };
            self.links.inst_func(self.module, diid) == Some(fid)
                && matches!(
                    self.module.inst(diid).map(|i| &i.op),
                    Some(
                        Op::AllocObject { .. }
                            | Op::AllocArray { .. }
                            | Op::CreateObjectWithExcludedKeys { .. }
                            | Op::CopyRestArgs { .. }
                            | Op::GetUnmappedArgs
                    )
                )
        };

        let is_rung2 = matches!(*self.oracle.borrow(), Oracle::Rung2(..));
        let mut tracked_by_func: HashMap<FuncId, HashSet<ValueId>> = HashMap::new();
        let mut depth_by_func: HashMap<FuncId, u8> = HashMap::new();
        let mut func_queue: VecDeque<FuncId> = VecDeque::new();
        let mut callee_returns_tracked: HashSet<FuncId> = HashSet::new();
        let mut call_edges_seen: Vec<(FuncId, InstId, FuncId)> = Vec::new();
        let mut tracked_callee_lex_slots: HashSet<(InstId, u16)> = HashSet::new();
        let mut lex_spawned_funcs: HashSet<FuncId> = HashSet::new();
        let mut owner_closure_calls: Vec<InstId> = Vec::new();
        let mut stored_in_container = false;

        tracked_by_func.insert(owner, owner_seeds);
        depth_by_func.insert(owner, 0);
        func_queue.push_back(owner);
        for d in desc_vec {
            let fd_d = self.module.func(d)?;
            let d_seeds = collect_closure_seeds(fd_d)?;
            if !d_seeds.is_empty() {
                tracked_by_func.insert(d, d_seeds);
                depth_by_func.insert(d, 0);
                func_queue.push_back(d);
            }
        }

        while let Some(cur_fid) = func_queue.pop_front() {
            let cur_depth = depth_by_func.get(&cur_fid).copied().unwrap_or(0);
            let fd = self.module.func(cur_fid)?;
            let mut local_changed = true;
            while local_changed {
                local_changed = false;
                for &b in &fd.blocks {
                    let Some(bb) = self.module.block(b) else {
                        continue;
                    };
                    for &iid in &bb.insts {
                        let Some(inst) = self.module.inst(iid) else {
                            continue;
                        };
                        match &inst.op {
                            Op::Mov { src }
                            | Op::AllocClosure { func: src }
                            | Op::Await { value: src }
                            | Op::AwaitUncaught { value: src, .. } => {
                                let has_src = tracked_by_func
                                    .get(&cur_fid)
                                    .is_some_and(|s| s.contains(src));
                                if has_src
                                    && let Some(r) = inst.result
                                    && let Some(s) = tracked_by_func.get_mut(&cur_fid)
                                {
                                    local_changed |= s.insert(r);
                                }
                            }
                            Op::Phi { entries } => {
                                let any_hit = tracked_by_func.get(&cur_fid).is_some_and(|s| {
                                    entries.iter().any(|(_, inc)| s.contains(inc))
                                });
                                if any_hit
                                    && let Some(r) = inst.result
                                    && let Some(s) = tracked_by_func.get_mut(&cur_fid)
                                {
                                    local_changed |= s.insert(r);
                                }
                            }
                            Op::CreateObjectWithExcludedKeys { obj: src, .. } => {
                                if stored_in_container
                                    && let Some(r) = inst.result
                                    && tracked_by_func
                                        .get(&cur_fid)
                                        .is_some_and(|s| s.contains(src))
                                    && let Some(s) = tracked_by_func.get_mut(&cur_fid)
                                {
                                    local_changed |= s.insert(r);
                                }
                            }
                            Op::CopyDataProps { dst, src } | Op::ArraySpread { dst, src, .. } => {
                                if stored_in_container
                                    && tracked_by_func
                                        .get(&cur_fid)
                                        .is_some_and(|s| s.contains(src))
                                {
                                    if is_local_alloc_in(cur_fid, *dst) {
                                        if let Some(s) = tracked_by_func.get_mut(&cur_fid) {
                                            local_changed |= s.insert(*dst);
                                        }
                                    } else {
                                        return None;
                                    }
                                }
                            }
                            Op::StoreProp { object, value, .. }
                            | Op::StoreOwnPropName { object, value, .. }
                            | Op::StorePropIdx { object, value, .. }
                            | Op::StoreOwnPropIdx { object, value, .. }
                            | Op::StorePropDyn { object, value, .. }
                            | Op::StoreOwnPropDyn { object, value, .. }
                            | Op::StorePrivate {
                                obj: object, value, ..
                            }
                            | Op::DefinePrivate {
                                obj: object, value, ..
                            }
                            | Op::StoreSuper {
                                this_value: object,
                                value,
                                ..
                            }
                            | Op::SetObjectWithProto {
                                proto: value,
                                obj: object,
                            } => {
                                let val_hit = tracked_by_func
                                    .get(&cur_fid)
                                    .is_some_and(|s| s.contains(value));
                                if val_hit {
                                    if is_local_alloc_in(cur_fid, *object) {
                                        if !stored_in_container {
                                            stored_in_container = true;
                                            local_changed = true;
                                        }
                                        if let Some(s) = tracked_by_func.get_mut(&cur_fid) {
                                            local_changed |= s.insert(*object);
                                        }
                                    } else {
                                        return None;
                                    }
                                }
                            }
                            Op::LoadProp { object, .. }
                            | Op::LoadPropIdx { object, .. }
                            | Op::LoadPropDyn { object, .. }
                            | Op::LoadPrivate { obj: object, .. }
                            | Op::LoadSuper {
                                this_value: object, ..
                            }
                            | Op::GetIterator { obj: object }
                            | Op::GetAsyncIterator { obj: object }
                            | Op::IteratorNext { iterator: object } => {
                                if stored_in_container
                                    && let Some(r) = inst.result
                                    && tracked_by_func
                                        .get(&cur_fid)
                                        .is_some_and(|s| s.contains(object))
                                    && let Some(s) = tracked_by_func.get_mut(&cur_fid)
                                {
                                    local_changed |= s.insert(r);
                                }
                            }
                            Op::PutLexVar {
                                env,
                                level,
                                slot,
                                value,
                                kind,
                            } => {
                                if tracked_by_func
                                    .get(&cur_fid)
                                    .is_some_and(|s| s.contains(value))
                                {
                                    if cur_fid == owner
                                        || desc.get(cur_fid.index())
                                        || lex_spawned_funcs.contains(&cur_fid)
                                        || env.as_value().is_some()
                                        || *level != 0
                                        || *kind == LexEnvKind::Patch
                                        || func_disqualifies_local_env_scope(self.module, fd)
                                    {
                                        return None;
                                    }
                                    self.ensure_closed_dispatch();
                                    let env_sites = self.static_lex_env.explicit_sites_at(iid);
                                    if env_sites.is_empty() {
                                        return None;
                                    }
                                    let mut local_reads: Vec<ValueId> = Vec::new();
                                    let mut nested_readers: Vec<(FuncId, ValueId)> = Vec::new();
                                    {
                                        let cd_borrow = self.closed_dispatch.borrow();
                                        let cd_idx = cd_borrow.as_ref()?;
                                        for &es in env_sites {
                                            if self.links.inst_func(self.module, es)
                                                != Some(cur_fid)
                                                || cd_idx.unsealed_lex_env_sites().contains(&es)
                                            {
                                                return None;
                                            }
                                            if tracked_callee_lex_slots.insert((es, *slot)) {
                                                for &(rf, rv) in
                                                    cd_idx.lex_explicit_readers(es, *slot)
                                                {
                                                    if rf == cur_fid {
                                                        local_reads.push(rv);
                                                    } else {
                                                        nested_readers.push((rf, rv));
                                                    }
                                                }
                                            }
                                        }
                                    }
                                    if !local_reads.is_empty()
                                        && let Some(s) = tracked_by_func.get_mut(&cur_fid)
                                    {
                                        for rv in local_reads {
                                            local_changed |= s.insert(rv);
                                        }
                                    }
                                    for (rf, rv) in nested_readers {
                                        if rf == owner
                                            || Some(rf) == self.harness.fid
                                            || desc.get(rf.index())
                                            || cur_depth >= MAX_CALL_DEPTH
                                            || callee_returns_tracked.contains(&rf)
                                        {
                                            return None;
                                        }
                                        if tracked_by_func.len() >= MAX_VISITED_FUNCS
                                            && !tracked_by_func.contains_key(&rf)
                                        {
                                            return None;
                                        }
                                        let rf_fd = self.module.func(rf)?;
                                        if func_disqualifies_local_env_scope(self.module, rf_fd) {
                                            return None;
                                        }
                                        {
                                            let idx_borrow = self.lex_env_reader_index.borrow();
                                            let idx = idx_borrow.as_ref()?;
                                            if idx
                                                .lex_children
                                                .get(rf.index())
                                                .is_some_and(|ch: &Vec<FuncId>| !ch.is_empty())
                                            {
                                                return None;
                                            }
                                        }
                                        let ParamBinding::Precise {
                                            this_slot: rf_ts,
                                            formal_base: rf_fb,
                                        } = param_binding(self.module, rf)
                                        else {
                                            return None;
                                        };
                                        if rf_fb >= 1
                                            && rf_ts != Some(0)
                                            && let Some(&p0) = rf_fd.params.first()
                                        {
                                            for &rb in &rf_fd.blocks {
                                                if let Some(rbb) = self.module.block(rb) {
                                                    for &ri in &rbb.insts {
                                                        if self.module.inst(ri).is_some_and(|ins| {
                                                            ins.op.has_operand(p0)
                                                        }) {
                                                            return None;
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                        lex_spawned_funcs.insert(rf);
                                        for &cb_b in &fd.blocks {
                                            if let Some(cb_bb) = self.module.block(cb_b) {
                                                for &cb_i in &cb_bb.insts {
                                                    if let Some(cb_inst) = self.module.inst(cb_i)
                                                        && let Some(cb_res) = cb_inst.result
                                                    {
                                                        let matches_rf = match &cb_inst.op {
                                                            Op::DefineFunc { body, .. } => {
                                                                *body == rf
                                                            }
                                                            Op::LoadConst(cid) => matches!(
                                                                self.module.consts.get(*cid),
                                                                Some(Const::MethodRef {
                                                                    func,
                                                                    ..
                                                                }) if *func == rf
                                                            ),
                                                            _ => false,
                                                        };
                                                        if matches_rf
                                                            && let Some(s) =
                                                                tracked_by_func.get_mut(&cur_fid)
                                                        {
                                                            stored_in_container = true;
                                                            local_changed |= s.insert(cb_res);
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                        let rset = tracked_by_func.entry(rf).or_default();
                                        if rset.insert(rv) {
                                            depth_by_func.entry(rf).or_insert(cur_depth + 1);
                                            if !func_queue.contains(&rf) {
                                                func_queue.push_back(rf);
                                            }
                                        }
                                    }
                                }
                            }
                            Op::DefineFunc { .. }
                            | Op::GetEnv { .. }
                            | Op::GetLexVar { .. }
                            | Op::NewLexEnv { .. }
                            | Op::NewLexEnvWithName { .. }
                            | Op::PopLexEnv => {}
                            Op::ResumeGenerator { genobj } => {
                                if let Some(r) = inst.result {
                                    let avs = self.coroutine_idx.awaited_values(iid);
                                    let inc = self.coroutine_idx.is_pairing_incomplete(iid);
                                    let any_hit = tracked_by_func.get(&cur_fid).is_some_and(|s| {
                                        avs.iter().any(|av| s.contains(av))
                                            || (inc
                                                && (s.contains(genobj)
                                                    || self
                                                        .incomplete_coro_suspend_vals(cur_fid)
                                                        .iter()
                                                        .any(|av| s.contains(av))))
                                    });
                                    if any_hit && let Some(s) = tracked_by_func.get_mut(&cur_fid) {
                                        local_changed |= s.insert(r);
                                    }
                                }
                            }
                            Op::SuspendGenerator { genobj, value } => {
                                let g = crate::names::peel_movs_fast(self.module, *genobj);
                                let is_async_enter = matches!(
                                    self.module.value(g).map(|v| v.def),
                                    Some(ValueDef::Inst(gi))
                                        if matches!(
                                            self.module.inst(gi).map(|i| &i.op),
                                            Some(Op::AsyncFunctionEnter)
                                        )
                                );
                                if !is_async_enter
                                    && tracked_by_func
                                        .get(&cur_fid)
                                        .is_some_and(|s| s.contains(value))
                                {
                                    return None;
                                }
                            }
                            Op::Compare { .. }
                            | Op::UnaryOp { .. }
                            | Op::BinaryOp { .. }
                            | Op::TestProp { .. }
                            | Op::DeleteProp { .. }
                            | Op::GetPropIterator { .. }
                            | Op::NextPropName { .. }
                            | Op::CondBranch { .. }
                            | Op::Switch(_)
                            | Op::Branch { .. }
                            | Op::ThrowUndefinedIfHole { .. }
                            | Op::ThrowUndefinedIfHoleWithName { .. }
                            | Op::ThrowIfNotObject { .. }
                            | Op::ThrowConstAssignment { .. }
                            | Op::Return { value: None } => {}
                            Op::Return { value: Some(v) } | Op::AsyncResolve { value: v, .. } => {
                                if tracked_by_func.get(&cur_fid).is_some_and(|s| s.contains(v)) {
                                    if cur_fid == owner
                                        || desc.get(cur_fid.index())
                                        || lex_spawned_funcs.contains(&cur_fid)
                                    {
                                        return None;
                                    }
                                    if callee_returns_tracked.insert(cur_fid) {
                                        for &(caller_f, call_i, sub_f) in &call_edges_seen {
                                            if sub_f == cur_fid
                                                && let Some(rv) = self
                                                    .module
                                                    .inst(call_i)
                                                    .and_then(|ci| ci.result)
                                                && let Some(cs) = tracked_by_func.get_mut(&caller_f)
                                                && cs.insert(rv)
                                            {
                                                stored_in_container = true;
                                                if !func_queue.contains(&caller_f) {
                                                    func_queue.push_back(caller_f);
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            Op::AsyncReject { value: v, .. }
                            | Op::Throw { value: v }
                            | Op::AsyncGeneratorResolve { value: v, .. }
                            | Op::AsyncGeneratorReject { value: v, .. } => {
                                if tracked_by_func.get(&cur_fid).is_some_and(|s| s.contains(v)) {
                                    return None;
                                }
                            }
                            Op::Call {
                                callee,
                                this,
                                args,
                                kind,
                            } => {
                                let base_opt = call_base_value(self.module, inst);
                                let (raw_callee_hit, this_hit, arg_hit, hit_arg_indices) = {
                                    let Some(ts) = tracked_by_func.get(&cur_fid) else {
                                        continue;
                                    };
                                    let rc = ts.contains(callee);
                                    let th = this.is_some_and(|t| ts.contains(&t))
                                        || base_opt.is_some_and(|bv| ts.contains(&bv));
                                    let mut hai: Vec<usize> = Vec::new();
                                    for (ai, av) in args.iter().enumerate() {
                                        if ts.contains(av) {
                                            hai.push(ai);
                                        }
                                    }
                                    (rc, th, !hai.is_empty(), hai)
                                };
                                if !(raw_callee_hit || this_hit || arg_hit) {
                                    continue;
                                }
                                if cur_fid == owner && !owner_closure_calls.contains(&iid) {
                                    owner_closure_calls.push(iid);
                                }
                                if self.source_cb_edges.contains_key(&iid) {
                                    return None;
                                }
                                // 1) Direct invocation of a tracked closure with non-closure arguments.
                                if raw_callee_hit
                                    && !this_hit
                                    && !arg_hit
                                    && base_opt.is_none()
                                    && matches!(kind, CallKind::Direct | CallKind::Dynamic)
                                {
                                    continue;
                                }

                                let site_cls = self.compute_class(iid, true).0;
                                let benign_method_callee = raw_callee_hit
                                    && this_hit
                                    && self
                                        .module
                                        .value(crate::names::peel_movs_fast(self.module, *callee))
                                        .and_then(|v| match v.def {
                                            ValueDef::Inst(liid) => self.module.inst(liid),
                                            _ => None,
                                        })
                                        .is_some_and(|linst| {
                                            matches!(
                                                &linst.op,
                                                Op::LoadProp { object, name: mname }
                                                    if this.or(base_opt).is_some_and(|tv| {
                                                        crate::names::peel_movs_fast(
                                                            self.module,
                                                            tv,
                                                        ) == crate::names::peel_movs_fast(
                                                            self.module,
                                                            *object,
                                                        )
                                                    }) && (self.arkui.is_non_escaping_view_call(iid)
                                                        || (matches!(
                                                            site_cls,
                                                            SiteClass::Summary { .. }
                                                        ) && !func_or_lit_defines_prop(
                                                            self.module,
                                                            fd,
                                                            *mname,
                                                        ))
                                                        || (self.call_has_body_callee(iid)
                                                            && !self
                                                                .call_resolution_incomplete(iid)))
                                            )
                                        });
                                let callee_hit = raw_callee_hit && !benign_method_callee;
                                if callee_hit {
                                    return None;
                                }

                                if self.arkui.is_bookkeeping_noop_call(iid)
                                    || self.arkui.is_view_create_call(iid)
                                {
                                    if !this_hit && !arg_hit {
                                        continue;
                                    }
                                    return None;
                                }

                                let in_owner_lex = cur_fid == owner || desc.get(cur_fid.index());
                                if let Some(rc) = self.arkui.render_closure_at(iid) {
                                    let cb_idx = match rc.kind {
                                        super::arkui_view::RenderClosureKind::ObserveComponent => 0,
                                        super::arkui_view::RenderClosureKind::IfElseBranch => 1,
                                    };
                                    if !raw_callee_hit
                                        && !this_hit
                                        && (in_owner_lex || is_rung2)
                                        && !rc.cb_funcs.is_empty()
                                        && hit_arg_indices.len() == 1
                                        && hit_arg_indices[0] == cb_idx
                                        && self
                                            .callgraph
                                            .callees_of_call_at(iid)
                                            .iter()
                                            .all(|f| rc.cb_funcs.contains(f))
                                    {
                                        let fns = crate::gap::resolve_callback_funcs(
                                            self.module,
                                            &self.oracle.borrow(),
                                            args[cb_idx],
                                            iid,
                                        );
                                        if !fns.is_empty()
                                            && fns.iter().all(|f| rc.cb_funcs.contains(f))
                                        {
                                            continue;
                                        }
                                    }
                                    return None;
                                }

                                if let Some(fe) = self.arkui.foreach_update_at(iid) {
                                    if !raw_callee_hit
                                        && !this_hit
                                        && (in_owner_lex || is_rung2)
                                        && !fe.gen_funcs.is_empty()
                                        && self
                                            .callgraph
                                            .callees_of_call_at(iid)
                                            .iter()
                                            .all(|f| fe.gen_funcs.contains(f))
                                        && hit_arg_indices.iter().all(|&ai| {
                                            (ai == 2 || ai == 3) && {
                                                let fns = crate::gap::resolve_callback_funcs(
                                                    self.module,
                                                    &self.oracle.borrow(),
                                                    args[ai],
                                                    iid,
                                                );
                                                !fns.is_empty()
                                                    && fns.iter().all(|f| fe.gen_funcs.contains(f))
                                            }
                                        })
                                    {
                                        continue;
                                    }
                                    return None;
                                }

                                if let Some(dw) = self.arkui.declare_watch_at(iid) {
                                    if !raw_callee_hit
                                        && !this_hit
                                        && (in_owner_lex || is_rung2)
                                        && !dw.watch_funcs.is_empty()
                                        && hit_arg_indices.len() == 1
                                        && hit_arg_indices[0] == 1
                                        && self
                                            .callgraph
                                            .callees_of_call_at(iid)
                                            .iter()
                                            .all(|f| dw.watch_funcs.contains(f))
                                    {
                                        let fns = crate::gap::resolve_callback_funcs(
                                            self.module,
                                            &self.oracle.borrow(),
                                            args[1],
                                            iid,
                                        );
                                        if !fns.is_empty()
                                            && fns.iter().all(|f| dw.watch_funcs.contains(f))
                                        {
                                            continue;
                                        }
                                    }
                                    return None;
                                }

                                // 1b) Modeled `LazyForEach.create`: `args[3..]` generator closures.
                                if let Some(lf) = self.arkui.lazy_create_at(iid) {
                                    let gen_slice: &[FuncId] = match lf.paired_pop {
                                        Some(pop_iid) => self
                                            .arkui
                                            .lazy_pop_at(pop_iid)
                                            .map_or(&[], |p| p.gen_funcs.as_slice()),
                                        None => lf.unpaired_gen_funcs.as_slice(),
                                    };
                                    if !raw_callee_hit
                                        && !this_hit
                                        && (in_owner_lex || is_rung2)
                                        && !gen_slice.is_empty()
                                        && hit_arg_indices.iter().all(|&ai| {
                                            ai >= 3 && {
                                                let fns = crate::gap::resolve_callback_funcs(
                                                    self.module,
                                                    &self.oracle.borrow(),
                                                    args[ai],
                                                    iid,
                                                );
                                                !fns.is_empty()
                                                    && fns.iter().all(|f| gen_slice.contains(f))
                                            }
                                        })
                                    {
                                        if cur_fid == owner
                                            && let Some(pop_iid) = lf.paired_pop
                                            && !owner_closure_calls.contains(&pop_iid)
                                        {
                                            owner_closure_calls.push(pop_iid);
                                        }
                                        continue;
                                    }
                                    return None;
                                }

                                // 1c) Modeled `Context.animateTo` / `Context.animateToImmediately`.
                                if let Some(anim_cbs) = self.arkui.animate_to_callbacks(iid) {
                                    if anim_cbs.is_empty()
                                        || raw_callee_hit
                                        || this_hit
                                        || !(in_owner_lex || is_rung2)
                                        || hit_arg_indices.iter().any(|&ai| ai >= 2)
                                        || !self
                                            .callgraph
                                            .callees_of_call_at(iid)
                                            .iter()
                                            .all(|f| anim_cbs.contains(f))
                                    {
                                        return None;
                                    }
                                    if hit_arg_indices.contains(&0) {
                                        let p0 = crate::names::peel_movs_fast(self.module, args[0]);
                                        let Some(ValueDef::Inst(a0_site)) =
                                            self.module.value(p0).map(|v| v.def)
                                        else {
                                            return None;
                                        };
                                        if self.links.inst_func(self.module, a0_site)
                                            != Some(cur_fid)
                                            || !matches!(
                                                self.module.inst(a0_site).map(|i| &i.op),
                                                Some(Op::AllocObject { .. })
                                            )
                                        {
                                            return None;
                                        }
                                        let cur_tracked = tracked_by_func.get(&cur_fid)?;
                                        for &sb in &fd.blocks {
                                            let Some(sbb) = self.module.block(sb) else {
                                                continue;
                                            };
                                            for &si in &sbb.insts {
                                                let Some(sinst) = self.module.inst(si) else {
                                                    continue;
                                                };
                                                match &sinst.op {
                                                    Op::StoreProp {
                                                        object,
                                                        name: mname,
                                                        value,
                                                    }
                                                    | Op::StoreOwnPropName {
                                                        object,
                                                        name: mname,
                                                        value,
                                                        ..
                                                    }
                                                    | Op::DefineMethod {
                                                        object,
                                                        name: mname,
                                                        func: value,
                                                        ..
                                                    } => {
                                                        if crate::names::peel_movs_fast(
                                                            self.module,
                                                            *object,
                                                        ) == p0
                                                            && cur_tracked.contains(value)
                                                        {
                                                            if self.module.sym.resolve(*mname)
                                                                != Some("onFinish")
                                                            {
                                                                return None;
                                                            }
                                                            let fns =
                                                                crate::gap::resolve_callback_funcs(
                                                                    self.module,
                                                                    &self.oracle.borrow(),
                                                                    *value,
                                                                    iid,
                                                                );
                                                            if fns.is_empty()
                                                                || !fns
                                                                    .iter()
                                                                    .all(|f| anim_cbs.contains(f))
                                                            {
                                                                return None;
                                                            }
                                                        }
                                                    }
                                                    Op::StorePropIdx { object, value, .. }
                                                    | Op::StoreOwnPropIdx {
                                                        object, value, ..
                                                    }
                                                    | Op::StorePropDyn { object, value, .. }
                                                    | Op::StoreOwnPropDyn {
                                                        object, value, ..
                                                    }
                                                    | Op::CopyDataProps {
                                                        dst: object,
                                                        src: value,
                                                    } if crate::names::peel_movs_fast(
                                                        self.module,
                                                        *object,
                                                    ) == p0
                                                        && cur_tracked.contains(value) =>
                                                    {
                                                        return None;
                                                    }
                                                    _ => {}
                                                }
                                            }
                                        }
                                    }
                                    if hit_arg_indices.contains(&1) {
                                        let fns = crate::gap::resolve_callback_funcs(
                                            self.module,
                                            &self.oracle.borrow(),
                                            args[1],
                                            iid,
                                        );
                                        if fns.is_empty()
                                            || !fns.iter().all(|f| anim_cbs.contains(f))
                                        {
                                            return None;
                                        }
                                    }
                                    continue;
                                }

                                // 2) Resolved callback-gap summary (`Promise.prototype.then`, `Array.prototype.*`, ...).
                                if let SiteClass::Summary { name, exclusive } = &site_cls {
                                    if is_pure_callback_gap_summary_name(name) {
                                        let sum = self.registry.peek(name, args.len())?;
                                        let cb_spec = sum.callback.as_ref()?;
                                        let has_unmasked_body =
                                            self.call_has_body_callee(iid) && !*exclusive;
                                        if !raw_callee_hit
                                            && !this_hit
                                            && !has_unmasked_body
                                            && (cur_fid == owner || is_rung2)
                                            && self.gap_edges.contains_key(&iid)
                                            && hit_arg_indices.len() == 1
                                            && hit_arg_indices[0] == cb_spec.param as usize
                                        {
                                            continue;
                                        }
                                        return None;
                                    }
                                    let is_replacer_hit = Self::is_json_stringify_summary(name)
                                        && hit_arg_indices.contains(&1);
                                    if Self::is_primitive_or_fresh_summary(name)
                                        && !is_replacer_hit
                                        && !self.call_has_body_callee(iid)
                                        && !self.gap_edges.contains_key(&iid)
                                    {
                                        continue;
                                    }
                                    return None;
                                }

                                // 3) Closed internal body call.
                                if !self.call_has_body_callee(iid)
                                    || self.call_resolution_incomplete(iid)
                                    || self.gap_edges.contains_key(&iid)
                                    || cur_depth >= MAX_CALL_DEPTH
                                    || !matches!(
                                        kind,
                                        CallKind::Direct
                                            | CallKind::Dynamic
                                            | CallKind::New
                                            | CallKind::Super
                                            | CallKind::SuperArrow
                                    )
                                {
                                    return None;
                                }
                                let recv_is_tracked = !matches!(kind, CallKind::New) && this_hit;
                                let callees = self.callgraph.callees_of_call_at(iid);
                                if callees.is_empty() {
                                    return None;
                                }
                                for &sub_fid in callees {
                                    if sub_fid == owner
                                        || Some(sub_fid) == self.harness.fid
                                        || desc.get(sub_fid.index())
                                    {
                                        return None;
                                    }
                                    let sub_fd = self.module.func(sub_fid)?;
                                    if sub_fd.is_external || sub_fd.blocks.is_empty() {
                                        return None;
                                    }
                                    if tracked_by_func.len() >= MAX_VISITED_FUNCS
                                        && !tracked_by_func.contains_key(&sub_fid)
                                    {
                                        return None;
                                    }
                                    let ParamBinding::Precise {
                                        this_slot,
                                        formal_base,
                                    } = param_binding(self.module, sub_fid)
                                    else {
                                        return None;
                                    };
                                    if self.func_has_super_forward_args.get(sub_fid.index())
                                        && !hit_arg_indices.is_empty()
                                    {
                                        return None;
                                    }
                                    if let Some(vops) = self.variadic_ops.get(&sub_fid) {
                                        let var_captures =
                                            vops.iter().any(|&(_, min_s)| match min_s {
                                                None => !hit_arg_indices.is_empty(),
                                                Some(ms) => hit_arg_indices
                                                    .iter()
                                                    .any(|&ai| ai >= usize::from(ms)),
                                            });
                                        if var_captures {
                                            return None;
                                        }
                                    }
                                    let edge_tuple = (cur_fid, iid, sub_fid);
                                    if !call_edges_seen.contains(&edge_tuple) {
                                        call_edges_seen.push(edge_tuple);
                                    }
                                    let mut sub_added = false;
                                    {
                                        let sub_set = tracked_by_func.entry(sub_fid).or_default();
                                        if recv_is_tracked
                                            && let Some(ts) = this_slot
                                            && let Some(&tp) = sub_fd.params.get(ts)
                                        {
                                            sub_added |= sub_set.insert(tp);
                                        }
                                        for &ai in &hit_arg_indices {
                                            if let Some(&pv) = sub_fd.params.get(formal_base + ai) {
                                                sub_added |= sub_set.insert(pv);
                                            }
                                        }
                                    }
                                    if sub_added {
                                        depth_by_func.entry(sub_fid).or_insert(cur_depth + 1);
                                        if !func_queue.contains(&sub_fid) {
                                            func_queue.push_back(sub_fid);
                                        }
                                    }
                                    if callee_returns_tracked.contains(&sub_fid)
                                        && let Some(rv) = inst.result
                                        && let Some(cs) = tracked_by_func.get_mut(&cur_fid)
                                    {
                                        stored_in_container = true;
                                        local_changed |= cs.insert(rv);
                                    }
                                }
                            }
                            _ => {
                                let has_any = tracked_by_func
                                    .get(&cur_fid)
                                    .is_some_and(|ts| ts.iter().any(|&tv| inst.op.has_operand(tv)));
                                if has_any {
                                    return None;
                                }
                            }
                        }
                    }
                }
            }
        }

        let mut allowed = FuncBitSet::new(n_funcs);
        let mut bfs_q: VecDeque<FuncId> = VecDeque::new();
        let enqueue_callee = |f: FuncId, allowed: &mut FuncBitSet, bfs_q: &mut VecDeque<FuncId>| {
            if f != owner
                && Some(f) != self.harness.fid
                && f.index() < n_funcs
                && allowed.set(f.index())
            {
                bfs_q.push_back(f);
            }
        };
        for &call_iid in &owner_closure_calls {
            for &f in self.callgraph.callees_of_call_at(call_iid) {
                enqueue_callee(f, &mut allowed, &mut bfs_q);
            }
            if let Some(gs) = self.gap_edges.get(&call_iid) {
                for &f in gs {
                    enqueue_callee(f, &mut allowed, &mut bfs_q);
                }
            }
            if let Some(scs) = self.source_cb_edges.get(&call_iid) {
                for &f in scs {
                    enqueue_callee(f, &mut allowed, &mut bfs_q);
                }
            }
        }
        while let Some(cur) = bfs_q.pop_front() {
            let Some(fd) = self.module.func(cur) else {
                continue;
            };
            for &b in &fd.blocks {
                let Some(bb) = self.module.block(b) else {
                    continue;
                };
                for &iid in &bb.insts {
                    for &f in self.callgraph.callees_of_call_at(iid) {
                        enqueue_callee(f, &mut allowed, &mut bfs_q);
                    }
                    if let Some(gs) = self.gap_edges.get(&iid) {
                        for &f in gs {
                            enqueue_callee(f, &mut allowed, &mut bfs_q);
                        }
                    }
                    if let Some(scs) = self.source_cb_edges.get(&iid) {
                        for &f in scs {
                            enqueue_callee(f, &mut allowed, &mut bfs_q);
                        }
                    }
                }
            }
        }
        Some(allowed)
    }

    pub(super) fn func_directly_reads_env_site(
        &self,
        func: FuncId,
        site: InstId,
        slot: Option<u16>,
    ) -> bool {
        self.ensure_lex_env_reader_index();
        let idx_borrow = self.lex_env_reader_index.borrow();
        let Some(idx) = idx_borrow.as_ref() else {
            return true;
        };
        let multi_esm = self.links.has_multi_record_esm();
        let env_cid_opt = self.links.inst_class(self.module, site);
        let explicit_hit = match slot {
            Some(w) => idx
                .by_site_slot
                .get(&(site, w))
                .is_some_and(|fs| fs.binary_search(&func).is_ok()),
            None => idx
                .by_site_any
                .get(&site)
                .is_some_and(|fs| fs.binary_search(&func).is_ok()),
        };
        if explicit_hit {
            return true;
        }
        let imp_hit = match slot {
            Some(w) => {
                if multi_esm {
                    idx.imp_class_slot
                        .get(&(env_cid_opt, w))
                        .is_some_and(|fs| fs.binary_search(&func).is_ok())
                } else {
                    idx.imp_all_slot
                        .get(&w)
                        .is_some_and(|fs| fs.binary_search(&func).is_ok())
                }
            }
            None => {
                if multi_esm {
                    idx.imp_class_any
                        .get(&env_cid_opt)
                        .is_some_and(|fs| fs.binary_search(&func).is_ok())
                } else {
                    idx.imp_all_any.binary_search(&func).is_ok()
                }
            }
        };
        if !imp_hit {
            return false;
        }
        drop(idx_borrow);
        let Some(owner) = self.links.inst_func(self.module, site) else {
            return true;
        };
        let is_main_or_harness = self.is_func_main_0_site(site) || Some(owner) == self.harness.fid;
        if is_main_or_harness || func == owner {
            return true;
        }
        self.lexical_descendants_of(owner).get(func.index())
    }

    fn val_is_fresh_owner_closure(&self, owner: FuncId, raw_val: ValueId) -> bool {
        let mut stack = vec![raw_val];
        let mut seen: Vec<ValueId> = Vec::new();
        let mut any_leaf = false;
        while let Some(rv) = stack.pop() {
            let v = crate::names::peel_movs_fast(self.module, rv);
            if seen.contains(&v) {
                continue;
            }
            if seen.len() >= 16 {
                return false;
            }
            seen.push(v);
            let Some(ValueDef::Inst(diid)) = self.module.value(v).map(|val| val.def) else {
                return false;
            };
            match self.module.inst(diid).map(|i| &i.op) {
                Some(Op::DefineFunc { .. } | Op::AllocClosure { .. })
                    if self.links.inst_func(self.module, diid) == Some(owner) =>
                {
                    any_leaf = true;
                }
                Some(Op::Phi { entries }) if !entries.is_empty() => {
                    for (_, inc) in entries {
                        stack.push(*inc);
                    }
                }
                _ => return false,
            }
        }
        any_leaf
    }

    fn owner_has_non_fresh_gap_call_to(&self, owner: FuncId, target_cb: FuncId) -> bool {
        let Some(fd) = self.module.func(owner) else {
            return true;
        };
        for &b in &fd.blocks {
            let Some(bb) = self.module.block(b) else {
                continue;
            };
            for &iid in &bb.insts {
                if !self
                    .gap_edges
                    .get(&iid)
                    .is_some_and(|cbs| cbs.contains(&target_cb))
                {
                    continue;
                }
                let Some(Op::Call { args, .. }) = self.module.inst(iid).map(|i| &i.op) else {
                    return true;
                };
                let cb_arg = if self
                    .source_cb_edges
                    .get(&iid)
                    .is_some_and(|cbs| cbs.contains(&target_cb))
                {
                    args.last().copied()
                } else {
                    self.gap_at(iid, target_cb)
                        .and_then(|g| args.get(g.param as usize).copied())
                };
                if cb_arg.is_none_or(|v| !self.val_is_fresh_owner_closure(owner, v)) {
                    return true;
                }
            }
        }
        false
    }

    pub(super) fn ensure_outside_env_slot_cone(&self, site: InstId, slot: Option<u16>) {
        if self
            .outside_env_slot_cone
            .borrow()
            .contains_key(&(site, slot))
        {
            return;
        }
        let n_funcs = self.module.functions.len();
        let Some(owner) = self.links.inst_func(self.module, site) else {
            self.outside_env_slot_cone
                .borrow_mut()
                .insert((site, slot), FuncBitSet::new_all_set(n_funcs));
            return;
        };
        self.ensure_lex_env_reader_index();
        let is_main_or_harness = self.is_func_main_0_site(site)
            || Some(owner) == self.harness.fid
            || self.explicit_lex_env.site_escapes_non_lex(site);
        let multi_esm = self.links.has_multi_record_esm();
        let env_cid_opt = self.links.inst_class(self.module, site);
        let desc_opt = (!is_main_or_harness).then(|| self.lexical_descendants_of(owner));
        let fwd_scope_opt = (!is_main_or_harness)
            .then(|| self.owner_local_env_call_scope(owner))
            .flatten();

        let mut reach = FuncBitSet::new(n_funcs);
        let mut direct_seeds = FuncBitSet::new(n_funcs);
        let mut queue = VecDeque::new();
        {
            let idx_borrow = self.lex_env_reader_index.borrow();
            if let Some(idx) = idx_borrow.as_ref() {
                let mut push_seed = |fid: FuncId| {
                    if (is_main_or_harness || fid != owner)
                        && fid.index() < n_funcs
                        && reach.set(fid.index())
                    {
                        let _ = direct_seeds.set(fid.index());
                        queue.push_back(fid);
                    }
                };
                match slot {
                    Some(w) => {
                        if let Some(fs) = idx.by_site_slot.get(&(site, w)) {
                            for &fid in fs {
                                push_seed(fid);
                            }
                        }
                        let imp = if multi_esm {
                            idx.imp_class_slot.get(&(env_cid_opt, w))
                        } else {
                            idx.imp_all_slot.get(&w)
                        };
                        if let Some(fs) = imp {
                            for &fid in fs {
                                if desc_opt.as_ref().is_none_or(|d| d.get(fid.index())) {
                                    push_seed(fid);
                                }
                            }
                        }
                    }
                    None => {
                        if let Some(fs) = idx.by_site_any.get(&site) {
                            for &fid in fs {
                                push_seed(fid);
                            }
                        }
                        let imp = if multi_esm {
                            idx.imp_class_any.get(&env_cid_opt).map(Vec::as_slice)
                        } else {
                            Some(idx.imp_all_any.as_slice())
                        };
                        if let Some(fs) = imp {
                            for &fid in fs {
                                if desc_opt.as_ref().is_none_or(|d| d.get(fid.index())) {
                                    push_seed(fid);
                                }
                            }
                        }
                    }
                }
            }
        }

        while let Some(curr) = queue.pop_front() {
            let curr_is_direct = !is_main_or_harness && direct_seeds.get(curr.index());
            for &call_iid in self.callgraph.callers_of(curr) {
                let Some(inst) = self.module.inst(call_iid) else {
                    continue;
                };
                let Some(cf) = self.links.func_of_block(inst.block) else {
                    continue;
                };
                if Some(cf) == self.harness.fid || cf.index() >= n_funcs {
                    continue;
                }
                if fwd_scope_opt.is_some() && cf == owner {
                    continue;
                }
                if curr_is_direct
                    && cf == owner
                    && let Op::Call { callee, .. } = &inst.op
                    && self.val_is_fresh_owner_closure(owner, *callee)
                {
                    continue;
                }
                if reach.set(cf.index()) {
                    queue.push_back(cf);
                }
            }
            if let Some(gap_callers) = self.rev_gap_callers.get(&curr) {
                for &cf in gap_callers {
                    if Some(cf) == self.harness.fid
                        || cf.index() >= n_funcs
                        || reach.get(cf.index())
                    {
                        continue;
                    }
                    if fwd_scope_opt.is_some() && cf == owner {
                        continue;
                    }
                    if curr_is_direct
                        && cf == owner
                        && !self.owner_has_non_fresh_gap_call_to(owner, curr)
                    {
                        continue;
                    }
                    if reach.set(cf.index()) {
                        queue.push_back(cf);
                    }
                }
            }
        }

        if let Some(ref fwd_scope) = fwd_scope_opt {
            reach.and_with(fwd_scope);
        }

        self.outside_env_slot_cone
            .borrow_mut()
            .insert((site, slot), reach);
    }

    #[inline]
    pub(super) fn can_callee_read_env_site(
        &self,
        site: InstId,
        slot: Option<u16>,
        callee: FuncId,
    ) -> bool {
        if self.in_path_replay {
            return true;
        }
        self.ensure_outside_env_slot_cone(site, slot);
        self.outside_env_slot_cone
            .borrow()
            .get(&(site, slot))
            .is_none_or(|r| r.get(callee.index()))
    }

    #[inline]
    pub(super) fn outside_env_slot_cone_intersects(
        &self,
        site: InstId,
        slot: Option<u16>,
        set: &FuncBitSet,
    ) -> bool {
        self.ensure_outside_env_slot_cone(site, slot);
        self.outside_env_slot_cone
            .borrow()
            .get(&(site, slot))
            .is_none_or(|r| r.intersects(set))
    }

    #[inline]
    pub(super) fn is_outside_env_slot_cone_empty(&self, site: InstId, slot: Option<u16>) -> bool {
        self.ensure_outside_env_slot_cone(site, slot);
        self.outside_env_slot_cone
            .borrow()
            .get(&(site, slot))
            .is_some_and(FuncBitSet::is_empty)
    }

    pub(super) fn ensure_outside_site_cone(&self, site: InstId) {
        if self.outside_site_cone.borrow().contains_key(&site) {
            return;
        }
        let n_funcs = self.module.functions.len();
        if self.is_env_alloc_site(site) {
            self.ensure_outside_env_slot_cone(site, None);
            let reach = self
                .outside_env_slot_cone
                .borrow()
                .get(&(site, None))
                .cloned()
                .unwrap_or_else(|| FuncBitSet::new_all_set(n_funcs));
            self.outside_site_cone.borrow_mut().insert(site, reach);
            return;
        }
        self.ensure_heap_site_index();
        let Some(owner) = self.links.inst_func(self.module, site) else {
            self.outside_site_cone
                .borrow_mut()
                .insert(site, FuncBitSet::new_all_set(n_funcs));
            return;
        };
        if self.is_func_main_0_site(site) || Some(owner) == self.harness.fid {
            let _ = self.explicit_callee_uses_heap_site(site, owner);
            let full = self
                .heap_site_cone
                .borrow()
                .get(&site)
                .cloned()
                .unwrap_or_else(|| FuncBitSet::new_all_set(n_funcs));
            self.outside_site_cone.borrow_mut().insert(site, full);
            return;
        }
        let is_rung2 = matches!(*self.oracle.borrow(), Oracle::Rung2(..));
        let mut owner_reenters = !is_rung2;
        if !owner_reenters && let Some(fd) = self.module.func(owner) {
            let entry_iid = fd
                .blocks
                .first()
                .and_then(|&b| self.module.block(b))
                .and_then(|bb| bb.insts.first().copied())
                .unwrap_or(site);
            for &p in &fd.params {
                if self
                    .oracle
                    .borrow()
                    .known_sites_at(p, entry_iid)
                    .contains(site)
                {
                    owner_reenters = true;
                    break;
                }
            }
            if !owner_reenters {
                'check_lex: for &b in &fd.blocks {
                    let Some(bb) = self.module.block(b) else {
                        continue;
                    };
                    for &iid in &bb.insts {
                        if let Some(inst) = self.module.inst(iid)
                            && matches!(
                                inst.op,
                                Op::GetLexVar { .. }
                                    | Op::LoadModuleVar { .. }
                                    | Op::GetModuleNamespace { .. }
                                    | Op::TryGetGlobal { .. }
                            )
                            && let Some(rv) = inst.result
                            && self.oracle.borrow().known_sites_at(rv, iid).contains(site)
                        {
                            owner_reenters = true;
                            break 'check_lex;
                        }
                    }
                }
            }
        }

        let mut reach = FuncBitSet::new(n_funcs);
        let mut queue = VecDeque::new();
        {
            let idx_borrow = self.heap_site_index.borrow();
            if let Some(funcs) = idx_borrow.as_ref().and_then(|idx| idx.by_site.get(&site)) {
                for &fid in funcs {
                    if (fid != owner || owner_reenters)
                        && fid.index() < n_funcs
                        && reach.set(fid.index())
                    {
                        queue.push_back(fid);
                    }
                }
            }
        }

        while let Some(curr) = queue.pop_front() {
            for &call_iid in self.callgraph.callers_of(curr) {
                if let Some(inst) = self.module.inst(call_iid)
                    && let Some(cf) = self.links.func_of_block(inst.block)
                    && Some(cf) != self.harness.fid
                    && (cf != owner || owner_reenters)
                    && cf.index() < n_funcs
                    && reach.set(cf.index())
                {
                    queue.push_back(cf);
                }
            }
            if let Some(gap_callers) = self.rev_gap_callers.get(&curr) {
                for &cf in gap_callers {
                    if Some(cf) != self.harness.fid
                        && (cf != owner || owner_reenters)
                        && cf.index() < n_funcs
                        && reach.set(cf.index())
                    {
                        queue.push_back(cf);
                    }
                }
            }
        }
        self.outside_site_cone.borrow_mut().insert(site, reach);
    }
}
