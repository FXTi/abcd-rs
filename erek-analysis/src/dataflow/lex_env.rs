//! Whole-module static lexical-environment scope-chain index (`#97`).
//!
//! Maps each `GetLexVar`, `PutLexVar`, and `*Private` instruction to canonical
//! `u32` scope IDs and explicit `NewLexEnv` / `NewLexEnvWithName` sites so
//! outer-scope writes (`PutLexVar { level: 0, slot }`) and nested-closure reads
//! (`GetLexVar { level: 1, slot }`) resolve to a shared canonical scope key
//! across Rung 0, Rung 1, `ClosedDispatchIndex`, and `erek-taint`.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

use erek_ir::cfg::{ExceptionHandlerMap, augmented_succs_throwing, block_succs, compute_rpo_with};
use erek_ir::{
    BlockId, Const, ConstId, EnvBase, FuncId, InstId, LexEnvKind, Module, Op, ValueDef, ValueId,
};

use crate::module_link::ModuleLinkTable;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum StaticEnvKey {
    Inst(InstId),
    ImplicitFunc(FuncId),
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct StaticEnvFrame {
    keys: BTreeSet<StaticEnvKey>,
    unknown: bool,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct StaticEnvChain {
    frames: Vec<StaticEnvFrame>,
    tail_unknown: bool,
}

impl StaticEnvChain {
    const MAX_DEPTH: usize = 32;

    fn unknown() -> Self {
        Self {
            frames: Vec::new(),
            tail_unknown: true,
        }
    }

    fn is_bottom(&self) -> bool {
        self.frames.is_empty() && !self.tail_unknown
    }

    fn with_implicit_func(fid: FuncId) -> Self {
        Self {
            frames: vec![StaticEnvFrame {
                keys: BTreeSet::from([StaticEnvKey::ImplicitFunc(fid)]),
                unknown: false,
            }],
            tail_unknown: false,
        }
    }

    fn push_key(&mut self, key: StaticEnvKey) {
        self.frames.push(StaticEnvFrame {
            keys: BTreeSet::from([key]),
            unknown: false,
        });
        if self.frames.len() > Self::MAX_DEPTH {
            let overflow = self.frames.len() - Self::MAX_DEPTH;
            for dropped in self.frames.drain(0..overflow) {
                if dropped.unknown {
                    self.tail_unknown = true;
                }
            }
        }
    }

    fn with_pushed_key(&self, key: StaticEnvKey) -> Self {
        let mut out = self.clone();
        out.push_key(key);
        out
    }

    fn hopped(&self, level: usize) -> Self {
        if level == 0 {
            return self.clone();
        }
        if level >= self.frames.len() {
            return Self {
                frames: Vec::new(),
                tail_unknown: self.tail_unknown,
            };
        }
        Self {
            frames: self.frames[..self.frames.len() - level].to_vec(),
            tail_unknown: self.tail_unknown,
        }
    }

    fn pop_frame(&mut self) {
        let _ = self.frames.pop();
    }

    fn join_into(&mut self, other: &Self) -> bool {
        if other.is_bottom() {
            return false;
        }
        if self.is_bottom() {
            *self = other.clone();
            return true;
        }
        let max_len = self.frames.len().max(other.frames.len());
        let new_tail_unknown = self.tail_unknown || other.tail_unknown;
        if max_len == 0 {
            if self.tail_unknown != new_tail_unknown {
                self.tail_unknown = new_tail_unknown;
                return true;
            }
            return false;
        }
        let mut merged = Vec::with_capacity(max_len);
        for from_top in (0..max_len).rev() {
            let mut keys = BTreeSet::new();
            let mut unknown = false;
            if from_top < self.frames.len() {
                let f = &self.frames[self.frames.len() - 1 - from_top];
                keys.extend(&f.keys);
                unknown |= f.unknown;
            } else {
                unknown |= self.tail_unknown;
            }
            if from_top < other.frames.len() {
                let f = &other.frames[other.frames.len() - 1 - from_top];
                keys.extend(&f.keys);
                unknown |= f.unknown;
            } else {
                unknown |= other.tail_unknown;
            }
            merged.push(StaticEnvFrame { keys, unknown });
        }
        if self.frames != merged || self.tail_unknown != new_tail_unknown {
            self.frames = merged;
            self.tail_unknown = new_tail_unknown;
            true
        } else {
            false
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct StaticEnvState {
    plain: StaticEnvChain,
    sendable: StaticEnvChain,
    patch: StaticEnvChain,
}

impl StaticEnvState {
    fn root_for_func(fid: FuncId) -> Self {
        Self {
            plain: StaticEnvChain::with_implicit_func(fid),
            sendable: StaticEnvChain::with_implicit_func(fid),
            patch: StaticEnvChain::with_implicit_func(fid),
        }
    }

    fn with_fallback_for_func(&self, fid: FuncId) -> Self {
        Self {
            plain: if self.plain.is_bottom() {
                StaticEnvChain::with_implicit_func(fid)
            } else {
                self.plain.clone()
            },
            sendable: if self.sendable.is_bottom() {
                StaticEnvChain::with_implicit_func(fid)
            } else {
                self.sendable.clone()
            },
            patch: if self.patch.is_bottom() {
                StaticEnvChain::with_implicit_func(fid)
            } else {
                self.patch.clone()
            },
        }
    }

    fn chain(&self, kind: LexEnvKind) -> &StaticEnvChain {
        match kind {
            LexEnvKind::Plain => &self.plain,
            LexEnvKind::Sendable => &self.sendable,
            LexEnvKind::Patch => &self.patch,
        }
    }

    fn chain_mut(&mut self, kind: LexEnvKind) -> &mut StaticEnvChain {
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

/// Static lexical-environment scope index (`#97`).
///
/// Maps each `GetLexVar`, `PutLexVar`, and `*Private` instruction to canonical
/// `u32` scope IDs (covering both explicit `NewLexEnv` sites and implicit
/// function-entry frames; `u32::MAX` is reserved as an unmapped wildcard) as
/// well as explicit `NewLexEnv` / `NewLexEnvWithName` allocation [`InstId`]s.
#[derive(Clone, Debug, Default)]
pub struct StaticLexEnvIndex {
    inst_env_ids: HashMap<InstId, Vec<u32>>,
    inst_explicit_sites: HashMap<InstId, Vec<InstId>>,
}

impl StaticLexEnvIndex {
    /// Construct an empty lexical-environment index.
    #[must_use]
    pub fn empty() -> Self {
        Self::default()
    }

    /// Build the whole-module static lexical-environment index over `module`
    /// using pre-instruction throwing exception edges and full fixed-point
    /// iteration (`#97`, `#100(a)`).
    #[must_use]
    pub fn build(module: &Module, links: &ModuleLinkTable) -> Self {
        let _ = links;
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
                        Op::DefineFunc {
                            body,
                            env: EnvBase::Current,
                            ..
                        } => {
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

        let collect_const_funcs = |root: ConstId, out: &mut Vec<FuncId>| {
            let mut visited = HashSet::new();
            let mut stack = vec![root];
            while let Some(cid) = stack.pop() {
                if !visited.insert(cid) {
                    continue;
                }
                match module.consts.get(cid) {
                    Some(Const::MethodRef { func, .. }) => out.push(*func),
                    Some(Const::ArrayLiteral(items) | Const::TypedArrayLiteral { items, .. }) => {
                        for &ch in items.iter().rev() {
                            stack.push(ch);
                        }
                    }
                    Some(Const::ObjectLiteral { keys, values }) => {
                        for &ch in keys.iter().chain(values.iter()).rev() {
                            stack.push(ch);
                        }
                    }
                    Some(Const::LiteralBufferRef(inner)) => stack.push(*inner),
                    _ => {}
                }
            }
        };

        let collect_captured_at = |op: &Op, out: &mut Vec<FuncId>| {
            out.clear();
            match op {
                Op::DefineFunc { body, .. } => {
                    out.push(*body);
                }
                Op::AllocClosure { func }
                | Op::CreateGenerator { func }
                | Op::CreateAsyncGenerator { func }
                | Op::DefineMethod { func, .. } => {
                    if let Some(fset) = val_funcs.get(func.index()) {
                        out.extend(fset.iter().copied());
                    }
                }
                Op::DefineGetterSetterByValue { getter, setter, .. } => {
                    if let Some(fset) = val_funcs.get(getter.index()) {
                        out.extend(fset.iter().copied());
                    }
                    if let Some(fset) = val_funcs.get(setter.index()) {
                        out.extend(fset.iter().copied());
                    }
                }
                Op::DefineClass(cls) | Op::DefineSendableClass(cls) => {
                    out.push(cls.ctor);
                    collect_const_funcs(cls.members, out);
                }
                Op::AllocObject { shape } => {
                    collect_const_funcs(*shape, out);
                }
                Op::AllocArray { shape: Some(shape) } => {
                    collect_const_funcs(*shape, out);
                }
                _ => {}
            }
        };

        // Identify functions that have at least one enclosing creator in the module;
        // root functions (`!has_enclosing_creator[fi]`) start with `[ImplicitFunc(fid)]`.
        let mut has_enclosing_creator = vec![false; n_funcs];
        let mut captured_buf = Vec::new();
        for (fi, fd) in module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    collect_captured_at(&inst.op, &mut captured_buf);
                    for &child_fid in &captured_buf {
                        let ci = child_fid.index();
                        if ci < n_funcs && child_fid != fid {
                            has_enclosing_creator[ci] = true;
                        }
                    }
                }
            }
        }

        let mut entry_env: Vec<StaticEnvState> = (0..n_funcs)
            .map(|fi| {
                if has_enclosing_creator[fi] {
                    StaticEnvState::default()
                } else {
                    StaticEnvState::root_for_func(FuncId::new(fi as u32))
                }
            })
            .collect();

        // Precompute per-function RPO block lists, `ExceptionHandlerMap`s, and
        // whether each function uses SSA environment values (`GetEnv` / `EnvBase::Value`).
        let mut func_exc_maps: Vec<Option<ExceptionHandlerMap>> = Vec::with_capacity(n_funcs);
        let mut func_rpos: Vec<Vec<BlockId>> = Vec::with_capacity(n_funcs);
        let mut func_block_idx: Vec<HashMap<BlockId, usize>> = Vec::with_capacity(n_funcs);
        let mut func_has_ssa_env: Vec<bool> = Vec::with_capacity(n_funcs);
        for (fi, fd) in module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            if fd.blocks.is_empty() {
                func_exc_maps.push(None);
                func_rpos.push(Vec::new());
                func_block_idx.push(HashMap::new());
                func_has_ssa_env.push(false);
                continue;
            }
            let mut has_ssa_env = false;
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    if let Some(inst) = module.inst(iid)
                        && matches!(
                            inst.op,
                            Op::GetEnv { .. }
                                | Op::NewLexEnv {
                                    parent: EnvBase::Value(_),
                                    ..
                                }
                                | Op::NewLexEnvWithName {
                                    parent: EnvBase::Value(_),
                                    ..
                                }
                                | Op::GetLexVar {
                                    env: EnvBase::Value(_),
                                    ..
                                }
                                | Op::PutLexVar {
                                    env: EnvBase::Value(_),
                                    ..
                                }
                                | Op::DefineFunc {
                                    env: EnvBase::Value(_),
                                    ..
                                }
                        )
                    {
                        has_ssa_env = true;
                        break;
                    }
                }
                if has_ssa_env {
                    break;
                }
            }
            let exc_map = ExceptionHandlerMap::build(module, fid);
            let rpo = match fd.entry() {
                Some(entry) => compute_rpo_with(entry, &fd.blocks, |b| match &exc_map {
                    Some(em) => augmented_succs_throwing(module, em, b),
                    None => block_succs(module, b),
                }),
                None => Vec::new(),
            };
            let mut bmap = HashMap::with_capacity(rpo.len());
            for (bi, &b) in rpo.iter().enumerate() {
                bmap.insert(b, bi);
            }
            func_exc_maps.push(exc_map);
            func_rpos.push(rpo);
            func_block_idx.push(bmap);
            func_has_ssa_env.push(has_ssa_env);
        }

        let lookup_val_env =
            |val_env: &HashMap<ValueId, StaticEnvChain>, v: ValueId| -> StaticEnvChain {
                if let Some(c) = val_env.get(&v) {
                    return c.clone();
                }
                match module.value(v).map(|val| val.def) {
                    Some(ValueDef::Inst(def_iid)) => match module.inst(def_iid).map(|i| &i.op) {
                        Some(
                            Op::NewLexEnv { .. }
                            | Op::NewLexEnvWithName { .. }
                            | Op::GetEnv { .. }
                            | Op::Mov { .. }
                            | Op::Phi { .. },
                        ) => StaticEnvChain::default(),
                        _ => StaticEnvChain::unknown(),
                    },
                    _ => StaticEnvChain::unknown(),
                }
            };

        let solve_intraprocedural =
            |rpo: &[BlockId],
             block_to_idx: &HashMap<BlockId, usize>,
             exc_map: Option<&ExceptionHandlerMap>,
             has_ssa_env: bool,
             init_entry: StaticEnvState|
             -> (Vec<StaticEnvState>, HashMap<ValueId, StaticEnvChain>) {
                let mut block_in = vec![StaticEnvState::default(); rpo.len()];
                let mut val_env: HashMap<ValueId, StaticEnvChain> = HashMap::new();
                if rpo.is_empty() {
                    return (block_in, val_env);
                }
                block_in[0] = init_entry;
                let mut in_work = vec![false; rpo.len()];
                let mut work: VecDeque<usize> = VecDeque::new();
                for (bi, flag) in in_work.iter_mut().enumerate() {
                    *flag = true;
                    work.push_back(bi);
                }
                while let Some(bi) = work.pop_front() {
                    in_work[bi] = false;
                    let b = rpo[bi];
                    let mut state = block_in[bi].clone();
                    let mut val_changed = false;
                    let handlers: &[BlockId] = match exc_map {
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
                                Op::NewLexEnv { parent, kind, .. } => match *parent {
                                    EnvBase::Current => {
                                        state.chain_mut(*kind).push_key(StaticEnvKey::Inst(iid));
                                        if has_ssa_env && let Some(res) = inst.result {
                                            let next = state.chain(*kind).clone();
                                            val_changed |=
                                                val_env.entry(res).or_default().join_into(&next);
                                        }
                                    }
                                    EnvBase::Value(pv) => {
                                        if has_ssa_env && let Some(res) = inst.result {
                                            let base = lookup_val_env(&val_env, pv);
                                            let next =
                                                base.with_pushed_key(StaticEnvKey::Inst(iid));
                                            val_changed |=
                                                val_env.entry(res).or_default().join_into(&next);
                                        }
                                    }
                                },
                                Op::NewLexEnvWithName { parent, .. } => match *parent {
                                    EnvBase::Current => {
                                        state
                                            .chain_mut(LexEnvKind::Plain)
                                            .push_key(StaticEnvKey::Inst(iid));
                                        if has_ssa_env && let Some(res) = inst.result {
                                            let next = state.chain(LexEnvKind::Plain).clone();
                                            val_changed |=
                                                val_env.entry(res).or_default().join_into(&next);
                                        }
                                    }
                                    EnvBase::Value(pv) => {
                                        if has_ssa_env && let Some(res) = inst.result {
                                            let base = lookup_val_env(&val_env, pv);
                                            let next =
                                                base.with_pushed_key(StaticEnvKey::Inst(iid));
                                            val_changed |=
                                                val_env.entry(res).or_default().join_into(&next);
                                        }
                                    }
                                },
                                Op::PopLexEnv => {
                                    state.chain_mut(LexEnvKind::Plain).pop_frame();
                                }
                                Op::GetEnv { env, level } if has_ssa_env => {
                                    if let Some(res) = inst.result {
                                        let base = match *env {
                                            EnvBase::Current => {
                                                state.chain(LexEnvKind::Plain).clone()
                                            }
                                            EnvBase::Value(ev) => lookup_val_env(&val_env, ev),
                                        };
                                        let hopped = base.hopped(*level as usize);
                                        val_changed |=
                                            val_env.entry(res).or_default().join_into(&hopped);
                                    }
                                }
                                Op::Mov { src } if has_ssa_env => {
                                    if let Some(res) = inst.result {
                                        let src_chain = lookup_val_env(&val_env, *src);
                                        val_changed |=
                                            val_env.entry(res).or_default().join_into(&src_chain);
                                    }
                                }
                                Op::Phi { entries } if has_ssa_env => {
                                    if let Some(res) = inst.result {
                                        if entries.is_empty() {
                                            val_changed |= val_env
                                                .entry(res)
                                                .or_default()
                                                .join_into(&StaticEnvChain::unknown());
                                        } else {
                                            for (_, inc) in entries {
                                                let inc_chain = lookup_val_env(&val_env, *inc);
                                                val_changed |= val_env
                                                    .entry(res)
                                                    .or_default()
                                                    .join_into(&inc_chain);
                                            }
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    if val_changed {
                        // Re-evaluate reachable blocks so downstream `Mov` / `Phi` / `GetEnv`
                        // consumers of updated SSA environment values converge to fixed point.
                        for (other_bi, flag) in in_work.iter_mut().enumerate() {
                            if !*flag {
                                *flag = true;
                                work.push_back(other_bi);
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
                (block_in, val_env)
            };

        let mut fn_queue: VecDeque<FuncId> = (0..n_funcs)
            .filter(|&fi| !has_enclosing_creator[fi])
            .map(|fi| FuncId::new(fi as u32))
            .collect();
        let mut in_fn_queue: Vec<bool> =
            (0..n_funcs).map(|fi| !has_enclosing_creator[fi]).collect();

        // Also seed any SCC of mutually-capturing functions that has no external root.
        for (fi, queued) in in_fn_queue.iter_mut().enumerate() {
            if !*queued {
                *queued = true;
                fn_queue.push_back(FuncId::new(fi as u32));
            }
        }

        while let Some(fid) = fn_queue.pop_front() {
            let fi = fid.index();
            in_fn_queue[fi] = false;
            let rpo = &func_rpos[fi];
            if rpo.is_empty() {
                continue;
            }
            let (block_in, val_env) = solve_intraprocedural(
                rpo,
                &func_block_idx[fi],
                func_exc_maps[fi].as_ref(),
                func_has_ssa_env[fi],
                entry_env[fi].clone(),
            );
            for (bi, &b) in rpo.iter().enumerate() {
                let mut state = block_in[bi].clone();
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::NewLexEnv {
                            parent: EnvBase::Current,
                            kind,
                            ..
                        } => {
                            state.chain_mut(*kind).push_key(StaticEnvKey::Inst(iid));
                        }
                        Op::NewLexEnvWithName {
                            parent: EnvBase::Current,
                            ..
                        } => {
                            state
                                .chain_mut(LexEnvKind::Plain)
                                .push_key(StaticEnvKey::Inst(iid));
                        }
                        Op::PopLexEnv => {
                            state.chain_mut(LexEnvKind::Plain).pop_frame();
                        }
                        _ => {}
                    }
                    if let Op::DefineFunc {
                        body,
                        env: EnvBase::Value(ev),
                        ..
                    } = &inst.op
                    {
                        let ci = body.index();
                        if ci < n_funcs && *body != fid {
                            let ev_chain = lookup_val_env(&val_env, *ev);
                            let child_state = StaticEnvState {
                                plain: ev_chain.clone(),
                                sendable: ev_chain,
                                patch: StaticEnvChain::default(),
                            };
                            if entry_env[ci].join_into(&child_state) && !in_fn_queue[ci] {
                                in_fn_queue[ci] = true;
                                fn_queue.push_back(*body);
                            }
                        }
                        continue;
                    }
                    collect_captured_at(&inst.op, &mut captured_buf);
                    for &child_fid in &captured_buf {
                        let ci = child_fid.index();
                        if ci < n_funcs
                            && child_fid != fid
                            && entry_env[ci].join_into(&state)
                            && !in_fn_queue[ci]
                        {
                            in_fn_queue[ci] = true;
                            fn_queue.push_back(child_fid);
                        }
                    }
                }
            }
        }

        let mut key_to_id: BTreeMap<StaticEnvKey, u32> = BTreeMap::new();
        let mut intern_env_key = |key: StaticEnvKey| -> u32 {
            if let Some(&id) = key_to_id.get(&key) {
                return id;
            }
            let next = (key_to_id.len() as u64).min(u64::from(u32::MAX - 1)) as u32;
            key_to_id.insert(key, next);
            next
        };

        let mut inst_env_ids: HashMap<InstId, Vec<u32>> = HashMap::new();
        let mut inst_explicit_sites: HashMap<InstId, Vec<InstId>> = HashMap::new();

        for fi in 0..n_funcs {
            let rpo = &func_rpos[fi];
            if rpo.is_empty() {
                continue;
            }
            let fid = FuncId::new(fi as u32);
            let init_state = entry_env[fi].with_fallback_for_func(fid);
            let (block_in, val_env) = solve_intraprocedural(
                rpo,
                &func_block_idx[fi],
                func_exc_maps[fi].as_ref(),
                func_has_ssa_env[fi],
                init_state,
            );
            for (bi, &b) in rpo.iter().enumerate() {
                let mut state = block_in[bi].clone();
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::NewLexEnv {
                            parent: EnvBase::Current,
                            kind,
                            ..
                        } => {
                            state.chain_mut(*kind).push_key(StaticEnvKey::Inst(iid));
                        }
                        Op::NewLexEnvWithName {
                            parent: EnvBase::Current,
                            ..
                        } => {
                            state
                                .chain_mut(LexEnvKind::Plain)
                                .push_key(StaticEnvKey::Inst(iid));
                        }
                        Op::PopLexEnv => {
                            state.chain_mut(LexEnvKind::Plain).pop_frame();
                        }
                        Op::GetLexVar {
                            env, level, kind, ..
                        }
                        | Op::PutLexVar {
                            env, level, kind, ..
                        } => {
                            let val_chain;
                            let chain = match *env {
                                EnvBase::Current => state.chain(*kind),
                                EnvBase::Value(ev) => {
                                    val_chain = lookup_val_env(&val_env, ev);
                                    &val_chain
                                }
                            };
                            let lvl = *level as usize;
                            if lvl < chain.frames.len() {
                                let frame = &chain.frames[chain.frames.len() - 1 - lvl];
                                if !frame.unknown && !frame.keys.is_empty() {
                                    let mut ids = Vec::with_capacity(frame.keys.len());
                                    let mut ex = Vec::new();
                                    for &k in &frame.keys {
                                        if let StaticEnvKey::Inst(s) = k {
                                            ex.push(s);
                                        }
                                        let eid = intern_env_key(k);
                                        if !ids.contains(&eid) {
                                            ids.push(eid);
                                        }
                                    }
                                    if !ex.is_empty() {
                                        inst_explicit_sites.insert(iid, ex);
                                    }
                                    if !ids.is_empty() {
                                        inst_env_ids.insert(iid, ids);
                                    }
                                }
                            }
                        }
                        Op::LoadPrivate { level, .. }
                        | Op::StorePrivate { level, .. }
                        | Op::DefinePrivate { level, .. } => {
                            let chain = state.chain(LexEnvKind::Plain);
                            let lvl = *level as usize;
                            if lvl < chain.frames.len() {
                                let frame = &chain.frames[chain.frames.len() - 1 - lvl];
                                if !frame.unknown {
                                    let sites: Vec<InstId> = frame
                                        .keys
                                        .iter()
                                        .filter_map(|k| match *k {
                                            StaticEnvKey::Inst(s) => Some(s),
                                            StaticEnvKey::ImplicitFunc(_) => None,
                                        })
                                        .collect();
                                    if !sites.is_empty() {
                                        inst_explicit_sites.insert(iid, sites);
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        Self {
            inst_env_ids,
            inst_explicit_sites,
        }
    }

    /// Canonical `u32` scope IDs resolved for a `GetLexVar` / `PutLexVar` at `inst`
    /// (`u32::MAX` is never emitted and may be used as a wildcard sentinel).
    #[must_use]
    #[inline]
    pub fn env_ids_at(&self, inst: InstId) -> &[u32] {
        self.inst_env_ids.get(&inst).map_or(&[], Vec::as_slice)
    }

    /// Explicit `NewLexEnv` / `NewLexEnvWithName` allocation sites resolved at `inst`.
    #[must_use]
    #[inline]
    pub fn explicit_sites_at(&self, inst: InstId) -> &[InstId] {
        self.inst_explicit_sites
            .get(&inst)
            .map_or(&[], Vec::as_slice)
    }
}

#[cfg(test)]
mod tests {
    use erek_ir::CallKind;

    use super::*;
    use crate::testutil::{
        add_block, add_exception_param, add_func_named, add_param, add_try, emit, emit_void,
        entry_of, link, load_number, mk_module,
    };

    fn inst_of(m: &Module, v: ValueId) -> InstId {
        match m.value(v).expect("value").def {
            ValueDef::Inst(i) => i,
            other => panic!("expected Inst, got {other:?}"),
        }
    }

    #[test]
    fn pre_throw_catch_state_before_pop_lex_env_preserves_env_site() {
        let mut m = mk_module();
        let f = add_func_named(&mut m, "try_pop");
        let p_fn = add_param(&mut m, f, 0);
        let b_try = entry_of(&m, f);
        let b_catch = add_block(&mut m, f);
        let b_done = add_block(&mut m, f);

        let e1 = emit(
            &mut m,
            b_try,
            Op::NewLexEnv {
                parent: EnvBase::Current,
                num_vars: 1,
                kind: LexEnvKind::Plain,
            },
        );
        let e1_iid = inst_of(&m, e1);
        let v = load_number(&mut m, b_try, 42.0);
        let put_iid = emit_void(
            &mut m,
            b_try,
            Op::PutLexVar {
                env: EnvBase::Current,
                level: 0,
                slot: 0,
                value: v,
                kind: LexEnvKind::Plain,
            },
        );
        // Throwing call BEFORE `PopLexEnv`!
        let _ = emit(
            &mut m,
            b_try,
            Op::Call {
                callee: p_fn,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_try, Op::PopLexEnv);
        emit_void(&mut m, b_try, Op::Branch { dest: b_done });

        let exc = add_exception_param(&mut m, b_catch);
        let get_v = emit(
            &mut m,
            b_catch,
            Op::GetLexVar {
                env: EnvBase::Current,
                level: 0,
                slot: 0,
                kind: LexEnvKind::Plain,
            },
        );
        let get_iid = inst_of(&m, get_v);
        emit_void(&mut m, b_catch, Op::Branch { dest: b_done });
        emit_void(&mut m, b_done, Op::Return { value: None });
        link(&mut m, b_try, b_done);
        link(&mut m, b_catch, b_done);
        add_try(&mut m, f, vec![b_try], b_catch, exc);

        let links = ModuleLinkTable::build(&m);
        let idx = StaticLexEnvIndex::build(&m, &links);
        assert_eq!(idx.explicit_sites_at(put_iid), &[e1_iid]);
        assert_eq!(idx.explicit_sites_at(get_iid), &[e1_iid]);
        assert_eq!(idx.env_ids_at(put_iid), idx.env_ids_at(get_iid));
    }

    #[test]
    fn implicit_outer_frame_plus_inner_new_lex_env_and_patch_separation() {
        let mut m = mk_module();
        let outer = add_func_named(&mut m, "outer");
        let inner = add_func_named(&mut m, "inner");

        let b_out = entry_of(&m, outer);
        let v_plain = load_number(&mut m, b_out, 1.0);
        let v_patch = load_number(&mut m, b_out, 2.0);
        let _ = emit(
            &mut m,
            b_out,
            Op::NewLexEnv {
                parent: EnvBase::Current,
                num_vars: 1,
                kind: LexEnvKind::Patch,
            },
        );
        // `outer` has NO `Plain` `NewLexEnv`: writes `Plain` at `level: 0` (implicit frame),
        // and `Patch` at `level: 0` (explicit `Patch` frame — must NOT alias `Plain`!).
        let put_plain = emit_void(
            &mut m,
            b_out,
            Op::PutLexVar {
                env: EnvBase::Current,
                level: 0,
                slot: 0,
                value: v_plain,
                kind: LexEnvKind::Plain,
            },
        );
        let put_patch = emit_void(
            &mut m,
            b_out,
            Op::PutLexVar {
                env: EnvBase::Current,
                level: 0,
                slot: 0,
                value: v_patch,
                kind: LexEnvKind::Patch,
            },
        );
        let _ = emit(
            &mut m,
            b_out,
            Op::DefineFunc {
                body: inner,
                env: EnvBase::Current,
                length: 0,
                captures: Vec::new(),
            },
        );
        emit_void(&mut m, b_out, Op::Return { value: None });

        // `inner` pushes 1 local `Plain` `NewLexEnv(e_in)`, then reads `level: 1` -> `ImplicitFunc(outer)`!
        let b_in = entry_of(&m, inner);
        let e_in = emit(
            &mut m,
            b_in,
            Op::NewLexEnv {
                parent: EnvBase::Current,
                num_vars: 1,
                kind: LexEnvKind::Plain,
            },
        );
        let get_local = emit(
            &mut m,
            b_in,
            Op::GetLexVar {
                env: EnvBase::Current,
                level: 0,
                slot: 0,
                kind: LexEnvKind::Plain,
            },
        );
        let get_outer = emit(
            &mut m,
            b_in,
            Op::GetLexVar {
                env: EnvBase::Current,
                level: 1,
                slot: 0,
                kind: LexEnvKind::Plain,
            },
        );
        emit_void(&mut m, b_in, Op::Return { value: None });

        let links = ModuleLinkTable::build(&m);
        let idx = StaticLexEnvIndex::build(&m, &links);
        assert!(!idx.env_ids_at(put_plain).is_empty());
        assert_eq!(
            idx.env_ids_at(inst_of(&m, get_outer)),
            idx.env_ids_at(put_plain)
        );
        assert_ne!(idx.env_ids_at(put_plain), idx.env_ids_at(put_patch));
        assert_eq!(
            idx.explicit_sites_at(inst_of(&m, get_local)),
            &[inst_of(&m, e_in)]
        );
    }

    #[test]
    fn six_deep_nested_closure_chain_converges_completely() {
        let mut m = mk_module();
        let mut fns = Vec::new();
        // Reverse arena order (`f6 .. f0`) so fixed-point requires > 4 interprocedural hops!
        for depth in (0..=6).rev() {
            fns.push(add_func_named(&mut m, &format!("depth_{depth}")));
        }
        fns.reverse(); // `fns[0]` is outermost, `fns[6]` is innermost leaf!

        let b0 = entry_of(&m, fns[0]);
        let root_env = emit(
            &mut m,
            b0,
            Op::NewLexEnv {
                parent: EnvBase::Current,
                num_vars: 1,
                kind: LexEnvKind::Plain,
            },
        );
        let val = load_number(&mut m, b0, 99.0);
        let put0 = emit_void(
            &mut m,
            b0,
            Op::PutLexVar {
                env: EnvBase::Current,
                level: 0,
                slot: 0,
                value: val,
                kind: LexEnvKind::Plain,
            },
        );
        let _ = emit(
            &mut m,
            b0,
            Op::DefineFunc {
                body: fns[1],
                env: EnvBase::Current,
                length: 0,
                captures: Vec::new(),
            },
        );
        emit_void(&mut m, b0, Op::Return { value: None });

        for d in 1..6 {
            let bd = entry_of(&m, fns[d]);
            let _ = emit(
                &mut m,
                bd,
                Op::NewLexEnv {
                    parent: EnvBase::Current,
                    num_vars: 1,
                    kind: LexEnvKind::Plain,
                },
            );
            let _ = emit(
                &mut m,
                bd,
                Op::DefineFunc {
                    body: fns[d + 1],
                    env: EnvBase::Current,
                    length: 0,
                    captures: Vec::new(),
                },
            );
            emit_void(&mut m, bd, Op::Return { value: None });
        }

        let b6 = entry_of(&m, fns[6]);
        let leaf_get = emit(
            &mut m,
            b6,
            Op::GetLexVar {
                env: EnvBase::Current,
                level: 5,
                slot: 0,
                kind: LexEnvKind::Plain,
            },
        );
        emit_void(&mut m, b6, Op::Return { value: None });

        let links = ModuleLinkTable::build(&m);
        let idx = StaticLexEnvIndex::build(&m, &links);
        assert_eq!(
            idx.explicit_sites_at(inst_of(&m, leaf_get)),
            &[inst_of(&m, root_env)]
        );
        assert_eq!(idx.env_ids_at(inst_of(&m, leaf_get)), idx.env_ids_at(put0));
    }

    #[test]
    fn ssa_env_base_value_and_get_env_resolve_across_closures_and_degrade_unknown() {
        let mut m = mk_module();
        let outer = add_func_named(&mut m, "hermes_outer");
        let mid = add_func_named(&mut m, "hermes_mid");
        let leaf = add_func_named(&mut m, "hermes_leaf");
        let unk_param = add_param(&mut m, outer, 0);

        // `outer`: allocates `e0` (`NewLexEnv { parent: Current }`), stores via `EnvBase::Value(e0)`,
        // captures `e0` explicitly in `DefineFunc { body: mid, env: EnvBase::Value(e0) }`,
        // AND accesses an unknown parameter env `unk_param` (which must yield `&[]`).
        let b_out = entry_of(&m, outer);
        let e0 = emit(
            &mut m,
            b_out,
            Op::NewLexEnv {
                parent: EnvBase::Current,
                num_vars: 2,
                kind: LexEnvKind::Plain,
            },
        );
        let e0_iid = inst_of(&m, e0);
        let v_sec = load_number(&mut m, b_out, 77.0);
        let put_e0 = emit_void(
            &mut m,
            b_out,
            Op::PutLexVar {
                env: EnvBase::Value(e0),
                level: 0,
                slot: 1,
                value: v_sec,
                kind: LexEnvKind::Plain,
            },
        );
        let get_unk = emit(
            &mut m,
            b_out,
            Op::GetLexVar {
                env: EnvBase::Value(unk_param),
                level: 0,
                slot: 0,
                kind: LexEnvKind::Plain,
            },
        );
        let _ = emit(
            &mut m,
            b_out,
            Op::DefineFunc {
                body: mid,
                env: EnvBase::Value(e0),
                captures: Vec::new(),
                length: 0,
            },
        );
        emit_void(&mut m, b_out, Op::Return { value: None });

        // `mid`: `p0 = GetEnv { env: Current, level: 0 }`, `e1 = NewLexEnv { parent: Value(p0) }`,
        // `DefineFunc { body: leaf, env: Value(e1) }`.
        let b_mid = entry_of(&m, mid);
        let p0 = emit(
            &mut m,
            b_mid,
            Op::GetEnv {
                env: EnvBase::Current,
                level: 0,
            },
        );
        let e1 = emit(
            &mut m,
            b_mid,
            Op::NewLexEnv {
                parent: EnvBase::Value(p0),
                num_vars: 1,
                kind: LexEnvKind::Plain,
            },
        );
        let e1_iid = inst_of(&m, e1);
        let put_e1 = emit_void(
            &mut m,
            b_mid,
            Op::PutLexVar {
                env: EnvBase::Value(e1),
                level: 0,
                slot: 0,
                value: v_sec,
                kind: LexEnvKind::Plain,
            },
        );
        let _ = emit(
            &mut m,
            b_mid,
            Op::DefineFunc {
                body: leaf,
                env: EnvBase::Value(e1),
                captures: Vec::new(),
                length: 0,
            },
        );
        emit_void(&mut m, b_mid, Op::Return { value: None });

        // `leaf`: tests BOTH `GetEnv { env: Current, level: 1 }` and `GetEnv { env: Value(l0), level: 1 }`.
        let b_leaf = entry_of(&m, leaf);
        let l0 = emit(
            &mut m,
            b_leaf,
            Op::GetEnv {
                env: EnvBase::Current,
                level: 0,
            },
        );
        let l0_mov = emit(&mut m, b_leaf, Op::Mov { src: l0 });
        let l1_via_cur = emit(
            &mut m,
            b_leaf,
            Op::GetEnv {
                env: EnvBase::Current,
                level: 1,
            },
        );
        let l1_via_val = emit(
            &mut m,
            b_leaf,
            Op::GetEnv {
                env: EnvBase::Value(l0_mov),
                level: 1,
            },
        );
        let get_mid_slot = emit(
            &mut m,
            b_leaf,
            Op::GetLexVar {
                env: EnvBase::Value(l0_mov),
                level: 0,
                slot: 0,
                kind: LexEnvKind::Plain,
            },
        );
        let get_outer_via_cur = emit(
            &mut m,
            b_leaf,
            Op::GetLexVar {
                env: EnvBase::Value(l1_via_cur),
                level: 0,
                slot: 1,
                kind: LexEnvKind::Plain,
            },
        );
        let get_outer_via_val = emit(
            &mut m,
            b_leaf,
            Op::GetLexVar {
                env: EnvBase::Value(l1_via_val),
                level: 0,
                slot: 1,
                kind: LexEnvKind::Plain,
            },
        );
        emit_void(&mut m, b_leaf, Op::Return { value: None });

        let links = ModuleLinkTable::build(&m);
        let idx = StaticLexEnvIndex::build(&m, &links);
        assert_eq!(idx.explicit_sites_at(put_e0), &[e0_iid]);
        assert_eq!(idx.explicit_sites_at(put_e1), &[e1_iid]);
        assert!(idx.env_ids_at(inst_of(&m, get_unk)).is_empty());
        assert_eq!(idx.explicit_sites_at(inst_of(&m, get_mid_slot)), &[e1_iid]);
        assert_eq!(
            idx.explicit_sites_at(inst_of(&m, get_outer_via_cur)),
            &[e0_iid]
        );
        assert_eq!(
            idx.explicit_sites_at(inst_of(&m, get_outer_via_val)),
            &[e0_iid]
        );
        assert_eq!(
            idx.env_ids_at(inst_of(&m, get_outer_via_val)),
            idx.env_ids_at(put_e0)
        );
    }
}
