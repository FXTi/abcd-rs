//! Initializer CFG reachability/dominance (`InitCfgInfo`), closed synchronous
//! IIFE discovery (`discover_closed_iifes`), and non-cyclic ESM import graph
//! classification for [`super::ConstStringAnalysis`].

use std::collections::{HashMap, HashSet, VecDeque};

use erek_ir::module::ImportDecl;
use erek_ir::{
    BlockId, CallKind, ClassId, Const, ConstId, EdgeKind, FuncId, FunctionKind, InstId, Module, Op,
    SuperKey, Sym, ValueDef, ValueId,
};

use crate::dataflow::callable::const_string_sym;
use crate::dataflow::heap::peel_movs;
use crate::frame::frame_slots_of;
use crate::module_link::ModuleLinkTable;

const MAX_INIT_CFG_BLOCKS: usize = 512;

/// Precomputed normal/exception-aware post-dominator, dominator, loop-membership,
/// and call-reachability summary for a `func_main_0` / `<cctor>` / closed-IIFE
/// initializer (`<= 512` blocks, iterative BFS, zero recursion).
pub(super) struct InitCfgInfo {
    block_idx: HashMap<BlockId, usize>,
    all_succs: Vec<Vec<usize>>,
    reachable_rets: Vec<usize>,
    reaches_normal_ret: Vec<bool>,
    has_exc_succ_to_ret: Vec<bool>,
    postdom_entry: Vec<bool>,
    dom_from: Vec<Vec<bool>>,
    non_empty_all_reach: Vec<Vec<bool>>,
    in_loop: Vec<bool>,
    call_ords: Vec<Vec<u32>>,
    first_call_ord: Vec<Option<u32>>,
    last_call_ord: Vec<Option<u32>>,
    reaches_call_block: Vec<bool>,
    reached_from_call_block: Vec<bool>,
    pub(super) has_any_call: bool,
}

fn bfs_cfg_reach(
    n: usize,
    succs: &[Vec<usize>],
    start: usize,
    forbidden: Option<usize>,
) -> Vec<bool> {
    let mut vis = vec![false; n];
    if start >= n || forbidden == Some(start) {
        return vis;
    }
    let mut q = VecDeque::new();
    vis[start] = true;
    q.push_back(start);
    while let Some(u) = q.pop_front() {
        for &v in &succs[u] {
            if forbidden != Some(v) && !vis[v] {
                vis[v] = true;
                q.push_back(v);
            }
        }
    }
    vis
}

impl InitCfgInfo {
    pub(super) fn build(
        module: &Module,
        blocks: &[BlockId],
        pure_non_ext_calls: &HashSet<InstId>,
    ) -> Option<Self> {
        let n = blocks.len();
        if n == 0 || n > MAX_INIT_CFG_BLOCKS {
            return None;
        }
        let mut block_idx = HashMap::with_capacity(n);
        for (idx, &bid) in blocks.iter().enumerate() {
            block_idx.insert(bid, idx);
        }
        let mut norm_succs: Vec<Vec<usize>> = vec![Vec::new(); n];
        let mut all_succs: Vec<Vec<usize>> = vec![Vec::new(); n];
        let mut exc_succs: Vec<Vec<usize>> = vec![Vec::new(); n];
        let mut ret_blocks: Vec<usize> = Vec::new();
        let mut call_ords: Vec<Vec<u32>> = vec![Vec::new(); n];
        let mut first_call_ord: Vec<Option<u32>> = vec![None; n];
        let mut last_call_ord: Vec<Option<u32>> = vec![None; n];
        let mut has_any_call = false;

        let push_edge = |succs: &mut [Vec<usize>], u: usize, v: usize| {
            if !succs[u].contains(&v) {
                succs[u].push(v);
            }
        };

        for (idx, &bid) in blocks.iter().enumerate() {
            let Some(bb) = module.block(bid) else {
                continue;
            };
            for edge in &bb.preds {
                if let Some(&from_idx) = block_idx.get(&edge.from) {
                    push_edge(&mut all_succs, from_idx, idx);
                    if edge.kind == EdgeKind::Normal {
                        push_edge(&mut norm_succs, from_idx, idx);
                    } else {
                        push_edge(&mut exc_succs, from_idx, idx);
                    }
                }
            }
            for (ord, &iid) in bb.insts.iter().enumerate() {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::Return { .. } => {
                        if !ret_blocks.contains(&idx) {
                            ret_blocks.push(idx);
                        }
                    }
                    Op::Branch { .. } | Op::CondBranch { .. } | Op::Switch(_) => {
                        for d in &erek_ir::cfg::normal_succs(&inst.op) {
                            if let Some(&d_idx) = block_idx.get(d) {
                                push_edge(&mut norm_succs, idx, d_idx);
                                push_edge(&mut all_succs, idx, d_idx);
                            }
                        }
                    }
                    Op::Call { .. } if !pure_non_ext_calls.contains(&iid) => {
                        let o = ord as u32;
                        has_any_call = true;
                        call_ords[idx].push(o);
                        if first_call_ord[idx].is_none() {
                            first_call_ord[idx] = Some(o);
                        }
                        last_call_ord[idx] = Some(o);
                    }
                    Op::RequireModule { .. } => {
                        let o = ord as u32;
                        has_any_call = true;
                        call_ords[idx].push(o);
                        if first_call_ord[idx].is_none() {
                            first_call_ord[idx] = Some(o);
                        }
                        last_call_ord[idx] = Some(o);
                    }
                    _ => {}
                }
            }
        }

        let reachable = bfs_cfg_reach(n, &all_succs, 0, None);
        let reachable_rets: Vec<usize> =
            ret_blocks.into_iter().filter(|&rb| reachable[rb]).collect();

        let mut postdom_entry = vec![false; n];
        let mut dom_from = vec![vec![false; n]; n];
        if reachable[0] {
            dom_from[0] = reachable.clone();
            if !reachable_rets.is_empty() {
                postdom_entry[0] = true;
            }
            for b in 1..n {
                if !reachable[b] {
                    continue;
                }
                let without_b = bfs_cfg_reach(n, &all_succs, 0, Some(b));
                for t in 0..n {
                    if reachable[t] && !without_b[t] {
                        dom_from[b][t] = true;
                    }
                }
                if !reachable_rets.is_empty() && reachable_rets.iter().all(|&rb| !without_b[rb]) {
                    postdom_entry[b] = true;
                }
            }
        }

        let mut non_empty_all_reach = vec![vec![false; n]; n];
        for (u, u_succs) in all_succs.iter().enumerate() {
            let mut q = VecDeque::new();
            for &s in u_succs {
                if !non_empty_all_reach[u][s] {
                    non_empty_all_reach[u][s] = true;
                    q.push_back(s);
                }
            }
            while let Some(cur) = q.pop_front() {
                for &nxt in &all_succs[cur] {
                    if !non_empty_all_reach[u][nxt] {
                        non_empty_all_reach[u][nxt] = true;
                        q.push_back(nxt);
                    }
                }
            }
        }

        let mut reaches_normal_ret = vec![false; n];
        for u in 0..n {
            reaches_normal_ret[u] = reachable[u]
                && reachable_rets
                    .iter()
                    .any(|&rb| rb == u || non_empty_all_reach[u][rb]);
        }
        let mut has_exc_succ_to_ret = vec![false; n];
        for u in 0..n {
            has_exc_succ_to_ret[u] = exc_succs[u].iter().any(|&es| reaches_normal_ret[es]);
        }

        let mut in_loop = vec![false; n];
        let mut reaches_call_block = vec![false; n];
        let mut reached_from_call_block = vec![false; n];
        for u in 0..n {
            in_loop[u] = non_empty_all_reach[u][u];
            for v in 0..n {
                if non_empty_all_reach[u][v] && first_call_ord[v].is_some() {
                    reaches_call_block[u] = true;
                }
                if non_empty_all_reach[v][u] && first_call_ord[v].is_some() {
                    reached_from_call_block[u] = true;
                }
            }
        }

        Some(Self {
            block_idx,
            all_succs,
            reachable_rets,
            reaches_normal_ret,
            has_exc_succ_to_ret,
            postdom_entry,
            dom_from,
            non_empty_all_reach,
            in_loop,
            call_ords,
            first_call_ord,
            last_call_ord,
            reaches_call_block,
            reached_from_call_block,
            has_any_call,
        })
    }

    #[inline]
    pub(super) fn is_postdom_nonloop(&self, b: BlockId) -> bool {
        self.block_idx.get(&b).is_some_and(|&idx| {
            self.postdom_entry[idx] && !self.in_loop[idx] && !self.has_exc_succ_to_ret[idx]
        })
    }

    #[inline]
    pub(super) fn strictly_dominates_block(&self, a: BlockId, b: BlockId) -> bool {
        if a == b {
            return false;
        }
        let (Some(&ai), Some(&bi)) = (self.block_idx.get(&a), self.block_idx.get(&b)) else {
            return false;
        };
        !self.in_loop[ai] && self.dom_from[ai][bi]
    }

    #[inline]
    pub(super) fn strictly_dominates_inst(
        &self,
        a_bb: BlockId,
        a_ord: u32,
        b_bb: BlockId,
        b_ord: u32,
    ) -> bool {
        let Some(&ai) = self.block_idx.get(&a_bb) else {
            return false;
        };
        if self.in_loop[ai] {
            return false;
        }
        if a_bb == b_bb {
            b_ord > a_ord
        } else {
            self.block_idx
                .get(&b_bb)
                .is_some_and(|&bi| self.dom_from[ai][bi])
        }
    }

    /// Whether every normal-exit path starting at `(a_bb, a_ord)` must pass through
    /// `(b_bb, b_ord)` without cycles or caught exception bypasses.
    pub(super) fn must_reach_before_normal_exit(
        &self,
        a_bb: BlockId,
        a_ord: u32,
        b_bb: BlockId,
        b_ord: u32,
    ) -> bool {
        let (Some(&ai), Some(&bi)) = (self.block_idx.get(&a_bb), self.block_idx.get(&b_bb)) else {
            return false;
        };
        if self.in_loop[ai]
            || self.in_loop[bi]
            || !self.reaches_normal_ret[ai]
            || self.has_exc_succ_to_ret[bi]
        {
            return false;
        }
        if ai == bi {
            return b_ord > a_ord && !self.has_exc_succ_to_ret[ai];
        }
        if !self.non_empty_all_reach[ai][bi] || self.non_empty_all_reach[bi][ai] {
            return false;
        }
        let without_b = bfs_cfg_reach(self.all_succs.len(), &self.all_succs, ai, Some(bi));
        self.reachable_rets.iter().all(|&rb| !without_b[rb])
    }

    /// Whether zero non-pure `Op::Call`s can execute on any path from `(a_bb, a_ord)`
    /// before reaching `(b_bb, b_ord)`.
    pub(super) fn no_call_between(
        &self,
        a_bb: BlockId,
        a_ord: u32,
        b_bb: BlockId,
        b_ord: u32,
    ) -> bool {
        let (Some(&ai), Some(&bi)) = (self.block_idx.get(&a_bb), self.block_idx.get(&b_bb)) else {
            return false;
        };
        if self.in_loop[ai] || self.in_loop[bi] {
            return false;
        }
        if ai == bi {
            return a_ord < b_ord
                && !self.has_exc_succ_to_ret[ai]
                && self.call_ords[ai]
                    .iter()
                    .all(|&co| co <= a_ord || co >= b_ord);
        }
        if !self.must_reach_before_normal_exit(a_bb, a_ord, b_bb, b_ord) {
            return false;
        }
        if self.call_ords[ai].iter().any(|&co| co > a_ord)
            || self.call_ords[bi].iter().any(|&co| co < b_ord)
        {
            return false;
        }
        let vis = bfs_cfg_reach(self.all_succs.len(), &self.all_succs, ai, Some(bi));
        for (m, &reached) in vis.iter().enumerate() {
            if reached && m != ai && m != bi && !self.call_ords[m].is_empty() {
                return false;
            }
        }
        true
    }

    #[inline]
    pub(super) fn no_call_after(&self, b: BlockId, ord: u32) -> bool {
        let Some(&bi) = self.block_idx.get(&b) else {
            return false;
        };
        !self.in_loop[bi]
            && self.last_call_ord[bi].is_none_or(|lc| lc <= ord)
            && !self.reaches_call_block[bi]
    }

    #[inline]
    pub(super) fn no_call_before(&self, b: BlockId, ord: u32) -> bool {
        let Some(&bi) = self.block_idx.get(&b) else {
            return false;
        };
        !self.in_loop[bi]
            && self.first_call_ord[bi].is_none_or(|fc| fc >= ord)
            && !self.reached_from_call_block[bi]
    }
}

#[derive(Default)]
pub(super) struct ClosedIifeDiscovery {
    pub(super) calls_of: HashMap<FuncId, Vec<InstId>>,
    pub(super) fn_wrappers: HashMap<ValueId, FuncId>,
    pub(super) define_method_iife_carriers: HashSet<InstId>,
}

/// Discover closed synchronous internal functions (`DefineFunc` / `AllocClosure` /
/// `MethodRef` / unreferenced `DefineMethod` `#static_initializer`s) whose callable
/// values are exclusively invoked as `callee` of `CallKind::Direct | CallKind::Dynamic`
/// sites and never stored/returned/escaped (such as TypeScript `export enum` IIFEs
/// and `es2abc` class `#static_initializer`s).
pub(super) fn discover_closed_iifes(
    module: &Module,
    decorator_passthrough_calls: &HashSet<InstId>,
) -> ClosedIifeDiscovery {
    let mut disqualified: HashSet<FuncId> = HashSet::new();
    for (fi, fd) in module.functions.iter().enumerate() {
        let fid = FuncId::new(fi as u32);
        if fd.is_external
            || fd.blocks.is_empty()
            || !matches!(fd.kind, FunctionKind::Function | FunctionKind::Arrow)
            || crate::module_link::is_singleton_init_func(module, fd)
        {
            disqualified.insert(fid);
            continue;
        }
        let Some(slots) = frame_slots_of(module, fid) else {
            disqualified.insert(fid);
            continue;
        };
        if fd.params.len() < slots.implicit_count() {
            disqualified.insert(fid);
        }
    }

    for ci in 0..module.consts.len() {
        let cid = ConstId::new(ci as u32);
        match module.consts.get(cid) {
            Some(Const::ArrayLiteral(items)) => {
                for &ic in items {
                    if let Some(Const::MethodRef { func, .. }) = module.consts.get(ic) {
                        disqualified.insert(*func);
                    }
                }
            }
            Some(Const::ObjectLiteral { keys, values }) => {
                for &kc in keys.iter().chain(values.iter()) {
                    if let Some(Const::MethodRef { func, .. }) = module.consts.get(kc) {
                        disqualified.insert(*func);
                    }
                }
            }
            _ => {}
        }
    }

    // Pre-scan property reads and local carriers so `Op::DefineMethod` (such as
    // `es2abc`'s `#static_initializer` with `name = Sym("")`) is accepted iff
    // `name` is never loaded by name anywhere in `module` and the local carrier
    // is never dynamically/reflectively read.
    let mut loaded_prop_syms: HashSet<Sym> = HashSet::new();
    let mut has_any_load_prop_idx = false;
    let mut local_carrier_of: HashMap<ValueId, InstId> = HashMap::new();
    for fd in &module.functions {
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::AllocObject { .. } | Op::DefineClass(_) | Op::DefineSendableClass(_) => {
                        if let Some(r) = inst.result {
                            local_carrier_of.insert(r, iid);
                        }
                    }
                    Op::LoadProp { name, .. } => {
                        loaded_prop_syms.insert(*name);
                    }
                    Op::LoadPropDyn { key, .. } => {
                        if let Some(ksym) = const_string_sym(module, *key) {
                            loaded_prop_syms.insert(ksym);
                        }
                    }
                    Op::LoadSuper {
                        key: SuperKey::Name(name),
                        ..
                    } => {
                        loaded_prop_syms.insert(*name);
                    }
                    Op::LoadPropIdx { .. } => {
                        has_any_load_prop_idx = true;
                    }
                    _ => {}
                }
            }
        }
    }
    if !local_carrier_of.is_empty() {
        for _ in 0..4 {
            for fd in &module.functions {
                for &b in &fd.blocks {
                    let Some(bb) = module.block(b) else { continue };
                    for &iid in &bb.insts {
                        let Some(inst) = module.inst(iid) else {
                            continue;
                        };
                        let Some(r) = inst.result else { continue };
                        if let Op::Mov { src }
                        | Op::ThrowUndefinedIfHole { value: src, .. }
                        | Op::ThrowUndefinedIfHoleWithName { value: src, .. } = &inst.op
                            && let Some(&cs) = local_carrier_of.get(src)
                        {
                            local_carrier_of.insert(r, cs);
                        }
                    }
                }
            }
        }
    }
    let mut dyn_read_local_carriers: HashSet<InstId> = HashSet::new();
    if !local_carrier_of.is_empty() {
        for fd in &module.functions {
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::LoadPropDyn { object, key }
                            if const_string_sym(module, *key).is_none() =>
                        {
                            if let Some(&cs) = local_carrier_of
                                .get(object)
                                .or_else(|| local_carrier_of.get(&peel_movs(module, *object)))
                            {
                                dyn_read_local_carriers.insert(cs);
                            }
                        }
                        Op::LoadPropIdx { object, .. }
                        | Op::GetPropIterator { obj: object }
                        | Op::CopyDataProps { src: object, .. }
                        | Op::CreateObjectWithExcludedKeys { obj: object, .. } => {
                            if let Some(&cs) = local_carrier_of
                                .get(object)
                                .or_else(|| local_carrier_of.get(&peel_movs(module, *object)))
                            {
                                dyn_read_local_carriers.insert(cs);
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    let is_numeric_sym = |sym: Sym| -> bool {
        module
            .sym
            .resolve(sym)
            .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
    };

    let mut fn_wrappers: HashMap<ValueId, FuncId> = HashMap::new();
    for (vi, val) in module.values.iter().enumerate() {
        if let ValueDef::Const(cid) = val.def
            && let Some(Const::MethodRef { func, .. }) = module.consts.get(cid)
            && !disqualified.contains(func)
        {
            fn_wrappers.insert(ValueId::new(vi as u32), *func);
        }
    }

    for (fi, fd) in module.functions.iter().enumerate() {
        if fd.blocks.is_empty() {
            continue;
        }
        let enc_fid = FuncId::new(fi as u32);
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::DefineClass(cls) | Op::DefineSendableClass(cls) => {
                        disqualified.insert(cls.ctor);
                    }
                    Op::GetUnmappedArgs | Op::CopyRestArgs { .. } | Op::LoadFunction => {
                        disqualified.insert(enc_fid);
                    }
                    Op::DefineFunc { body, .. } => {
                        if !disqualified.contains(body)
                            && let Some(r) = inst.result
                        {
                            fn_wrappers.insert(r, *body);
                        }
                    }
                    Op::LoadConst(cid) => {
                        if let Some(Const::MethodRef { func, .. }) = module.consts.get(*cid)
                            && !disqualified.contains(func)
                            && let Some(r) = inst.result
                        {
                            fn_wrappers.insert(r, *func);
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    if fn_wrappers.is_empty() {
        return ClosedIifeDiscovery::default();
    }

    let valid_define_method_carrier =
        |object: ValueId, name: Sym, func: ValueId| -> Option<InstId> {
            if object == func
                || loaded_prop_syms.contains(&name)
                || matches!(module.sym.resolve(name), Some("__proto__" | "constructor"))
                || (has_any_load_prop_idx && is_numeric_sym(name))
            {
                return None;
            }
            let cs = local_carrier_of
                .get(&object)
                .or_else(|| local_carrier_of.get(&peel_movs(module, object)))
                .copied()?;
            (!dyn_read_local_carriers.contains(&cs)).then_some(cs)
        };

    let mut define_method_carriers_by_fn: HashMap<FuncId, Vec<InstId>> = HashMap::new();
    for _pass in 0..4 {
        for fd in &module.functions {
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    let Some(r) = inst.result else { continue };
                    let src_and_dm = match &inst.op {
                        Op::Mov { src } | Op::AllocClosure { func: src } => Some((*src, None)),
                        Op::DefineMethod {
                            object, name, func, ..
                        } => valid_define_method_carrier(*object, *name, *func)
                            .map(|cs| (*func, Some(cs))),
                        _ => None,
                    };
                    let Some((src, dm_cs)) = src_and_dm else {
                        continue;
                    };
                    if let Some(&fid) = fn_wrappers.get(&src) {
                        if let Some(cs) = dm_cs {
                            let list = define_method_carriers_by_fn.entry(fid).or_default();
                            if !list.contains(&cs) {
                                list.push(cs);
                            }
                        }
                        if let Some(&prev) = fn_wrappers.get(&r) {
                            if prev != fid {
                                disqualified.insert(prev);
                                disqualified.insert(fid);
                            }
                        } else {
                            fn_wrappers.insert(r, fid);
                        }
                    }
                }
            }
        }
    }

    let mut calls_of: HashMap<FuncId, Vec<InstId>> = HashMap::new();
    for fd in &module.functions {
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                inst.op.for_each_operand(|ov| {
                    let Some(&fid) = fn_wrappers.get(&ov) else {
                        return;
                    };
                    let ok = match &inst.op {
                        Op::Mov { src } => *src == ov,
                        Op::AllocClosure { func } => *func == ov,
                        Op::DefineMethod {
                            object, name, func, ..
                        } => {
                            *func == ov
                                && valid_define_method_carrier(*object, *name, *func).is_some()
                        }
                        Op::Call {
                            callee,
                            this,
                            args,
                            kind: CallKind::Direct | CallKind::Dynamic,
                        } if !decorator_passthrough_calls.contains(&iid) => {
                            *callee == ov && *this != Some(ov) && !args.contains(&ov)
                        }
                        _ => false,
                    };
                    if !ok {
                        disqualified.insert(fid);
                    }
                });
                if let Op::Call {
                    callee,
                    kind: CallKind::Direct | CallKind::Dynamic,
                    ..
                } = &inst.op
                    && !decorator_passthrough_calls.contains(&iid)
                    && let Some(&fid) = fn_wrappers.get(callee)
                {
                    let list = calls_of.entry(fid).or_default();
                    if !list.contains(&iid) {
                        list.push(iid);
                    }
                }
            }
        }
    }

    calls_of.retain(|fid, calls| !disqualified.contains(fid) && !calls.is_empty());
    fn_wrappers.retain(|_, fid| calls_of.contains_key(fid));
    let mut define_method_iife_carriers: HashSet<InstId> = HashSet::new();
    for &fid in calls_of.keys() {
        if let Some(cs_list) = define_method_carriers_by_fn.get(&fid) {
            define_method_iife_carriers.extend(cs_list.iter().copied());
        }
    }
    ClosedIifeDiscovery {
        calls_of,
        fn_wrappers,
        define_method_iife_carriers,
    }
}

pub(super) fn compute_non_cyclic_esm_classes(
    module: &Module,
    links: &ModuleLinkTable,
) -> HashSet<ClassId> {
    let n_classes = module.classes.len();
    let mut out = HashSet::new();
    if n_classes == 0 {
        return out;
    }
    let mut adj: Vec<Vec<ClassId>> = vec![Vec::new(); n_classes];
    let push_dep = |adj: &mut [Vec<ClassId>], from: ClassId, to: ClassId| {
        if let Some(list) = adj.get_mut(from.index())
            && !list.contains(&to)
        {
            list.push(to);
        }
    };
    for ci in 0..module.classes.len() {
        let cid = ClassId::new(ci as u32);
        let Some(esm) = module.class_es_module(cid) else {
            continue;
        };
        let mut ext_idx = 0u32;
        for imp in &esm.imports {
            if matches!(imp, ImportDecl::Regular { .. }) {
                if let Some(t) = links.external_load(cid, ext_idx) {
                    for sr in &t.slots {
                        push_dep(&mut adj, cid, sr.class_id);
                    }
                    for &nc in &t.namespace_classes {
                        push_dep(&mut adj, cid, nc);
                    }
                }
                ext_idx += 1;
            }
        }
        for req_idx in 0..esm.module_requests.len() {
            if let Some(tcid) = links.namespace_target(cid, req_idx as u32) {
                push_dep(&mut adj, cid, tcid);
            }
        }
    }
    for (ci, start_neighbors) in adj.iter().enumerate() {
        let start = ClassId::new(ci as u32);
        let mut vis = vec![false; n_classes];
        let mut q = VecDeque::new();
        for &nxt in start_neighbors {
            if let Some(slot) = vis.get_mut(nxt.index())
                && !*slot
            {
                *slot = true;
                q.push_back(nxt);
            }
        }
        while let Some(cur) = q.pop_front() {
            if cur == start {
                break;
            }
            if let Some(neighbors) = adj.get(cur.index()) {
                for &nxt in neighbors {
                    if let Some(slot) = vis.get_mut(nxt.index())
                        && !*slot
                    {
                        *slot = true;
                        q.push_back(nxt);
                    }
                }
            }
        }
        if !vis[ci] {
            out.insert(start);
        }
    }
    out
}
