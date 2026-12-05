//! Dominators and post-dominators delegated to [`crate::cfg::DomTree`] and
//! [`crate::cfg::IndexedDom`] (`D1`, `#94`).
//!
//! In [`Dominators`], blocks unreachable from the entry are absent from the
//! RPO slice and satisfy `dominates(dead, dead) == false`, agreeing
//! workspace-wide with [`DomTree::dominates`]. In [`PostDominators`], blocks
//! that cannot reach any exit (e.g. infinite loops) remain reflexively
//! self-post-dominating (`post_dominates(b, b) == true`) for region-structuring
//! termination.

use std::collections::VecDeque;

use crate::cfg::{
    DomTree, ExceptionHandlerMap, IndexedDom, augmented_succs, augmented_succs_with_map,
    block_succs,
};
use crate::collections::{
    DetHashMap, DetHashSet, det_hash_map_with_capacity, det_hash_set_with_capacity,
};
use crate::id::{BlockId, FuncId};
use crate::module::Module;
use crate::op::Op;

/// Dense wrapper over [`IndexedDom`] supporting single-entry forward graphs
/// and virtual-super-root multi-exit reversed graphs.
#[derive(Clone, Debug)]
struct IndexedBlockTree {
    /// Dense node index (`0..nodes.len()`) → `BlockId` (`nodes[0]` is a dummy
    /// placeholder when `virtual_root` is `true`).
    nodes: Vec<BlockId>,
    node_idx: DetHashMap<BlockId, usize>,
    rpo: Vec<BlockId>,
    child_offsets: Vec<u32>,
    child_targets: Vec<BlockId>,
    dom: IndexedDom,
    virtual_root: bool,
}

impl IndexedBlockTree {
    fn empty() -> Self {
        Self {
            nodes: Vec::new(),
            node_idx: DetHashMap::default(),
            rpo: Vec::new(),
            child_offsets: Vec::new(),
            child_targets: Vec::new(),
            dom: IndexedDom::compute(0, &[]),
            virtual_root: false,
        }
    }

    fn build_single(entry: Option<BlockId>, succ: &dyn Fn(BlockId) -> Vec<BlockId>) -> Self {
        let Some(root) = entry else {
            return Self::empty();
        };
        let mut nodes = vec![root];
        let mut node_idx = det_hash_map_with_capacity(8);
        node_idx.insert(root, 0usize);
        let mut raw_succs: Vec<Vec<BlockId>> = Vec::new();
        let mut queue = VecDeque::from([0usize]);
        while let Some(ui) = queue.pop_front() {
            let u = nodes[ui];
            let s_list = succ(u);
            for &s in &s_list {
                if let hashbrown::hash_map::Entry::Vacant(e) = node_idx.entry(s) {
                    let next_idx = nodes.len();
                    e.insert(next_idx);
                    nodes.push(s);
                    queue.push_back(next_idx);
                }
            }
            if ui >= raw_succs.len() {
                raw_succs.resize_with(ui + 1, Vec::new);
            }
            raw_succs[ui] = s_list;
        }
        let n = nodes.len();
        let mut succs: Vec<Vec<u32>> = vec![Vec::new(); n];
        for (ui, list) in raw_succs.into_iter().enumerate() {
            for s in list {
                if let Some(&si) = node_idx.get(&s) {
                    succs[ui].push(si as u32);
                }
            }
        }
        let dom = IndexedDom::compute(n, &succs);
        let rpo: Vec<BlockId> = dom.rpo().iter().map(|&idx| nodes[idx as usize]).collect();
        let mut child_offsets = Vec::with_capacity(n + 1);
        let mut child_targets = Vec::with_capacity(rpo.len().saturating_sub(1));
        child_offsets.push(0);
        for i in 0..n {
            for &c in dom.children(i) {
                child_targets.push(nodes[c as usize]);
            }
            child_offsets.push(child_targets.len() as u32);
        }
        Self {
            nodes,
            node_idx,
            rpo,
            child_offsets,
            child_targets,
            dom,
            virtual_root: false,
        }
    }

    fn build_postdom(
        blocks: &[BlockId],
        succ: &dyn Fn(BlockId) -> Vec<BlockId>,
        extra_exit: &dyn Fn(BlockId) -> bool,
    ) -> Self {
        if blocks.is_empty() {
            return Self::empty();
        }
        let mut nodes = Vec::with_capacity(blocks.len() + 1);
        nodes.push(BlockId::new(0)); // virtual exit super-root at index 0
        let mut node_idx = det_hash_map_with_capacity(blocks.len());
        for &b in blocks {
            if let hashbrown::hash_map::Entry::Vacant(e) = node_idx.entry(b) {
                let idx = nodes.len();
                e.insert(idx);
                nodes.push(b);
            }
        }
        let total = nodes.len();
        let mut rev_succs: Vec<Vec<u32>> = vec![Vec::new(); total];
        for &b in blocks {
            let Some(&bi) = node_idx.get(&b) else {
                continue;
            };
            let s_list = succ(b);
            if (s_list.is_empty() || extra_exit(b)) && !rev_succs[0].contains(&(bi as u32)) {
                rev_succs[0].push(bi as u32);
            }
            for s in s_list {
                if let Some(&si) = node_idx.get(&s) {
                    rev_succs[si].push(bi as u32);
                }
            }
        }
        if rev_succs[0].is_empty() {
            return Self::empty();
        }
        let dom = IndexedDom::compute(total, &rev_succs);
        let rpo = dom
            .rpo()
            .iter()
            .skip(1)
            .map(|&idx| nodes[idx as usize])
            .collect();
        let mut child_offsets = Vec::with_capacity(total + 1);
        let mut child_targets = Vec::new();
        child_offsets.push(0);
        for i in 0..total {
            for &c in dom.children(i) {
                child_targets.push(nodes[c as usize]);
            }
            child_offsets.push(child_targets.len() as u32);
        }
        Self {
            nodes,
            node_idx,
            rpo,
            child_offsets,
            child_targets,
            dom,
            virtual_root: true,
        }
    }

    fn tree_is_reachable(&self, b: BlockId) -> bool {
        self.node_idx
            .get(&b)
            .is_some_and(|&i| self.dom.is_reachable(i))
    }

    fn tree_idom(&self, b: BlockId) -> Option<BlockId> {
        let i = *self.node_idx.get(&b)?;
        let parent = self.dom.idom(i)?;
        if self.virtual_root && parent == 0 {
            None
        } else {
            Some(self.nodes[parent as usize])
        }
    }

    fn tree_depth(&self, b: BlockId) -> Option<u32> {
        let i = *self.node_idx.get(&b)?;
        let d = self.dom.depth(i)?;
        if self.virtual_root {
            d.checked_sub(1)
        } else {
            Some(d)
        }
    }

    fn tree_children(&self, b: BlockId) -> &[BlockId] {
        let Some(&i) = self.node_idx.get(&b) else {
            return &[];
        };
        let Some(&start) = self.child_offsets.get(i) else {
            return &[];
        };
        let Some(&end) = self.child_offsets.get(i + 1) else {
            return &[];
        };
        self.child_targets
            .get(start as usize..end as usize)
            .unwrap_or(&[])
    }

    fn tree_dominates_forward(&self, a: BlockId, b: BlockId) -> bool {
        let (Some(&ai), Some(&bi)) = (self.node_idx.get(&a), self.node_idx.get(&b)) else {
            return false;
        };
        self.dom.dominates(ai, bi)
    }

    fn tree_post_dominates(&self, a: BlockId, b: BlockId) -> bool {
        if a == b {
            return true;
        }
        let (Some(&ai), Some(&bi)) = (self.node_idx.get(&a), self.node_idx.get(&b)) else {
            return false;
        };
        self.dom.dominates(ai, bi)
    }

    fn tree_chain(&self, b: BlockId, require_reachable: bool) -> Vec<BlockId> {
        if require_reachable && !self.tree_is_reachable(b) {
            return Vec::new();
        }
        let mut out = vec![b];
        let mut cur = b;
        while let Some(next) = self.tree_idom(cur) {
            out.push(next);
            cur = next;
        }
        out
    }
}

#[derive(Clone, Debug)]
enum DomBacking {
    Ir(Option<DomTree>),
    Custom(IndexedBlockTree),
}

/// Immediate-dominator tree of one function, backed directly by
/// [`crate::cfg::DomTree`] on [`Dominators::normal`] and
/// [`Dominators::augmented`] (`D1`, `#94`).
#[derive(Clone, Debug)]
pub struct Dominators {
    /// The analyzed function.
    pub func: FuncId,
    backing: DomBacking,
}

impl Dominators {
    /// Dominators over an explicit entry block and successor relation
    /// (suitable for subgraph projections without cloning or mutating `Module`).
    #[must_use]
    pub fn from_entry(
        func: FuncId,
        entry: Option<BlockId>,
        succ: &dyn Fn(BlockId) -> Vec<BlockId>,
    ) -> Self {
        Self {
            func,
            backing: DomBacking::Custom(IndexedBlockTree::build_single(entry, succ)),
        }
    }

    /// Dominators over an arbitrary successor relation.
    #[must_use]
    pub fn over(module: &Module, func: FuncId, succ: &dyn Fn(BlockId) -> Vec<BlockId>) -> Self {
        let entry = module.func(func).and_then(|f| f.entry());
        Self::from_entry(func, entry, succ)
    }

    /// Dominators over terminator (Normal-edge) successors.
    #[must_use]
    pub fn normal(module: &Module, func: FuncId) -> Self {
        Self {
            func,
            backing: DomBacking::Ir(DomTree::compute_normal(module, func)),
        }
    }

    /// Dominators over exception-augmented successors.
    #[must_use]
    pub fn augmented(module: &Module, func: FuncId) -> Self {
        Self {
            func,
            backing: DomBacking::Ir(DomTree::compute_augmented(module, func)),
        }
    }

    /// Alias for [`Self::augmented`]: compute exception-augmented dominators.
    #[must_use]
    #[inline]
    pub fn compute(module: &Module, func: FuncId) -> Self {
        Self::augmented(module, func)
    }

    /// Alias for [`Self::normal`]: compute Normal-edge-only dominators.
    #[must_use]
    #[inline]
    pub fn compute_normal_only(module: &Module, func: FuncId) -> Self {
        Self::normal(module, func)
    }

    /// Compute exception-augmented dominators reusing a prebuilt
    /// [`ExceptionHandlerMap`].
    #[must_use]
    pub fn compute_with_map(module: &Module, func: FuncId, exc_map: &ExceptionHandlerMap) -> Self {
        Self {
            func,
            backing: DomBacking::Ir(DomTree::compute_augmented_with_map(module, func, exc_map)),
        }
    }

    /// Underlying [`DomTree`] when built via [`Dominators::normal`],
    /// [`Dominators::augmented`], or [`Dominators::compute_with_map`].
    #[must_use]
    pub fn as_dom_tree(&self) -> Option<&DomTree> {
        match &self.backing {
            DomBacking::Ir(dt) => dt.as_ref(),
            DomBacking::Custom(_) => None,
        }
    }

    /// Reachable blocks in reverse post-order (the entry first).
    #[must_use]
    pub fn rpo(&self) -> &[BlockId] {
        match &self.backing {
            DomBacking::Ir(Some(dt)) => dt.rpo(),
            DomBacking::Ir(None) => &[],
            DomBacking::Custom(tree) => &tree.rpo,
        }
    }

    /// All blocks owned by the tree (`func.blocks` order for [`DomTree`]-backed
    /// instances; reachable BFS order for [`Dominators::over`]).
    #[must_use]
    pub fn blocks(&self) -> &[BlockId] {
        match &self.backing {
            DomBacking::Ir(Some(dt)) => dt.blocks(),
            DomBacking::Ir(None) => &[],
            DomBacking::Custom(tree) => &tree.nodes,
        }
    }

    /// Whether `b` is reachable from the entry in the tree's relation.
    #[must_use]
    pub fn is_reachable(&self, b: BlockId) -> bool {
        match &self.backing {
            DomBacking::Ir(Some(dt)) => dt.is_reachable(b),
            DomBacking::Ir(None) => false,
            DomBacking::Custom(tree) => tree.tree_is_reachable(b),
        }
    }

    /// The immediate dominator of `b`; `None` for the entry and for
    /// unreachable or foreign blocks.
    #[must_use]
    pub fn idom(&self, b: BlockId) -> Option<BlockId> {
        match &self.backing {
            DomBacking::Ir(Some(dt)) => dt.idom(b),
            DomBacking::Ir(None) => None,
            DomBacking::Custom(tree) => tree.tree_idom(b),
        }
    }

    /// Dominator-tree depth of `b` (`Some(0)` at entry, `None` for unreachable
    /// or foreign blocks).
    #[must_use]
    pub fn depth(&self, b: BlockId) -> Option<u32> {
        match &self.backing {
            DomBacking::Ir(Some(dt)) => dt.depth(b),
            DomBacking::Ir(None) => None,
            DomBacking::Custom(tree) => tree.tree_depth(b),
        }
    }

    /// Immediate dominator-tree children of `b` (`&[]` if leaf, unreachable,
    /// or foreign).
    #[must_use]
    pub fn dom_children(&self, b: BlockId) -> &[BlockId] {
        match &self.backing {
            DomBacking::Ir(Some(dt)) => dt.dom_children(b),
            DomBacking::Ir(None) => &[],
            DomBacking::Custom(tree) => tree.tree_children(b),
        }
    }

    /// Alias for [`Self::dom_children`].
    #[must_use]
    #[inline]
    pub fn children(&self, b: BlockId) -> &[BlockId] {
        self.dom_children(b)
    }

    /// Whether `a` dominates `b` (`true` when `a == b` and `a` is reachable;
    /// `false` whenever either `a` or `b` is unreachable, matching
    /// [`DomTree::dominates`]).
    #[must_use]
    pub fn dominates(&self, a: BlockId, b: BlockId) -> bool {
        match &self.backing {
            DomBacking::Ir(Some(dt)) => dt.dominates(a, b),
            DomBacking::Ir(None) => false,
            DomBacking::Custom(tree) => tree.tree_dominates_forward(a, b),
        }
    }

    /// Whether `a` strictly dominates `b` (`a != b && self.dominates(a, b)`).
    #[must_use]
    pub fn strictly_dominates(&self, a: BlockId, b: BlockId) -> bool {
        a != b && self.dominates(a, b)
    }

    /// The full dominator chain of `b`, from `b` up to the entry
    /// (unreachable blocks yield an empty vector, matching `dominates(dead, dead) == false`).
    #[must_use]
    pub fn dominator_chain(&self, b: BlockId) -> Vec<BlockId> {
        match &self.backing {
            DomBacking::Ir(_) => {
                if !self.is_reachable(b) {
                    return Vec::new();
                }
                let mut out = vec![b];
                let mut cur = b;
                while let Some(next) = self.idom(cur) {
                    out.push(next);
                    cur = next;
                }
                out
            }
            DomBacking::Custom(tree) => tree.tree_chain(b, true),
        }
    }
}

/// Immediate-POST-dominator tree of one function: `a` post-dominates `b`
/// when every path from `b` to a function exit passes through `a`.
///
/// Computed via [`IndexedDom`] over the reversed graph with a virtual
/// super-root over all exit blocks. Blocks that cannot reach any exit
/// (infinite loops, dead code) are post-dominated only by themselves.
#[derive(Clone, Debug)]
pub struct PostDominators {
    /// The analyzed function.
    pub func: FuncId,
    tree: IndexedBlockTree,
}

impl PostDominators {
    /// Post-dominators over an explicit block slice and successor relation
    /// (suitable for subgraph projections without cloning or mutating `Module`).
    #[must_use]
    pub fn over_blocks(
        func: FuncId,
        blocks: &[BlockId],
        succ: &dyn Fn(BlockId) -> Vec<BlockId>,
    ) -> Self {
        Self {
            func,
            tree: IndexedBlockTree::build_postdom(blocks, succ, &|_| false),
        }
    }

    /// Post-dominators over an arbitrary successor relation.
    #[must_use]
    pub fn over(module: &Module, func: FuncId, succ: &dyn Fn(BlockId) -> Vec<BlockId>) -> Self {
        let blocks = module.func(func).map_or(&[][..], |f| f.blocks.as_slice());
        Self::over_blocks(func, blocks, succ)
    }

    /// Post-dominators over exception-augmented successors.
    ///
    /// Any block owned by `func` whose terminator is [`Op::Return`] — or
    /// [`Op::Throw`] not covered by a catch-all (`catch.type_class.is_none()`)
    /// handler in `func` — is also connected to the virtual exit super-root
    /// even when protected by a [`crate::TryRegion`].
    #[must_use]
    pub fn augmented(module: &Module, func: FuncId) -> Self {
        let Some(exc_map) = ExceptionHandlerMap::build(module, func) else {
            return Self::over(module, func, &|b| augmented_succs(module, func, b));
        };
        Self::compute_with_map(module, func, &exc_map)
    }

    /// Compute exception-augmented post-dominators reusing a prebuilt
    /// [`ExceptionHandlerMap`].
    #[must_use]
    pub fn compute_with_map(module: &Module, func: FuncId, exc_map: &ExceptionHandlerMap) -> Self {
        let Some(f) = module.func(func) else {
            return Self {
                func,
                tree: IndexedBlockTree::empty(),
            };
        };
        let mut catch_all_blocks: DetHashSet<BlockId> = det_hash_set_with_capacity(f.blocks.len());
        for region in &f.try_regions {
            let has_catch_all = region
                .catches
                .iter()
                .any(|c| c.type_class.is_none() && exc_map.block_index(c.handler).is_some());
            if has_catch_all {
                for &p in &region.protected {
                    if exc_map.block_index(p).is_some() {
                        catch_all_blocks.insert(p);
                    }
                }
            }
        }
        let is_direct_exit = |b: BlockId| -> bool {
            let Some(last_iid) = module.block(b).and_then(|bb| bb.insts.last().copied()) else {
                return false;
            };
            match module.inst(last_iid).map(|i| &i.op) {
                Some(Op::Return { .. }) => true,
                Some(Op::Throw { .. }) => !catch_all_blocks.contains(&b),
                _ => false,
            }
        };
        Self {
            func,
            tree: IndexedBlockTree::build_postdom(
                &f.blocks,
                &|b| augmented_succs_with_map(module, exc_map, b),
                &is_direct_exit,
            ),
        }
    }

    /// Post-dominators over terminator (Normal-edge) successors.
    #[must_use]
    pub fn normal(module: &Module, func: FuncId) -> Self {
        Self::over(module, func, &|b| block_succs(module, b))
    }

    /// Alias for [`Self::augmented`]: compute exception-augmented post-dominators.
    #[must_use]
    #[inline]
    pub fn compute(module: &Module, func: FuncId) -> Self {
        Self::augmented(module, func)
    }

    /// Alias for [`Self::normal`]: compute Normal-edge-only post-dominators.
    #[must_use]
    #[inline]
    pub fn compute_normal_only(module: &Module, func: FuncId) -> Self {
        Self::normal(module, func)
    }

    /// Blocks the tree covers, in (reversed-graph) RPO.
    #[must_use]
    pub fn rpo(&self) -> &[BlockId] {
        &self.tree.rpo
    }

    /// Whether `b` can reach an exit in the tree's relation.
    #[must_use]
    pub fn reaches_exit(&self, b: BlockId) -> bool {
        self.tree.tree_is_reachable(b)
    }

    /// The immediate post-dominator of `b`; `None` for exits and for
    /// blocks that reach no exit.
    #[must_use]
    pub fn ipostdom(&self, b: BlockId) -> Option<BlockId> {
        self.tree.tree_idom(b)
    }

    /// Alias for [`Self::ipostdom`].
    #[must_use]
    #[inline]
    pub fn ipdom(&self, b: BlockId) -> Option<BlockId> {
        self.ipostdom(b)
    }

    /// Whether `a` post-dominates `b`.
    #[must_use]
    pub fn post_dominates(&self, a: BlockId, b: BlockId) -> bool {
        self.tree.tree_post_dominates(a, b)
    }

    /// Whether `a` strictly post-dominates `b` (`a != b && self.post_dominates(a, b)`).
    #[must_use]
    #[inline]
    pub fn strictly_post_dominates(&self, a: BlockId, b: BlockId) -> bool {
        a != b && self.post_dominates(a, b)
    }

    /// Immediate post-dominator-tree children of `b`.
    #[must_use]
    #[inline]
    pub fn children(&self, b: BlockId) -> &[BlockId] {
        self.tree.tree_children(b)
    }

    /// Post-dominator-tree depth of `b` (`Some(0)` at direct exits, `None` if `b` reaches no exit).
    #[must_use]
    #[inline]
    pub fn depth(&self, b: BlockId) -> Option<u32> {
        self.tree.tree_depth(b)
    }

    /// The full post-dominator chain of `b`, from `b` down to the exits.
    #[must_use]
    pub fn post_dominator_chain(&self, b: BlockId) -> Vec<BlockId> {
        self.tree.tree_chain(b, false)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::consts::Const;
    use crate::function::{
        Block, Catch, Edge, EdgeKind, FunctionData, Inst, TryRegion, Value, ValueDef,
    };
    use crate::id::{ClassId, InstId, ValueId};
    use crate::module::{ClassData, FunctionKind};
    use crate::op::SwitchData;
    use crate::ty::Ty;

    fn mk_module() -> Module {
        let mut m = Module::new();
        let desc = m.sym.intern("LMain;");
        m.classes.push(ClassData::new(desc, desc));
        m
    }

    fn add_func(m: &mut Module) -> FuncId {
        let name = m.sym.intern("f");
        let id = FuncId::new(m.functions.len() as u32);
        m.functions.push(FunctionData::new(
            ClassId::new(0),
            name,
            FunctionKind::Function,
        ));
        m.classes[0].methods.push(id);
        add_block(m, id);
        id
    }

    fn entry_of(m: &Module, f: FuncId) -> BlockId {
        m.func(f).unwrap().entry().unwrap()
    }

    fn add_block(m: &mut Module, f: FuncId) -> BlockId {
        let id = BlockId::new(m.blocks.len() as u32);
        m.blocks.push(Block::default());
        m.func_mut(f).unwrap().blocks.push(id);
        id
    }

    fn load_number(m: &mut Module, b: BlockId, n: f64) -> ValueId {
        let cid = m.consts.intern(Const::number(n));
        let inst = InstId::new(m.insts.len() as u32);
        let val = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::Inst(inst),
            ty: Ty::Any,
        });
        m.insts.push(Inst {
            op: Op::LoadConst(cid),
            result: Some(val),
            block: b,
            loc: None,
        });
        m.block_mut(b).unwrap().insts.push(inst);
        val
    }

    fn emit_void(m: &mut Module, b: BlockId, op: Op) {
        let inst = InstId::new(m.insts.len() as u32);
        m.insts.push(Inst {
            op,
            result: None,
            block: b,
            loc: None,
        });
        m.block_mut(b).unwrap().insts.push(inst);
    }

    fn link(m: &mut Module, from: BlockId, to: BlockId) {
        m.block_mut(to).unwrap().preds.push(Edge {
            from,
            kind: EdgeKind::Normal,
        });
    }

    fn add_exception_param(m: &mut Module, handler: BlockId) -> ValueId {
        let val = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::ExceptionParam(handler),
            ty: Ty::Any,
        });
        val
    }

    fn add_try(m: &mut Module, f: FuncId, protected: Vec<BlockId>, handler: BlockId, exc: ValueId) {
        for &p in &protected {
            m.block_mut(handler).unwrap().preds.push(Edge {
                from: p,
                kind: EdgeKind::Exceptional,
            });
        }
        m.func_mut(f).unwrap().try_regions.push(TryRegion {
            protected,
            catches: vec![Catch {
                handler,
                exception: exc,
                type_class: None,
            }],
        });
    }

    #[test]
    fn diamond_idoms_and_aliases() {
        let mut m = mk_module();
        let f = add_func(&mut m);
        let entry = entry_of(&m, f);
        let a = add_block(&mut m, f);
        let b = add_block(&mut m, f);
        let join = add_block(&mut m, f);
        let exit = add_block(&mut m, f);

        let cond = load_number(&mut m, entry, 1.0);
        emit_void(
            &mut m,
            entry,
            Op::CondBranch {
                cond,
                true_dest: a,
                false_dest: b,
            },
        );
        emit_void(&mut m, a, Op::Branch { dest: join });
        emit_void(&mut m, b, Op::Branch { dest: join });
        emit_void(&mut m, join, Op::Branch { dest: exit });
        emit_void(&mut m, exit, Op::Return { value: None });
        link(&mut m, entry, a);
        link(&mut m, entry, b);
        link(&mut m, a, join);
        link(&mut m, b, join);
        link(&mut m, join, exit);

        let dom = Dominators::compute_normal_only(&m, f);
        assert_eq!(dom.idom(entry), None);
        assert_eq!(dom.idom(a), Some(entry));
        assert_eq!(dom.idom(b), Some(entry));
        assert_eq!(dom.idom(join), Some(entry));
        assert_eq!(dom.idom(exit), Some(join));
        assert_eq!(dom.depth(entry), Some(0));
        assert_eq!(dom.depth(join), Some(1));
        assert_eq!(dom.depth(exit), Some(2));
        assert_eq!(dom.dom_children(entry), &[a, b, join]);
        assert_eq!(dom.children(join), &[exit]);
        assert!(dom.dominates(entry, join));
        assert!(dom.strictly_dominates(entry, join));
        assert!(!dom.strictly_dominates(entry, entry));
        assert!(!dom.dominates(a, join));
        assert!(dom.dominates(entry, entry));
        assert_eq!(dom.dominator_chain(exit), vec![exit, join, entry]);
    }

    #[test]
    fn handler_normal_vs_augmented_and_protected_exits() {
        let mut m = mk_module();
        let f = add_func(&mut m);
        let entry = entry_of(&m, f);
        let ret_in_try = add_block(&mut m, f);
        let throw_in_catchall = add_block(&mut m, f);
        let throw_in_typed = add_block(&mut m, f);
        let catchall_handler = add_block(&mut m, f);
        let typed_handler = add_block(&mut m, f);

        let cond = load_number(&mut m, entry, 1.0);
        emit_void(
            &mut m,
            entry,
            Op::CondBranch {
                cond,
                true_dest: ret_in_try,
                false_dest: throw_in_catchall,
            },
        );
        emit_void(&mut m, ret_in_try, Op::Return { value: Some(cond) });
        emit_void(&mut m, throw_in_catchall, Op::Throw { value: cond });
        emit_void(&mut m, throw_in_typed, Op::Throw { value: cond });

        let exc_all = add_exception_param(&mut m, catchall_handler);
        emit_void(
            &mut m,
            catchall_handler,
            Op::CondBranch {
                cond,
                true_dest: catchall_handler,
                false_dest: throw_in_typed,
            },
        );
        let exc_typed = add_exception_param(&mut m, typed_handler);
        emit_void(
            &mut m,
            typed_handler,
            Op::Return {
                value: Some(exc_typed),
            },
        );

        link(&mut m, entry, ret_in_try);
        link(&mut m, entry, throw_in_catchall);
        link(&mut m, catchall_handler, catchall_handler);
        link(&mut m, catchall_handler, throw_in_typed);
        add_try(
            &mut m,
            f,
            vec![ret_in_try, throw_in_catchall],
            catchall_handler,
            exc_all,
        );
        m.block_mut(typed_handler).unwrap().preds.push(Edge {
            from: throw_in_typed,
            kind: EdgeKind::Exceptional,
        });
        m.func_mut(f).unwrap().try_regions.push(TryRegion {
            protected: vec![throw_in_typed],
            catches: vec![Catch {
                handler: typed_handler,
                exception: exc_typed,
                type_class: Some(ClassId::new(0)),
            }],
        });

        let normal = Dominators::normal(&m, f);
        assert!(!normal.is_reachable(catchall_handler));
        assert!(!normal.dominates(catchall_handler, catchall_handler));

        let exc_map = ExceptionHandlerMap::build(&m, f).unwrap();
        let aug = Dominators::compute_with_map(&m, f, &exc_map);
        assert!(aug.is_reachable(catchall_handler));
        assert_eq!(aug.idom(catchall_handler), Some(entry));

        let post = PostDominators::compute(&m, f);
        assert!(post.reaches_exit(ret_in_try));
        assert!(!post.post_dominates(catchall_handler, ret_in_try));
        assert_eq!(post.ipdom(ret_in_try), None);
        assert!(post.strictly_post_dominates(catchall_handler, throw_in_catchall));
        assert_eq!(post.ipostdom(throw_in_catchall), Some(catchall_handler));
        assert!(!post.post_dominates(typed_handler, throw_in_typed));
        assert_eq!(post.ipostdom(throw_in_typed), None);
    }

    #[test]
    fn dead_blocks_infinite_loop_and_switch_postdom() {
        let mut m = mk_module();
        let f = add_func(&mut m);
        let entry = entry_of(&m, f);
        let c0 = add_block(&mut m, f);
        let c1 = add_block(&mut m, f);
        let def = add_block(&mut m, f);
        let join = add_block(&mut m, f);
        let dead = add_block(&mut m, f);

        let disc = load_number(&mut m, entry, 1.0);
        let k0 = m.consts.push(Const::Int32(0));
        let k1 = m.consts.push(Const::Int32(1));
        emit_void(
            &mut m,
            entry,
            Op::Switch(Box::new(SwitchData {
                discriminant: disc,
                cases: vec![(k0, c0), (k1, c1)],
                default_dest: def,
            })),
        );
        for arm in [c0, c1, def] {
            link(&mut m, entry, arm);
            emit_void(&mut m, arm, Op::Branch { dest: join });
            link(&mut m, arm, join);
        }
        emit_void(&mut m, join, Op::Return { value: None });
        emit_void(&mut m, dead, Op::Return { value: None });

        let dom = Dominators::normal(&m, f);
        let custom = Dominators::over(&m, f, &|b| block_succs(&m, b));
        for d in [&dom, &custom] {
            assert!(!d.is_reachable(dead));
            assert!(!d.dominates(dead, dead));
            assert!(d.dominator_chain(dead).is_empty());
        }

        let post = PostDominators::normal(&m, f);
        for arm in [c0, c1, def] {
            assert_eq!(dom.idom(arm), Some(entry));
            assert_eq!(post.ipostdom(arm), Some(join));
        }
        assert_eq!(post.ipostdom(entry), Some(join));

        // Self-loop with no exit:
        let f_inf = add_func(&mut m);
        let e_inf = entry_of(&m, f_inf);
        emit_void(&mut m, e_inf, Op::Branch { dest: e_inf });
        link(&mut m, e_inf, e_inf);
        let post_inf = PostDominators::normal(&m, f_inf);
        assert!(!post_inf.reaches_exit(e_inf));
        assert_eq!(post_inf.ipostdom(e_inf), None);
        assert!(post_inf.post_dominates(e_inf, e_inf));
    }
}
