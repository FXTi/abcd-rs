//! Braun SSA construction: register/accumulator → SSA values (ported
//! from v0.1 `abcd-ir/src/lift/ssa.rs` — "Simple and Efficient
//! Construction of SSA Form", Braun et al. 2013).
//!
//! The v0.2 adaptations:
//!
//! - phi entries key on [`Edge`] (kind-qualified), not bare blocks —
//!   exception edges are first-class (T5);
//! - frame-initial values are CONSTANTS
//!   ([`ValueDef::Const`](abcd_ir::ValueDef)) — no seeding
//!   instructions (`design/ir.md` §1–§3, `design/decisions.md` ADR-04). One
//!   shared `Const::Undefined` for vregs, one shared `Const::Hole` for
//!   the accumulator (vendor: `CALL_PUSH_UNDEFINED(numVregs)` +
//!   `state->acc = JSTaggedValue::Hole()` at frame creation —
//!   interpreter-inl.cpp:285-291/:731-732/:1471-1472, :739/:1482;
//!   interpreter_assembly.cpp:3653-3657, :3695).

use std::collections::{HashMap, HashSet};

use abcd_ir::{
    BlockId, ConstId, Edge, EdgeKind, FunctionData, InstId, LocalScope, Op, Ty, Value, ValueDef,
    ValueId,
};

use crate::{IrArenas, emit_inst};

/// Identifies a virtual location: either the accumulator or a register.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RegOrAcc {
    /// The accumulator.
    Acc,
    /// A virtual register.
    Reg(u16),
}

/// Per-block SSA state: maps each virtual location to its current SSA
/// value.
type BlockDefs = HashMap<RegOrAcc, ValueId>;

/// Explicit stack frame for iterative Braun SSA resolution.
enum SsaFrame {
    /// Begin reading `loc` in `block` (walks sealed single-predecessor
    /// chains iteratively in O(1) stack space).
    EnterRead { loc: RegOrAcc, block: BlockId },
    /// After resolving the value at the head of a single-predecessor chain
    /// `[b_0, b_1, ..., b_k]`, record `write_variable(loc, b_i, val)` in
    /// reverse order (`b_k` down to `b_0`) to match recursive unwinding.
    FinishChain { loc: RegOrAcc, chain: Vec<BlockId> },
    /// Iteratively populate `Op::Phi` operands across `preds` for `phi_val`.
    FillPhi {
        loc: RegOrAcc,
        block: BlockId,
        phi_val: ValueId,
        preds: Vec<Edge>,
        next_idx: usize,
        entries: Vec<(Edge, ValueId)>,
    },
}

/// SSA construction context using the Braun algorithm.
pub struct SsaBuilder {
    /// First `BlockId` index owned by the current function (`0` in standalone tests).
    block_base: usize,
    /// Per-block definition maps.
    defs: HashMap<BlockId, BlockDefs>,
    /// Dense per-block sealed flags indexed by `block.index() - block_base` (`R3-A4`).
    sealed: Vec<bool>,
    /// Incomplete phis: block → [(location, phi_value)] for unsealed
    /// blocks.
    incomplete_phis: HashMap<BlockId, Vec<(RegOrAcc, ValueId)>>,
    /// Lazily materialized frame-initial constants, one shared value per
    /// location kind (minimal liveness perturbation; vendor citations in
    /// the module docs). The underlying pool constants come from the
    /// lifter's deduplicated scalar pool, so frame-initial values share
    /// their `ConstId` with literal loads of the same constant.
    frame_initial_undefined: Option<ValueId>,
    frame_initial_hole: Option<ValueId>,
    /// Frame-initial constant `ValueId`s materialized for this function, in
    /// creation order (#30).
    pub frame_init_consts: Vec<ValueId>,
    undefined_const: ConstId,
    hole_const: ConstId,
    /// Iterative path-compressed union-find map (`trivial_phi -> replacement`)
    /// for Braun et al. (*CC* 2013) Algorithm 3 trivial-phi elimination.
    alias: HashMap<ValueId, ValueId>,
    /// Result `ValueId` -> defining `InstId` for every `Op::Phi` created in
    /// this function.
    phi_insts: HashMap<ValueId, InstId>,
    /// Virtual location (`RegOrAcc`) for every `Op::Phi` result `ValueId`
    /// created by this builder.
    phi_locs: HashMap<ValueId, RegOrAcc>,
    /// Reverse phi-use adjacency (`operand_phi -> consumer_phis` in deterministic
    /// registration order) driving iterative user-cascade collapse.
    phi_users: HashMap<ValueId, Vec<ValueId>>,
    /// Set of `InstId`s belonging to collapsed trivial `Op::Phi` instructions.
    removed_phis: HashSet<InstId>,
    /// Catch handlers that have BOTH `EdgeKind::Normal` and `EdgeKind::Exceptional`
    /// incoming predecessors: `Exceptional` edges deliver `ExceptionParam(handler)`
    /// in `Acc`, while `Normal` edges read `Acc` from their predecessor block.
    mixed_handler_exc_acc: HashMap<BlockId, ValueId>,
    /// Zero-predecessor catch handlers mapped to their immediate dominator in
    /// the lexical-augmented CFG (`handler -> dom_bb`, `#100`).
    lexical_dom_preds: HashMap<BlockId, BlockId>,
    /// Reverse index `dom_bb -> [handler, ...]` in deterministic registration
    /// order so `lib.rs` seals lexical-handler children when `dom_bb` finishes.
    lexical_dom_children: HashMap<BlockId, Vec<BlockId>>,
}

impl SsaBuilder {
    /// A fresh builder pre-sized for `num_blocks` starting at `block_base`.
    pub fn with_blocks(
        undefined_const: ConstId,
        hole_const: ConstId,
        block_base: usize,
        num_blocks: usize,
    ) -> Self {
        Self {
            block_base,
            defs: HashMap::with_capacity(num_blocks),
            sealed: vec![false; num_blocks],
            incomplete_phis: HashMap::new(),
            frame_initial_undefined: None,
            frame_initial_hole: None,
            frame_init_consts: Vec::new(),
            undefined_const,
            hole_const,
            alias: HashMap::new(),
            phi_insts: HashMap::new(),
            phi_locs: HashMap::new(),
            phi_users: HashMap::new(),
            removed_phis: HashSet::new(),
            mixed_handler_exc_acc: HashMap::new(),
            lexical_dom_preds: HashMap::new(),
            lexical_dom_children: HashMap::new(),
        }
    }

    /// A fresh builder (`block_base = 0`, dynamically grown in unit tests).
    #[cfg(test)]
    pub fn new(undefined_const: ConstId, hole_const: ConstId) -> Self {
        Self::with_blocks(undefined_const, hole_const, 0, 0)
    }

    /// Resolve `v` through the trivial-phi union-find forest with iterative
    /// two-pass path compression (zero recursion, `O(1)` stack).
    #[inline]
    pub fn resolve_alias(&mut self, mut v: ValueId) -> ValueId {
        if self.alias.is_empty() {
            return v;
        }
        let start = v;
        while let Some(&next) = self.alias.get(&v) {
            if next == v {
                break;
            }
            v = next;
        }
        let root = v;
        let mut cur = start;
        while let Some(&next) = self.alias.get(&cur) {
            if next == root || next == cur {
                break;
            }
            self.alias.insert(cur, root);
            cur = next;
        }
        root
    }

    /// Record a definition: `loc` is defined as `val` in `block`.
    pub fn write_variable(&mut self, loc: RegOrAcc, block: BlockId, val: ValueId) {
        let canonical = self.resolve_alias(val);
        self.defs.entry(block).or_default().insert(loc, canonical);
    }

    /// Register `exc_val` (`ValueDef::ExceptionParam(handler)`) for a catch
    /// handler that has BOTH `EdgeKind::Normal` and `EdgeKind::Exceptional`
    /// predecessors so `Op::Phi` construction on `RegOrAcc::Acc` at `handler`
    /// supplies `exc_val` on `Exceptional` edges and predecessor `Acc` on
    /// `Normal` edges.
    pub(crate) fn set_mixed_handler_exc_acc(&mut self, handler: BlockId, exc_val: ValueId) {
        let canonical = self.resolve_alias(exc_val);
        self.mixed_handler_exc_acc.insert(handler, canonical);
    }

    /// Register `dom_bb` as the lexical-augmented immediate dominator of a
    /// zero-predecessor catch `handler` (`#100`).
    pub(crate) fn set_lexical_dom_pred(&mut self, handler: BlockId, dom_bb: BlockId) {
        if let Some(prev_dom) = self.lexical_dom_preds.insert(handler, dom_bb)
            && prev_dom != dom_bb
            && let Some(prev_children) = self.lexical_dom_children.get_mut(&prev_dom)
        {
            prev_children.retain(|&h| h != handler);
        }
        let children = self.lexical_dom_children.entry(dom_bb).or_default();
        if !children.contains(&handler) {
            children.push(handler);
        }
    }

    /// Return the lexical-augmented immediate dominator registered for a
    /// zero-predecessor catch `block`, if any.
    #[inline]
    pub(crate) fn lexical_dom_pred(&self, block: BlockId) -> Option<BlockId> {
        self.lexical_dom_preds.get(&block).copied()
    }

    /// Return zero-predecessor catch handlers whose lexical-augmented immediate
    /// dominator is `dom_bb`, in deterministic registration order.
    #[inline]
    pub(crate) fn lexical_dom_children_of(&self, dom_bb: BlockId) -> Option<&[BlockId]> {
        self.lexical_dom_children.get(&dom_bb).map(Vec::as_slice)
    }

    /// Return the virtual location (`RegOrAcc`) for which `phi_val` was emitted.
    #[inline]
    pub(crate) fn phi_loc(&self, phi_val: ValueId) -> Option<RegOrAcc> {
        self.phi_locs.get(&phi_val).copied()
    }

    /// Replace a post-SSA `Op::Phi` (`phi_inst` -> `phi_val` in `block`) whose
    /// incoming `Exceptional` edges were all pruned (`#100`), recording its
    /// alias and removing `phi_inst` from `block.insts`.
    pub(crate) fn replace_empty_phi<A: IrArenas>(
        &mut self,
        block: BlockId,
        phi_inst: InstId,
        phi_val: ValueId,
        loc: RegOrAcc,
        replacement: ValueId,
        arenas: &mut A,
    ) {
        let resolved = self.resolve_alias(replacement);
        let target = if resolved == phi_val {
            self.frame_initial(loc, arenas)
        } else {
            resolved
        };
        self.alias.insert(phi_val, target);
        self.removed_phis.insert(phi_inst);
        arenas.blocks_mut()[block.index()]
            .insts
            .retain(|&iid| iid != phi_inst);
    }

    /// Read a variable in `block`. If not locally defined, iteratively
    /// searches predecessors on an explicit heap stack and inserts phi
    /// nodes as needed.
    pub(crate) fn read_variable<A: IrArenas>(
        &mut self,
        loc: RegOrAcc,
        block: BlockId,
        arenas: &mut A,
    ) -> ValueId {
        if let Some(val) = self.defs.get(&block).and_then(|m| m.get(&loc)).copied() {
            let resolved = self.resolve_alias(val);
            if resolved != val {
                self.defs.entry(block).or_default().insert(loc, resolved);
            }
            return resolved;
        }
        let val = self.run_ssa_stack(vec![SsaFrame::EnterRead { loc, block }], arenas);
        self.resolve_alias(val)
    }

    /// Drive Braun SSA resolution and phi-operand filling without native
    /// call-stack recursion.
    fn run_ssa_stack<A: IrArenas>(&mut self, mut stack: Vec<SsaFrame>, arenas: &mut A) -> ValueId {
        let mut returned: Option<ValueId> = None;

        'frames: while let Some(frame) = stack.pop() {
            match frame {
                SsaFrame::EnterRead { loc, block } => {
                    debug_assert!(returned.is_none());
                    let mut cur = block;
                    let mut chain: Vec<BlockId> = Vec::new();
                    let mut seen_large: Option<HashSet<BlockId>> = None;

                    let resolved = loop {
                        if let Some(val) = self.defs.get(&cur).and_then(|m| m.get(&loc)).copied() {
                            let canonical = self.resolve_alias(val);
                            if canonical != val {
                                self.defs.entry(cur).or_default().insert(loc, canonical);
                            }
                            break Some(canonical);
                        }

                        let in_chain = if let Some(set) = &seen_large {
                            set.contains(&cur)
                        } else {
                            chain.contains(&cur)
                        };
                        if in_chain {
                            if let Some(&pred_edge) = arenas.blocks()[cur.index()].preds.first() {
                                // Unreachable sealed single-predecessor cycle: break
                                // the cycle with a self-referential 1-entry phi on `cur`.
                                let phi_val = self.emit_empty_phi(loc, cur, arenas);
                                let phi_inst = match arenas.values()[phi_val.index()].def {
                                    ValueDef::Inst(inst) => inst,
                                    _ => unreachable!("phi_val must be an instruction result"),
                                };
                                arenas.insts_mut()[phi_inst.index()].op = Op::Phi {
                                    entries: vec![(pred_edge, phi_val)],
                                };
                                self.write_variable(loc, cur, phi_val);
                                break Some(phi_val);
                            }
                            let val = self.frame_initial(loc, arenas);
                            self.write_variable(loc, cur, val);
                            break Some(val);
                        }

                        let preds_len = arenas.blocks()[cur.index()].preds.len();
                        if preds_len == 0 {
                            if let Some(&dom_bb) = self.lexical_dom_preds.get(&cur) {
                                if !self.is_sealed(cur) {
                                    let phi_val = self.emit_empty_phi(loc, cur, arenas);
                                    self.incomplete_phis
                                        .entry(cur)
                                        .or_default()
                                        .push((loc, phi_val));
                                    self.write_variable(loc, cur, phi_val);
                                    break Some(phi_val);
                                }
                                if let Some(set) = &mut seen_large {
                                    set.insert(cur);
                                } else if chain.len() == 64 {
                                    let mut set: HashSet<BlockId> = chain.iter().copied().collect();
                                    set.insert(cur);
                                    seen_large = Some(set);
                                }
                                chain.push(cur);
                                cur = dom_bb;
                            } else {
                                // Predecessor edges are fully built before SSA
                                // construction starts, so a zero-predecessor block
                                // (entry, or unreachable island head) resolves to
                                // the Ark frame-initial constant instead of an
                                // invalid zero-entry phi.
                                let val = self.frame_initial(loc, arenas);
                                self.write_variable(loc, cur, val);
                                break Some(val);
                            }
                        } else if !self.is_sealed(cur) {
                            let phi_val = self.emit_empty_phi(loc, cur, arenas);
                            self.incomplete_phis
                                .entry(cur)
                                .or_default()
                                .push((loc, phi_val));
                            self.write_variable(loc, cur, phi_val);
                            break Some(phi_val);
                        } else if preds_len == 1 {
                            let next = arenas.blocks()[cur.index()].preds[0].from;
                            if let Some(set) = &mut seen_large {
                                set.insert(cur);
                            } else if chain.len() == 64 {
                                let mut set: HashSet<BlockId> = chain.iter().copied().collect();
                                set.insert(cur);
                                seen_large = Some(set);
                            }
                            chain.push(cur);
                            cur = next;
                        } else {
                            // Multiple predecessors on a sealed block: insert an
                            // empty phi and write before recursing to break cycles.
                            let phi_val = self.emit_empty_phi(loc, cur, arenas);
                            self.write_variable(loc, cur, phi_val);
                            chain.push(cur);
                            let preds = arenas.blocks()[cur.index()].preds.clone();
                            let cap = preds.len();
                            stack.push(SsaFrame::FinishChain {
                                loc,
                                chain: std::mem::take(&mut chain),
                            });
                            stack.push(SsaFrame::FillPhi {
                                loc,
                                block: cur,
                                phi_val,
                                preds,
                                next_idx: 0,
                                entries: Vec::with_capacity(cap),
                            });
                            break None;
                        }
                    };

                    if let Some(val) = resolved {
                        for &b in chain.iter().rev() {
                            self.write_variable(loc, b, val);
                        }
                        returned = Some(val);
                    }
                }
                SsaFrame::FinishChain { loc, chain } => {
                    let Some(val) = returned else {
                        unreachable!("FinishChain resumed without child return value");
                    };
                    for &b in chain.iter().rev() {
                        self.write_variable(loc, b, val);
                    }
                }
                SsaFrame::FillPhi {
                    loc,
                    block,
                    phi_val,
                    preds,
                    mut next_idx,
                    mut entries,
                } => {
                    if let Some(val) = returned.take() {
                        entries.push((preds[next_idx - 1], val));
                    }

                    while next_idx < preds.len() {
                        let edge = preds[next_idx];
                        next_idx += 1;
                        if loc == RegOrAcc::Acc
                            && edge.kind == EdgeKind::Exceptional
                            && let Some(&exc_val) = self.mixed_handler_exc_acc.get(&block)
                        {
                            let canonical = self.resolve_alias(exc_val);
                            entries.push((edge, canonical));
                            continue;
                        }
                        if let Some(val) =
                            self.defs.get(&edge.from).and_then(|m| m.get(&loc)).copied()
                        {
                            let canonical = self.resolve_alias(val);
                            entries.push((edge, canonical));
                        } else {
                            let child_block = edge.from;
                            stack.push(SsaFrame::FillPhi {
                                loc,
                                block,
                                phi_val,
                                preds,
                                next_idx,
                                entries,
                            });
                            stack.push(SsaFrame::EnterRead {
                                loc,
                                block: child_block,
                            });
                            continue 'frames;
                        }
                    }

                    let phi_inst = match arenas.values()[phi_val.index()].def {
                        ValueDef::Inst(inst) => inst,
                        _ => unreachable!("phi_val must be an instruction result"),
                    };
                    for (_, op_val) in &mut entries {
                        let resolved = self.resolve_alias(*op_val);
                        *op_val = resolved;
                        if resolved != phi_val && self.phi_insts.contains_key(&resolved) {
                            let users = self.phi_users.entry(resolved).or_default();
                            if !users.contains(&phi_val) {
                                users.push(phi_val);
                            }
                        }
                    }
                    arenas.insts_mut()[phi_inst.index()].op = Op::Phi { entries };
                    returned = Some(self.try_remove_trivial_phi(phi_val, arenas));
                }
            }
        }

        match returned {
            Some(val) => val,
            None => unreachable!("SSA stack finished without producing a ValueId"),
        }
    }

    /// The frame-initial value for a location with no reaching
    /// definition: one shared `Const::Undefined` for vregs, one shared
    /// `Const::Hole` for the accumulator. v0.2 represents these as
    /// `ValueDef::Const` — constants dominate everything and need no
    /// materializing instruction.
    pub(crate) fn frame_initial<A: IrArenas>(&mut self, loc: RegOrAcc, arenas: &mut A) -> ValueId {
        let cached = match loc {
            RegOrAcc::Acc => self.frame_initial_hole,
            RegOrAcc::Reg(_) => self.frame_initial_undefined,
        };
        if let Some(val) = cached {
            return val;
        }

        let const_id = match loc {
            RegOrAcc::Acc => self.hole_const,
            RegOrAcc::Reg(_) => self.undefined_const,
        };
        let values = arenas.values_mut();
        let val = ValueId::new(values.len() as u32);
        values.push(Value {
            def: ValueDef::Const(const_id),
            ty: Ty::Any,
        });

        match loc {
            RegOrAcc::Acc => self.frame_initial_hole = Some(val),
            RegOrAcc::Reg(_) => self.frame_initial_undefined = Some(val),
        }
        self.frame_init_consts.push(val);
        val
    }

    /// Mark a block as sealed (all predecessors are known). Completes
    /// any incomplete phis.
    pub(crate) fn seal_block<A: IrArenas>(&mut self, block: BlockId, arenas: &mut A) {
        let rel = block
            .index()
            .checked_sub(self.block_base)
            .expect("sealed block precedes function block_base");
        if rel >= self.sealed.len() {
            self.sealed.resize(rel + 1, false);
        }
        self.sealed[rel] = true;
        if let Some(incomplete) = self.incomplete_phis.remove(&block) {
            for (loc, phi_val) in incomplete {
                self.add_phi_operands(loc, block, phi_val, arenas);
            }
        }
    }

    /// Whether the block is sealed.
    #[inline]
    pub fn is_sealed(&self, block: BlockId) -> bool {
        block
            .index()
            .checked_sub(self.block_base)
            .and_then(|rel| self.sealed.get(rel))
            .copied()
            .unwrap_or(false)
    }

    /// Emit an empty phi node in `block`, register it in `phi_insts` and
    /// `phi_locs`, and return its result value.
    fn emit_empty_phi<A: IrArenas>(
        &mut self,
        loc: RegOrAcc,
        block: BlockId,
        arenas: &mut A,
    ) -> ValueId {
        let (inst_id, result) = emit_inst(
            arenas,
            block,
            Op::Phi {
                entries: Vec::new(),
            },
            None,
        );
        let phi_val = result.expect("phi has a result");
        self.phi_insts.insert(phi_val, inst_id);
        self.phi_locs.insert(phi_val, loc);
        phi_val
    }

    /// Fill phi operands by reading the variable from each predecessor
    /// edge on the explicit SSA stack.
    fn add_phi_operands<A: IrArenas>(
        &mut self,
        loc: RegOrAcc,
        block: BlockId,
        phi_val: ValueId,
        arenas: &mut A,
    ) -> ValueId {
        let mut preds = arenas.blocks()[block.index()].preds.clone();
        if preds.is_empty()
            && let Some(&dom_bb) = self.lexical_dom_preds.get(&block)
        {
            preds.push(Edge {
                from: dom_bb,
                kind: EdgeKind::Exceptional,
            });
        }
        let cap = preds.len();
        self.run_ssa_stack(
            vec![SsaFrame::FillPhi {
                loc,
                block,
                phi_val,
                preds,
                next_idx: 0,
                entries: Vec::with_capacity(cap),
            }],
            arenas,
        )
    }

    /// Iteratively collapse `phi_val` and any cascading consumer `Op::Phi`s
    /// that become trivial (Braun et al. *CC* 2013 Algorithm 3, iterative
    /// union-find + phi-user worklist), removing dead `Op::Phi` instructions
    /// from `block.insts` immediately.
    fn try_remove_trivial_phi<A: IrArenas>(&mut self, phi_val: ValueId, arenas: &mut A) -> ValueId {
        self.collapse_trivial_phis_from(vec![phi_val], arenas);
        self.resolve_alias(phi_val)
    }

    /// Run iterative worklist trivial-phi elimination starting from `seeds`
    /// (`O(1)` call stack, zero `HashMap`/`HashSet` iteration for `N20`).
    fn collapse_trivial_phis_from<A: IrArenas>(&mut self, seeds: Vec<ValueId>, arenas: &mut A) {
        let mut worklist: Vec<ValueId> = Vec::with_capacity(seeds.len());
        let mut queued: HashSet<ValueId> = HashSet::with_capacity(seeds.len());
        for s in seeds {
            if !self.alias.contains_key(&s) && queued.insert(s) {
                worklist.push(s);
            }
        }

        while let Some(p_val) = worklist.pop() {
            queued.remove(&p_val);
            if self.alias.contains_key(&p_val) {
                continue;
            }
            let Some(&p_inst) = self.phi_insts.get(&p_val) else {
                continue;
            };
            if self.removed_phis.contains(&p_inst) {
                continue;
            }

            let mut entries = match &arenas.insts()[p_inst.index()].op {
                Op::Phi { entries } if !entries.is_empty() => entries.clone(),
                // Incomplete phi in an unsealed block (or non-phi): never collapse yet.
                _ => continue,
            };

            let mut same: Option<ValueId> = None;
            let mut non_trivial = false;
            for (_, op_val) in &mut entries {
                let resolved = self.resolve_alias(*op_val);
                *op_val = resolved;
                if resolved == p_val {
                    continue; // self-reference
                }
                match same {
                    None => same = Some(resolved),
                    Some(s) if s == resolved => {}
                    Some(_) => {
                        non_trivial = true;
                    }
                }
            }

            if non_trivial {
                // Keep live non-trivial phi's operands canonicalized and ensure
                // `p_val` is subscribed to any phi operand it now references
                // after intermediate forwarding.
                for &(_, op_val) in &entries {
                    if op_val != p_val && self.phi_insts.contains_key(&op_val) {
                        let users = self.phi_users.entry(op_val).or_default();
                        if !users.contains(&p_val) {
                            users.push(p_val);
                        }
                    }
                }
                arenas.insts_mut()[p_inst.index()].op = Op::Phi { entries };
                continue;
            }

            // If `same` is `None`, all incoming operands self-reference `p_val`
            // (an unreachable sealed cycle prior to `sweep_dead_blocks`, or an
            // unsealed zero-predecessor lexical-dom handler in a disconnected cycle).
            let owner_bb = arenas.insts()[p_inst.index()].block;
            let replacement = match same {
                Some(r) => r,
                None if arenas.blocks()[owner_bb.index()].preds.is_empty() => {
                    let loc = self
                        .phi_locs
                        .get(&p_val)
                        .copied()
                        .unwrap_or(RegOrAcc::Reg(0));
                    self.frame_initial(loc, arenas)
                }
                None => {
                    arenas.insts_mut()[p_inst.index()].op = Op::Phi { entries };
                    continue;
                }
            };
            let replacement = self.resolve_alias(replacement);
            if replacement == p_val {
                continue;
            }

            self.alias.insert(p_val, replacement);
            self.removed_phis.insert(p_inst);
            arenas.blocks_mut()[owner_bb.index()]
                .insts
                .retain(|&iid| iid != p_inst);

            if let Some(users) = self.phi_users.remove(&p_val) {
                let rep_is_phi = self.phi_insts.contains_key(&replacement)
                    && !self.alias.contains_key(&replacement);
                for u_phi in users {
                    if u_phi == p_val || self.alias.contains_key(&u_phi) {
                        continue;
                    }
                    if rep_is_phi && u_phi != replacement {
                        let rep_users = self.phi_users.entry(replacement).or_default();
                        if !rep_users.contains(&u_phi) {
                            rep_users.push(u_phi);
                        }
                    }
                    if queued.insert(u_phi) {
                        worklist.push(u_phi);
                    }
                }
            }
        }
    }

    /// Re-run the iterative trivial-phi cascade over all surviving `Op::Phi`s
    /// in `fd` (catching phis reduced to trivial by dead-block sweeping),
    /// prune collapsed `Op::Phi` instructions from `block.insts`, and rewrite
    /// every SSA use across instructions (`Op::for_each_operand_mut`), catch
    /// handlers, and `fd.debug`.
    pub(crate) fn finalize_function_data<A: IrArenas>(
        &mut self,
        arenas: &mut A,
        fd: &mut FunctionData,
    ) {
        let mut seeds: Vec<ValueId> = Vec::new();

        {
            let (blocks, insts) = arenas.blocks_and_insts_mut();
            for &bb in &fd.blocks {
                for &iid in &blocks[bb.index()].insts {
                    if self.removed_phis.contains(&iid) {
                        continue;
                    }
                    let Some(phi_val) = insts[iid.index()].result else {
                        continue;
                    };
                    if !insts[iid.index()].op.is_phi() {
                        break; // Phis form a contiguous prefix of `block.insts`.
                    }
                    self.phi_insts.entry(phi_val).or_insert(iid);
                    if let Op::Phi { entries } = &mut insts[iid.index()].op {
                        let mut operand_phis: Vec<ValueId> = Vec::new();
                        for (_, v) in entries.iter_mut() {
                            let resolved = self.resolve_alias(*v);
                            *v = resolved;
                            if resolved != phi_val && self.phi_insts.contains_key(&resolved) {
                                operand_phis.push(resolved);
                            }
                        }
                        for op_phi in operand_phis {
                            let users = self.phi_users.entry(op_phi).or_default();
                            if !users.contains(&phi_val) {
                                users.push(phi_val);
                            }
                        }
                    }
                    seeds.push(phi_val);
                }
            }
        }

        if !seeds.is_empty() {
            self.collapse_trivial_phis_from(seeds, arenas);
        }

        if self.alias.is_empty() && self.removed_phis.is_empty() {
            return;
        }

        let mut surviving_insts: Vec<InstId> = Vec::new();
        let need_debug_fix = fd.debug.is_some();

        {
            let (blocks, insts) = arenas.blocks_and_insts_mut();
            for &bb in &fd.blocks {
                if !self.removed_phis.is_empty() {
                    blocks[bb.index()]
                        .insts
                        .retain(|iid| !self.removed_phis.contains(iid));
                }
                for &iid in &blocks[bb.index()].insts {
                    if need_debug_fix {
                        surviving_insts.push(iid);
                    }
                    if !self.alias.is_empty() {
                        insts[iid.index()]
                            .op
                            .for_each_operand_mut(|v| *v = self.resolve_alias(*v));
                    }
                }
            }
        }

        if !self.alias.is_empty() {
            for region in &mut fd.try_regions {
                for catch in &mut region.catches {
                    catch.exception = self.resolve_alias(catch.exception);
                }
            }
        }

        if let Some(dbg) = &mut fd.debug
            && !self.removed_phis.is_empty()
        {
            dbg.line_table
                .retain(|e| !self.removed_phis.contains(&e.inst));
            dbg.column_table
                .retain(|e| !self.removed_phis.contains(&e.inst));
            for ln in &mut dbg.local_names {
                if let Some(scope) = ln.scope {
                    let start = surviving_insts
                        .iter()
                        .copied()
                        .find(|iid| iid.index() >= scope.start.index());
                    let end = surviving_insts
                        .iter()
                        .rev()
                        .copied()
                        .find(|iid| iid.index() <= scope.end.index());
                    ln.scope = match (start, end) {
                        (Some(s), Some(e)) if s.index() <= e.index() => {
                            Some(LocalScope { start: s, end: e })
                        }
                        _ => None,
                    };
                }
            }
        }
    }

    /// Convenience wrapper over [`Self::finalize_function_data`] for unit tests.
    #[cfg(test)]
    pub fn finalize_function(&mut self, module: &mut abcd_ir::Module, func_id: abcd_ir::FuncId) {
        let placeholder = FunctionData::new(
            abcd_ir::ClassId::new(0),
            abcd_ir::Sym::new(0),
            abcd_ir::FunctionKind::Function,
        );
        let mut fd = std::mem::replace(&mut module.functions[func_id.index()], placeholder);
        self.finalize_function_data(module, &mut fd);
        module.functions[func_id.index()] = fd;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use abcd_ir::{Block, Const, EdgeKind, FuncId, Module};

    fn fresh_builder() -> (Module, SsaBuilder) {
        let mut module = Module::new();
        let undef = module.consts.push(Const::Undefined);
        let hole = module.consts.push(Const::Hole);
        let ssa = SsaBuilder::new(undef, hole);
        (module, ssa)
    }

    fn push_block(module: &mut Module) -> BlockId {
        let id = BlockId::new(module.blocks.len() as u32);
        module.blocks.push(Block::default());
        id
    }

    fn add_normal_edge(module: &mut Module, from: BlockId, to: BlockId) {
        module.blocks[to.index()].preds.push(Edge {
            from,
            kind: EdgeKind::Normal,
        });
    }

    #[test]
    fn deep_linear_chain_uses_constant_stack() {
        let handle = std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(|| {
                let (mut module, mut ssa) = fresh_builder();
                let n = 5_000usize;
                let mut blocks = Vec::with_capacity(n);
                for i in 0..n {
                    let bb = push_block(&mut module);
                    if i > 0 {
                        add_normal_edge(&mut module, blocks[i - 1], bb);
                    }
                    blocks.push(bb);
                }
                let param = ValueId::new(module.values.len() as u32);
                module.values.push(Value {
                    def: ValueDef::Param(0),
                    ty: Ty::Any,
                });
                ssa.write_variable(RegOrAcc::Reg(0), blocks[0], param);
                for &bb in &blocks {
                    ssa.seal_block(bb, &mut module);
                }

                let tail = blocks[n - 1];
                assert_eq!(
                    ssa.read_variable(RegOrAcc::Reg(0), tail, &mut module),
                    param
                );
                let uninit = ssa.read_variable(RegOrAcc::Reg(1), tail, &mut module);
                assert!(matches!(
                    module.values[uninit.index()].def,
                    ValueDef::Const(_)
                ));
            })
            .unwrap();
        handle.join().unwrap();
    }

    #[test]
    fn deep_diamond_chain_uses_constant_stack() {
        let handle = std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(|| {
                let (mut module, mut ssa) = fresh_builder();
                let diamonds = 2_000usize;
                let entry = push_block(&mut module);
                let v0 = ValueId::new(module.values.len() as u32);
                module.values.push(Value {
                    def: ValueDef::Param(0),
                    ty: Ty::Any,
                });
                let v1 = ValueId::new(module.values.len() as u32);
                module.values.push(Value {
                    def: ValueDef::Param(1),
                    ty: Ty::Any,
                });
                // Reg(0) stays constant across all diamonds (trivial-phi collapse);
                // Reg(1) gets redefined on one arm of the first diamond (non-trivial phi chain).
                ssa.write_variable(RegOrAcc::Reg(0), entry, v0);
                ssa.write_variable(RegOrAcc::Reg(1), entry, v0);
                ssa.seal_block(entry, &mut module);

                let mut prev = entry;
                for i in 0..diamonds {
                    let left = push_block(&mut module);
                    let right = push_block(&mut module);
                    let merge = push_block(&mut module);
                    add_normal_edge(&mut module, prev, left);
                    add_normal_edge(&mut module, prev, right);
                    add_normal_edge(&mut module, left, merge);
                    add_normal_edge(&mut module, right, merge);
                    if i == 0 {
                        ssa.write_variable(RegOrAcc::Reg(1), right, v1);
                    }
                    ssa.seal_block(left, &mut module);
                    ssa.seal_block(right, &mut module);
                    ssa.seal_block(merge, &mut module);
                    prev = merge;
                }

                // Trivial phis collapse all 2,000 diamonds back to `v0` and
                // leave zero dead `Op::Phi` instructions for `Reg(0)`.
                assert_eq!(ssa.read_variable(RegOrAcc::Reg(0), prev, &mut module), v0);
                let live_phis_after_r0: usize = module
                    .blocks
                    .iter()
                    .flat_map(|b| &b.insts)
                    .filter(|&&iid| module.insts[iid.index()].op.is_phi())
                    .count();
                assert_eq!(
                    live_phis_after_r0, 0,
                    "all 2,000 trivial diamond phis for Reg(0) must be removed from block.insts"
                );
                // Non-trivial phi at diamond 0 survives and propagates cleanly,
                // while all 1,999 downstream diamonds collapse to `joined`.
                let joined = ssa.read_variable(RegOrAcc::Reg(1), prev, &mut module);
                assert_ne!(joined, v0);
                assert_ne!(joined, v1);
                let live_phis_after_r1: usize = module
                    .blocks
                    .iter()
                    .flat_map(|b| &b.insts)
                    .filter(|&&iid| module.insts[iid.index()].op.is_phi())
                    .count();
                assert_eq!(
                    live_phis_after_r1, 1,
                    "only the single non-trivial join phi at diamond 0 survives across 2,000 diamonds"
                );
            })
            .unwrap();
        handle.join().unwrap();
    }

    #[test]
    fn unreachable_single_pred_cycle_terminates() {
        let (mut module, mut ssa) = fresh_builder();
        let entry = push_block(&mut module);
        let b1 = push_block(&mut module);
        let b2 = push_block(&mut module);
        let b3 = push_block(&mut module);
        // Sealed dead cycle b1 <-> b2 feeding b3.
        add_normal_edge(&mut module, b2, b1);
        add_normal_edge(&mut module, b1, b2);
        add_normal_edge(&mut module, b2, b3);
        for bb in [entry, b1, b2, b3] {
            ssa.seal_block(bb, &mut module);
        }

        let val = ssa.read_variable(RegOrAcc::Reg(0), b3, &mut module);
        assert!(matches!(module.values[val.index()].def, ValueDef::Inst(_)));
    }

    #[test]
    fn cascading_cyclic_trivial_phi_web_rewrites_uses_and_debug() {
        use abcd_ir::{
            BinOp, ClassData, ClassId, ColumnEntry, DebugData, FunctionData, FunctionKind,
            LineEntry, LocalName,
        };

        let (mut module, mut ssa) = fresh_builder();
        let sym = module.sym.intern("test");
        let mut cls = ClassData::new(sym, sym);
        let func_id = FuncId::new(0);
        cls.methods.push(func_id);
        module.classes.push(cls);

        // CFG with mutual cycle `h1 <-> h2` entered from `entry`, joining at `exit`:
        // - `entry` defines `Reg(0) = param0`
        // - `h1` (unsealed first) creates incomplete `P1`, emits `add(P1, P1)`
        // - `h2` (unsealed first) creates incomplete `P2`
        // - `exit` merges `h1` and `h2` (`P3 = phi(P1, P2)`), emits `return P3`
        // When `h1`, `h2`, and `exit` seal, `{P1, P2, P3}` form a mutually
        // dependent trivial-phi web that must cascade completely to `param0`!
        let entry = push_block(&mut module);
        let h1 = push_block(&mut module);
        let h2 = push_block(&mut module);
        let exit = push_block(&mut module);

        add_normal_edge(&mut module, entry, h1);
        add_normal_edge(&mut module, h2, h1);
        add_normal_edge(&mut module, h1, h2);
        add_normal_edge(&mut module, h1, exit);
        add_normal_edge(&mut module, h2, exit);

        let param0 = ValueId::new(module.values.len() as u32);
        module.values.push(Value {
            def: ValueDef::Param(0),
            ty: Ty::Any,
        });
        let cond_cid = module.consts.intern(Const::Bool(true));

        let mut fd = FunctionData::new(ClassId::new(0), sym, FunctionKind::Function);
        fd.params.push(param0);
        fd.blocks = vec![entry, h1, h2, exit];
        module.functions.push(fd);

        // Translate `entry` and seal it.
        ssa.write_variable(RegOrAcc::Reg(0), entry, param0);
        emit_inst(&mut module, entry, Op::Branch { dest: h1 }, None);
        ssa.seal_block(entry, &mut module);

        // Read `Reg(0)` in unsealed `h1` -> incomplete `p1`, used by `BinaryOp` BEFORE sealing!
        let p1 = ssa.read_variable(RegOrAcc::Reg(0), h1, &mut module);
        let p1_iid = match module.values[p1.index()].def {
            ValueDef::Inst(iid) => iid,
            _ => panic!("expected incomplete phi inst"),
        };
        let (add_iid, add_res) = emit_inst(
            &mut module,
            h1,
            Op::BinaryOp {
                op: BinOp::Add,
                left: p1,
                right: p1,
            },
            None,
        );
        let (_, cond1) = emit_inst(&mut module, h1, Op::LoadConst(cond_cid), None);
        emit_inst(
            &mut module,
            h1,
            Op::CondBranch {
                cond: cond1.unwrap(),
                true_dest: h2,
                false_dest: exit,
            },
            None,
        );

        // Read `Reg(0)` in unsealed `h2` -> incomplete `p2`.
        let p2 = ssa.read_variable(RegOrAcc::Reg(0), h2, &mut module);
        let (_, cond2) = emit_inst(&mut module, h2, Op::LoadConst(cond_cid), None);
        emit_inst(
            &mut module,
            h2,
            Op::CondBranch {
                cond: cond2.unwrap(),
                true_dest: h1,
                false_dest: exit,
            },
            None,
        );

        // Seal `exit` while `h1`/`h2` are still unsealed so `p3 = phi(p1, p2)` is non-trivial initially!
        ssa.seal_block(exit, &mut module);
        let p3 = ssa.read_variable(RegOrAcc::Reg(0), exit, &mut module);
        assert_ne!(
            p3, param0,
            "p3 initially joins two distinct incomplete phis"
        );
        let (ret_iid, _) = emit_inst(
            &mut module,
            exit,
            Op::Return {
                value: Some(add_res.unwrap()),
            },
            None,
        );
        let (use_p3_iid, _) = emit_inst(&mut module, h2, Op::Mov { src: p2 }, None);
        // Move `Mov` before `CondBranch` in `h2` so terminator stays last.
        let h2_len = module.blocks[h2.index()].insts.len();
        module.blocks[h2.index()].insts.swap(h2_len - 2, h2_len - 1);
        let _ = use_p3_iid;

        // Also attach a `DebugData` referencing `p1_iid` to test debug cleanup.
        module.functions[func_id.index()].debug = Some(DebugData {
            source_file: Some(sym),
            source_code: None,
            line_table: vec![
                LineEntry {
                    inst: p1_iid,
                    line: 1,
                },
                LineEntry {
                    inst: add_iid,
                    line: 2,
                },
            ],
            column_table: vec![ColumnEntry {
                inst: p1_iid,
                column: 5,
            }],
            local_names: vec![LocalName {
                name: sym,
                ty: None,
                scope: Some(LocalScope {
                    start: p1_iid,
                    end: ret_iid,
                }),
            }],
            param_names: Vec::new(),
            scope_names: None,
        });

        // Now seal `h1` and `h2`: `p1`, `p2`, AND downstream consumer `p3` must
        // all cascade to `param0`!
        ssa.seal_block(h1, &mut module);
        ssa.seal_block(h2, &mut module);
        assert_eq!(ssa.resolve_alias(p1), param0);
        assert_eq!(ssa.resolve_alias(p2), param0);
        assert_eq!(
            ssa.resolve_alias(p3),
            param0,
            "consumer phi p3 collapsed via user-cascade"
        );

        ssa.finalize_function(&mut module, func_id);

        // Zero `Op::Phi` instructions remain in any block!
        for &bb in &[entry, h1, h2, exit] {
            assert!(
                module.blocks[bb.index()]
                    .insts
                    .iter()
                    .all(|&iid| !module.insts[iid.index()].op.is_phi()),
                "all trivial phis must be removed from block {bb:?}"
            );
        }
        // Pre-seal `BinaryOp` operands were rewritten from `p1` to `param0`.
        assert!(matches!(
            module.insts[add_iid.index()].op,
            Op::BinaryOp {
                left,
                right,
                ..
            } if left == param0 && right == param0
        ));
        // Debug entries referencing `p1_iid` were pruned/adjusted cleanly.
        let dbg = module.functions[func_id.index()].debug.as_ref().unwrap();
        assert_eq!(dbg.line_table.len(), 1);
        assert_eq!(dbg.line_table[0].inst, add_iid);
        assert!(dbg.column_table.is_empty());
        assert_eq!(
            dbg.local_names[0].scope,
            Some(LocalScope {
                start: add_iid,
                end: ret_iid,
            })
        );

        let report = abcd_ir::verify_module(&module);
        assert!(
            report.is_ok(),
            "verifier errors after cascading trivial-phi cleanup: {:?}",
            report.errors
        );
    }

    #[test]
    fn lexical_dom_pred_resolves_sealed_and_unsealed_zero_pred_handlers_without_phis() {
        let (mut module, mut ssa) = fresh_builder();
        let entry = push_block(&mut module);
        let cold_handler = push_block(&mut module);
        let dom_block = push_block(&mut module);
        let warm_handler = push_block(&mut module);

        add_normal_edge(&mut module, entry, dom_block);
        assert!(module.blocks[cold_handler.index()].preds.is_empty());
        assert!(module.blocks[warm_handler.index()].preds.is_empty());

        ssa.set_lexical_dom_pred(cold_handler, dom_block);
        ssa.set_lexical_dom_pred(warm_handler, dom_block);
        ssa.seal_block(entry, &mut module);

        // `cold_handler` is read BEFORE `dom_block` is translated/sealed:
        // emits a temporary incomplete phi that must collapse and vanish upon sealing.
        let cold_v0 = ssa.read_variable(RegOrAcc::Reg(0), cold_handler, &mut module);
        let (mov_iid, _) = emit_inst(&mut module, cold_handler, Op::Mov { src: cold_v0 }, None);
        emit_inst(&mut module, cold_handler, Op::Unreachable, None);

        // Translate `dom_block`: defines `Reg(0) = c99`, then seal `dom_block` + children.
        ssa.seal_block(dom_block, &mut module);
        let c99_cid = module.consts.push(Const::number(99.0));
        let (_, c99_opt) = emit_inst(&mut module, dom_block, Op::LoadConst(c99_cid), None);
        let c99 = c99_opt.unwrap();
        ssa.write_variable(RegOrAcc::Reg(0), dom_block, c99);
        emit_inst(
            &mut module,
            dom_block,
            Op::Return { value: Some(c99) },
            None,
        );

        ssa.seal_block(cold_handler, &mut module);
        ssa.seal_block(warm_handler, &mut module);

        // `warm_handler` is already sealed when read: walks `cur = dom_block` directly.
        let warm_v0 = ssa.read_variable(RegOrAcc::Reg(0), warm_handler, &mut module);
        assert_eq!(warm_v0, c99);
        assert_eq!(ssa.resolve_alias(cold_v0), c99);
        emit_inst(
            &mut module,
            warm_handler,
            Op::Return {
                value: Some(warm_v0),
            },
            None,
        );

        let cls = module.classes.len() as u32;
        let sym = module.sym.intern("lex_dom_test");
        let mut cls_data = abcd_ir::ClassData::new(sym, sym);
        cls_data.methods.push(FuncId::new(0));
        module.classes.push(cls_data);
        let mut fd = FunctionData::new(
            abcd_ir::ClassId::new(cls),
            sym,
            abcd_ir::FunctionKind::Function,
        );
        fd.blocks = vec![entry, cold_handler, dom_block, warm_handler];
        emit_inst(&mut module, entry, Op::Branch { dest: dom_block }, None);
        module.functions.push(fd);

        ssa.finalize_function(&mut module, FuncId::new(0));
        module.functions[0].frame_init_consts = ssa.frame_init_consts.clone();

        for &bb in &[entry, cold_handler, dom_block, warm_handler] {
            assert!(
                module.blocks[bb.index()]
                    .insts
                    .iter()
                    .all(|&iid| !module.insts[iid.index()].op.is_phi()),
                "zero Op::Phi instructions may remain in {bb:?}"
            );
        }
        assert_eq!(module.insts[mov_iid.index()].op, Op::Mov { src: c99 });
        assert!(abcd_ir::verify_module(&module).is_ok());
    }
}
