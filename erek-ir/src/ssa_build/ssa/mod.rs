//! Iterative Braun SSA construction ("Simple and Efficient Construction of SSA
//! Form", Braun et al., *CC* 2013) over register and accumulator+register VMs.
//!
//! Key invariants:
//! - [`Op::Phi`] entries key on kind-qualified [`Edge`]s so [`EdgeKind::Exceptional`]
//!   edges are first-class (`T5`);
//! - uninitialized virtual registers and accumulator slots materialize lazily as
//!   shared [`ValueDef::Const`] values (`ADR-04`, `#30`) rather than synthetic
//!   entry-block instructions;
//! - every resolution walk, phi-operand fill, and trivial-phi cascade executes
//!   on explicit heap workstacks in `O(1)` call-stack space with zero recursion
//!   and `N20` deterministic ordering.

mod collapse;

use std::collections::{HashMap, HashSet};

use crate::{BlockId, ConstId, Edge, EdgeKind, InstId, Op, Ty, Value, ValueDef, ValueId};

use crate::ssa_build::arenas::{IrArenas, emit_inst};
use crate::ssa_build::cfg::RawBlock;

pub use crate::ssa_build::cfg::RegOrAcc;

/// Per-block SSA state: maps each virtual location to its current SSA value.
type BlockDefs = HashMap<RegOrAcc, ValueId>;

/// Explicit heap-stack frame for iterative Braun SSA resolution.
enum SsaFrame {
    /// Begin reading `loc` in `block` (walks sealed single-predecessor chains
    /// iteratively in `O(1)` call-stack space).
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

/// Iterative Braun SSA construction context for a single function body.
pub struct SsaBuilder {
    /// First `BlockId` index owned by the current function (`0` in standalone/local builders).
    block_base: usize,
    /// Per-block definition maps.
    defs: HashMap<BlockId, BlockDefs>,
    /// Dense per-block sealed flags indexed by `block.index() - block_base` (`R3-A4`).
    sealed: Vec<bool>,
    /// Incomplete phis: `block -> [(location, phi_value)]` for unsealed blocks.
    incomplete_phis: HashMap<BlockId, Vec<(RegOrAcc, ValueId)>>,
    /// Lazily materialized shared `Const::Undefined` value for uninitialized registers.
    frame_initial_undefined: Option<ValueId>,
    /// Lazily materialized shared `Const::Hole` value for an uninitialized accumulator.
    frame_initial_hole: Option<ValueId>,
    /// Frame-initial constant `ValueId`s materialized for this function, in
    /// creation order (`#30`).
    pub frame_init_consts: Vec<ValueId>,
    undefined_const: ConstId,
    hole_const: ConstId,
    /// Iterative path-compressed union-find map (`trivial_phi -> replacement`)
    /// for Braun et al. (*CC* 2013) Algorithm 3 trivial-phi elimination.
    pub(super) alias: HashMap<ValueId, ValueId>,
    /// Result `ValueId -> defining InstId` for every `Op::Phi` created in this function.
    pub(super) phi_insts: HashMap<ValueId, InstId>,
    /// Virtual location (`RegOrAcc`) for every `Op::Phi` result `ValueId`.
    pub(super) phi_locs: HashMap<ValueId, RegOrAcc>,
    /// Reverse phi-use adjacency (`operand_phi -> consumer_phis` in deterministic
    /// registration order) driving iterative user-cascade collapse.
    pub(super) phi_users: HashMap<ValueId, Vec<ValueId>>,
    /// Set of `InstId`s belonging to collapsed trivial `Op::Phi` instructions.
    pub(super) removed_phis: HashSet<InstId>,
    /// Catch handlers that have BOTH `EdgeKind::Normal` and `EdgeKind::Exceptional`
    /// incoming predecessors: `Exceptional` edges deliver `ExceptionParam(handler)`
    /// in `Acc`, while `Normal` edges read `Acc` from their predecessor block.
    mixed_handler_exc_acc: HashMap<BlockId, ValueId>,
    /// Zero-predecessor catch handlers mapped to their immediate dominator in
    /// the lexical-augmented CFG (`handler -> dom_bb`, `#100`).
    lexical_dom_preds: HashMap<BlockId, BlockId>,
    /// Reverse index `dom_bb -> [handler, ...]` in deterministic registration
    /// order so lexical-handler children seal as soon as `dom_bb` finishes.
    lexical_dom_children: HashMap<BlockId, Vec<BlockId>>,
}

impl SsaBuilder {
    /// Create a builder pre-sized for `num_blocks` starting at `block_base`.
    #[must_use]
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

    /// Create a standalone builder (`block_base = 0`, dynamically grown).
    #[must_use]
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
    /// handler that has BOTH [`EdgeKind::Normal`] and [`EdgeKind::Exceptional`]
    /// predecessors so [`Op::Phi`] construction on [`RegOrAcc::Acc`] at `handler`
    /// supplies `exc_val` on `Exceptional` edges and predecessor `Acc` on
    /// `Normal` edges.
    pub fn set_mixed_handler_exc_acc(&mut self, handler: BlockId, exc_val: ValueId) {
        let canonical = self.resolve_alias(exc_val);
        self.mixed_handler_exc_acc.insert(handler, canonical);
    }

    /// Register `dom_bb` as the lexical-augmented immediate dominator of a
    /// zero-predecessor catch `handler` (`#100`).
    pub fn set_lexical_dom_pred(&mut self, handler: BlockId, dom_bb: BlockId) {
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
    #[must_use]
    #[inline]
    pub fn lexical_dom_pred(&self, block: BlockId) -> Option<BlockId> {
        self.lexical_dom_preds.get(&block).copied()
    }

    /// Return zero-predecessor catch handlers whose lexical-augmented immediate
    /// dominator is `dom_bb`, in deterministic registration order.
    #[must_use]
    #[inline]
    pub fn lexical_dom_children_of(&self, dom_bb: BlockId) -> Option<&[BlockId]> {
        self.lexical_dom_children.get(&dom_bb).map(Vec::as_slice)
    }

    /// Return the virtual location ([`RegOrAcc`]) for which `phi_val` was emitted.
    #[must_use]
    #[inline]
    pub fn phi_loc(&self, phi_val: ValueId) -> Option<RegOrAcc> {
        self.phi_locs.get(&phi_val).copied()
    }

    /// Read `loc` in `block`. If not locally defined, iteratively searches
    /// predecessors on an explicit heap stack and inserts [`Op::Phi`] nodes as
    /// needed.
    pub fn read_variable<A: IrArenas>(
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
                                // the frame-initial constant instead of an invalid
                                // zero-entry phi.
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

    /// Return (materializing lazily on first use) the frame-initial constant
    /// [`ValueId`] for `loc`: shared `undefined_const` for [`RegOrAcc::Reg`] and
    /// shared `hole_const` for [`RegOrAcc::Acc`] (`ADR-04`, `#30`).
    pub fn frame_initial<A: IrArenas>(&mut self, loc: RegOrAcc, arenas: &mut A) -> ValueId {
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

    /// Mark `block` as sealed (all predecessors translated) and populate any
    /// incomplete [`Op::Phi`] nodes queued on `block`.
    pub fn seal_block<A: IrArenas>(&mut self, block: BlockId, arenas: &mut A) {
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

    /// Return `true` if `block` has been sealed.
    #[must_use]
    #[inline]
    pub fn is_sealed(&self, block: BlockId) -> bool {
        block
            .index()
            .checked_sub(self.block_base)
            .and_then(|rel| self.sealed.get(rel))
            .copied()
            .unwrap_or(false)
    }

    /// Seal any zero-predecessor lexical-dom catch handlers registered under
    /// `dom_block` whose predecessor edges (if any) have all been translated
    /// (`edge.from.index() <= dom_block.index()`).
    pub fn seal_lexical_dom_children<A: IrArenas>(&mut self, dom_block: BlockId, arenas: &mut A) {
        if let Some(lex_children) = self
            .lexical_dom_children_of(dom_block)
            .map(<[BlockId]>::to_vec)
        {
            for child_bb in lex_children {
                if !self.is_sealed(child_bb)
                    && arenas.blocks()[child_bb.index()]
                        .preds
                        .iter()
                        .all(|edge| edge.from.index() <= dom_block.index())
                {
                    self.seal_block(child_bb, arenas);
                }
            }
        }
    }

    /// After finishing translation of `ir_block` (corresponding to `raw_block`),
    /// seal every normal or exceptional successor in `block_map` whose
    /// predecessors and lexical-augmented dominator have all been translated
    /// (`BlockId <= ir_block`), plus any lexical-dom children of `ir_block`.
    pub fn seal_ready_successors<A: IrArenas>(
        &mut self,
        ir_block: BlockId,
        raw_block: &RawBlock,
        block_map: &[BlockId],
        arenas: &mut A,
    ) {
        for &succ_bi in raw_block.succs.iter().chain(raw_block.catch_succs.iter()) {
            let Some(&succ_bb) = block_map.get(succ_bi) else {
                continue;
            };
            if !self.is_sealed(succ_bb) {
                let lex_dom_done = self
                    .lexical_dom_pred(succ_bb)
                    .is_none_or(|dom_bb| dom_bb.index() <= ir_block.index());
                let all_preds_done = lex_dom_done
                    && arenas.blocks()[succ_bb.index()]
                        .preds
                        .iter()
                        .all(|edge| edge.from.index() <= ir_block.index());
                if all_preds_done {
                    self.seal_block(succ_bb, arenas);
                }
            }
        }
        self.seal_lexical_dom_children(ir_block, arenas);
    }

    /// Seal any remaining unsealed blocks in `block_map` in deterministic
    /// raw-block order (`N20`).
    pub fn seal_remaining_blocks<A: IrArenas>(&mut self, block_map: &[BlockId], arenas: &mut A) {
        for &bb in block_map {
            if !self.is_sealed(bb) {
                self.seal_block(bb, arenas);
            }
        }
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

    /// Fill phi operands by reading `loc` from each predecessor edge on the
    /// explicit SSA heap stack.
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
}
