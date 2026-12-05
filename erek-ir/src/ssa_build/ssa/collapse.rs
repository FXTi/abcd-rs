//! Braun et al. (*CC* 2013) Algorithm 3 iterative trivial-phi cascade
//! elimination and post-sweep operand / debug-table rewriting.

use std::collections::HashSet;

use crate::{BlockId, FunctionData, InstId, LocalScope, Op, ValueId};

use crate::ssa_build::arenas::IrArenas;
use crate::ssa_build::cfg::RegOrAcc;

use super::SsaBuilder;

impl SsaBuilder {
    /// Replace a post-SSA [`Op::Phi`] (`phi_inst -> phi_val` in `block`) whose
    /// incoming [`crate::EdgeKind::Exceptional`] edges were all pruned (`#100`),
    /// recording its alias and removing `phi_inst` from `block.insts`.
    pub fn replace_empty_phi<A: IrArenas>(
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

    /// Iteratively collapse `phi_val` and any cascading consumer [`Op::Phi`]s
    /// that become trivial (Braun et al. *CC* 2013 Algorithm 3, iterative
    /// union-find + phi-user worklist), removing dead [`Op::Phi`] instructions
    /// from `block.insts` immediately.
    pub(super) fn try_remove_trivial_phi<A: IrArenas>(
        &mut self,
        phi_val: ValueId,
        arenas: &mut A,
    ) -> ValueId {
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

    /// Re-run the iterative trivial-phi cascade over all surviving [`Op::Phi`]s
    /// in `fd` (catching phis reduced to trivial by edge pruning or dead-block
    /// sweeping), prune collapsed [`Op::Phi`] instructions from `block.insts`,
    /// and rewrite every SSA use across instructions
    /// ([`Op::for_each_operand_mut`]), catch handlers, and `fd.debug`.
    pub fn finalize_function_data<A: IrArenas>(&mut self, arenas: &mut A, fd: &mut FunctionData) {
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
}
