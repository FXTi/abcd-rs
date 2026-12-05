//! Per-function use-def chains in deterministic program order (`N20`).
//!
//! Definitions are already free in the IR ([`crate::Value::def`]); what an
//! analysis or pass repeatedly pays for is the reverse map. [`UseDefChains`]
//! builds the use lists of one function in deterministic order (block order,
//! then instruction order, then operand order).

use crate::collections::DetHashMap;
use crate::function::{Edge, ValueDef};
use crate::id::{FuncId, InstId, ValueId};
use crate::module::Module;
use crate::op::{Arity, Op};

/// Per-function use-def chains.
#[derive(Clone, Debug)]
pub struct UseDefChains {
    /// The function these chains describe.
    pub func: FuncId,
    /// Value → using instructions, in deterministic program order
    /// (function block order, instruction order, operand order).
    uses: DetHashMap<ValueId, Vec<InstId>>,
    /// Value → phi instructions using it with the incoming edge each use
    /// arrives on (phi uses are edge uses — `design/ir.md`).
    phi_uses: DetHashMap<ValueId, Vec<(InstId, Edge)>>,
}

impl UseDefChains {
    /// Build the chains of `func` (empty for an unknown/bodyless one).
    #[must_use]
    pub fn build(module: &Module, func: FuncId) -> Self {
        let mut chains = UseDefChains {
            func,
            uses: DetHashMap::default(),
            phi_uses: DetHashMap::default(),
        };
        let Some(f) = module.func(func) else {
            return chains;
        };
        for &b in &f.blocks {
            let Some(block) = module.block(b) else {
                continue;
            };
            for &iid in &block.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                if let Op::Phi { entries } = &inst.op {
                    for (edge, v) in entries {
                        chains.phi_uses.entry(*v).or_default().push((iid, *edge));
                    }
                    // Phi entries also appear in `for_each_operand`; skip the
                    // plain use list for phis so each use is reported once
                    // (with its edge, which is the semantically meaningful
                    // form).
                    continue;
                }
                inst.op.for_each_operand(|v| {
                    chains.uses.entry(v).or_default().push(iid);
                });
            }
        }
        chains
    }

    /// The definition of `value` (straight from the IR arena).
    #[must_use]
    pub fn def_of(module: &Module, value: ValueId) -> Option<ValueDef> {
        module.value(value).map(|v| v.def)
    }

    /// The instructions using `value` (phi uses excluded — see
    /// [`UseDefChains::phi_users`]; phis are edge uses and are reported
    /// with their incoming edge instead).
    #[must_use]
    pub fn users_of(&self, value: ValueId) -> &[InstId] {
        self.uses.get(&value).map(Vec::as_slice).unwrap_or(&[])
    }

    /// Alias for [`Self::users_of`]: non-phi instructions directly using `val`.
    #[must_use]
    #[inline]
    pub fn uses_of(&self, val: ValueId) -> &[InstId] {
        self.users_of(val)
    }

    /// The phi uses of `value`: `(phi instruction, incoming edge)` pairs.
    #[must_use]
    pub fn phi_users(&self, value: ValueId) -> &[(InstId, Edge)] {
        self.phi_uses.get(&value).map(Vec::as_slice).unwrap_or(&[])
    }

    /// All instructions using `value` (plain + phi), phi entries last in
    /// `(inst)` form. Convenience for clients that do not care about the
    /// edge provenance.
    #[must_use]
    pub fn all_users(&self, value: ValueId) -> Vec<InstId> {
        let mut all = self.users_of(value).to_vec();
        all.extend(self.phi_users(value).iter().map(|(i, _)| *i));
        all
    }

    /// Total number of operand uses of `val` across both non-phi instructions
    /// and [`Op::Phi`] incoming edges (`O(1)`, zero allocation).
    #[must_use]
    #[inline]
    pub fn use_count(&self, val: ValueId) -> usize {
        self.users_of(val).len() + self.phi_users(val).len()
    }

    /// Return `true` iff `val` has at least one plain or phi operand use.
    #[must_use]
    #[inline]
    pub fn has_uses(&self, val: ValueId) -> bool {
        self.use_count(val) > 0
    }

    /// All values used by `inst` (the op's operand list).
    #[must_use]
    pub fn used_by(module: &Module, inst: InstId) -> Vec<ValueId> {
        let Some(i) = module.inst(inst) else {
            return Vec::new();
        };
        let mut out = match i.op.arity() {
            Arity::Exact(n) => Vec::with_capacity(n),
            Arity::Variadic => Vec::new(),
        };
        i.op.for_each_operand(|v| out.push(v));
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::consts::Const;
    use crate::function::{Block, EdgeKind, FunctionData, Inst, Value};
    use crate::id::{BlockId, ClassId};
    use crate::module::{ClassData, FunctionKind};
    use crate::op::BinOp;
    use crate::ty::Ty;

    fn mk_module() -> (Module, FuncId, BlockId) {
        let mut m = Module::new();
        let desc = m.sym.intern("LMain;");
        m.classes.push(ClassData::new(desc, desc));
        let f = FuncId::new(0);
        let b0 = BlockId::new(0);
        m.blocks.push(Block::default());
        let mut fd = FunctionData::new(ClassId::new(0), desc, FunctionKind::Function);
        fd.blocks.push(b0);
        m.functions.push(fd);
        m.classes[0].methods.push(f);
        (m, f, b0)
    }

    fn emit_val(m: &mut Module, b: BlockId, op: Op) -> ValueId {
        let iid = InstId::new(m.insts.len() as u32);
        let vid = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::Inst(iid),
            ty: Ty::Any,
        });
        m.insts.push(Inst {
            op,
            result: Some(vid),
            block: b,
            loc: None,
        });
        m.blocks[b.index()].insts.push(iid);
        vid
    }

    fn emit_void(m: &mut Module, b: BlockId, op: Op) -> InstId {
        let iid = InstId::new(m.insts.len() as u32);
        m.insts.push(Inst {
            op,
            result: None,
            block: b,
            loc: None,
        });
        m.blocks[b.index()].insts.push(iid);
        iid
    }

    #[test]
    fn uses_defs_phi_edges_and_counts() {
        let (mut m, f, entry) = mk_module();
        let p = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::Param(0),
            ty: Ty::Any,
        });
        m.functions[f.index()].params.push(p);

        let t = BlockId::new(m.blocks.len() as u32);
        m.blocks.push(Block::default());
        let join = BlockId::new(m.blocks.len() as u32);
        m.blocks.push(Block::default());
        m.functions[f.index()].blocks.extend([t, join]);

        let a = emit_val(
            &mut m,
            entry,
            Op::BinaryOp {
                op: BinOp::Add,
                lhs: p,
                rhs: p,
            },
        );
        emit_void(
            &mut m,
            entry,
            Op::CondBranch {
                cond: a,
                true_dest: t,
                false_dest: join,
            },
        );
        let c1 = m.consts.intern(Const::Int32(1));
        let x = emit_val(&mut m, t, Op::LoadConst(c1));
        emit_void(&mut m, t, Op::Branch { dest: join });

        m.blocks[t.index()].preds.push(Edge {
            from: entry,
            kind: EdgeKind::Normal,
        });
        m.blocks[join.index()].preds.extend([
            Edge {
                from: entry,
                kind: EdgeKind::Normal,
            },
            Edge {
                from: t,
                kind: EdgeKind::Normal,
            },
        ]);

        let phi = emit_val(
            &mut m,
            join,
            Op::Phi {
                entries: vec![
                    (
                        Edge {
                            from: entry,
                            kind: EdgeKind::Normal,
                        },
                        a,
                    ),
                    (
                        Edge {
                            from: t,
                            kind: EdgeKind::Normal,
                        },
                        x,
                    ),
                ],
            },
        );
        let ret_iid = emit_void(&mut m, join, Op::Return { value: Some(phi) });

        let chains = UseDefChains::build(&m, f);
        assert_eq!(chains.users_of(p).len(), 2);
        assert_eq!(chains.uses_of(p).len(), 2);
        assert_eq!(chains.use_count(p), 2);
        assert!(chains.has_uses(p));
        assert_eq!(UseDefChains::def_of(&m, p), Some(ValueDef::Param(0)));

        assert_eq!(chains.users_of(x).len(), 0);
        assert_eq!(chains.phi_users(x).len(), 1);
        assert_eq!(chains.phi_users(x)[0].1.from, t);
        assert_eq!(chains.all_users(x).len(), 1);
        assert_eq!(chains.use_count(x), 1);
        assert!(chains.has_uses(x));

        assert_eq!(UseDefChains::used_by(&m, ret_iid), vec![phi]);
        assert!(!chains.has_uses(ValueId::new(999)));
    }
}
