//! Per-function use-def chains in deterministic program order re-exported
//! directly from [`erek_ir::usedef`] (`N20`, `#125`).

pub use erek_ir::UseDefChains;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::*;
    use erek_ir::{EdgeKind, Op, ValueDef};

    #[test]
    fn uses_and_defs() {
        let mut m = mk_module();
        let f = add_func(&mut m);
        let entry = entry_of(&m, f);
        let p = add_param(&mut m, f, 1);
        let a = add(&mut m, entry, p, p);
        let sum = add(&mut m, entry, a, a);
        emit_void(&mut m, entry, Op::Return { value: Some(sum) });

        let chains = UseDefChains::build(&m, f);
        assert_eq!(chains.users_of(p).len(), 2);
        assert_eq!(chains.users_of(a).len(), 2);
        assert_eq!(chains.users_of(sum).len(), 1);
        assert_eq!(UseDefChains::def_of(&m, p), Some(ValueDef::Param(1)));
    }

    #[test]
    fn phi_uses_carry_their_edge() {
        let mut m = mk_module();
        let f = add_func(&mut m);
        let entry = entry_of(&m, f);
        let t = add_block(&mut m, f);
        let e = add_block(&mut m, f);
        let join = add_block(&mut m, f);

        let cond = load_number(&mut m, entry, 1.0);
        emit_void(
            &mut m,
            entry,
            Op::CondBranch {
                cond,
                true_dest: t,
                false_dest: e,
            },
        );
        let x = load_number(&mut m, t, 2.0);
        emit_void(&mut m, t, Op::Branch { dest: join });
        let y = load_number(&mut m, e, 3.0);
        emit_void(&mut m, e, Op::Branch { dest: join });
        link(&mut m, entry, t);
        link(&mut m, entry, e);
        link(&mut m, t, join);
        link(&mut m, e, join);

        let phi = emit(
            &mut m,
            join,
            Op::Phi {
                entries: vec![
                    (
                        erek_ir::Edge {
                            from: t,
                            kind: EdgeKind::Normal,
                        },
                        x,
                    ),
                    (
                        erek_ir::Edge {
                            from: e,
                            kind: EdgeKind::Normal,
                        },
                        y,
                    ),
                ],
            },
        );
        emit_void(&mut m, join, Op::Return { value: Some(phi) });

        let chains = UseDefChains::build(&m, f);
        assert_eq!(chains.users_of(x).len(), 0, "phi uses are edge uses");
        let phi_uses = chains.phi_users(x);
        assert_eq!(phi_uses.len(), 1);
        assert_eq!(phi_uses[0].1.from, t);
        assert_eq!(chains.all_users(x).len(), 1);
    }
}
