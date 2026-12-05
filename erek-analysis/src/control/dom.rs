//! Dominators and post-dominators re-exported directly from [`erek_ir::dom`]
//! (`D1`, `#94`, `#125`).

pub use erek_ir::dom::{Dominators, PostDominators};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::*;
    use erek_ir::{EdgeKind, Op};

    /// Loop: entry → header ↔ body, header → exit. Verifies `Dominators`,
    /// `back_edges`, `natural_loop`, and `reachable_blocks` through
    /// `erek_analysis::control` re-exports.
    #[test]
    fn loop_idoms_and_back_edge() {
        let mut m = mk_module();
        let f = add_func(&mut m);
        let entry = entry_of(&m, f);
        let header = add_block(&mut m, f);
        let body = add_block(&mut m, f);
        let exit = add_block(&mut m, f);

        emit_void(&mut m, entry, Op::Branch { dest: header });
        let c1 = load_number(&mut m, header, 1.0);
        emit_void(
            &mut m,
            header,
            Op::CondBranch {
                cond: c1,
                true_dest: body,
                false_dest: exit,
            },
        );
        emit_void(&mut m, body, Op::Branch { dest: header });
        emit_void(&mut m, exit, Op::Return { value: None });
        link(&mut m, entry, header);
        link(&mut m, header, body);
        link(&mut m, header, exit);
        link(&mut m, body, header);

        let reachable =
            crate::control::reachable_blocks(&m, f, &|b| crate::control::block_succs(&m, b));
        assert_eq!(reachable, vec![entry, header, body, exit]);

        let dom = Dominators::normal(&m, f);
        assert_eq!(dom.idom(header), Some(entry));
        assert_eq!(dom.idom(body), Some(header));
        assert_eq!(dom.idom(exit), Some(header));

        let edges =
            crate::control::back_edges(&m, f, &dom, &|b| crate::control::block_succs(&m, b));
        assert_eq!(edges, vec![(body, header)]);

        let natural = crate::control::natural_loop(header, body, &|b| {
            m.block(b)
                .map(|bb| {
                    bb.preds
                        .iter()
                        .filter(|e| e.kind == EdgeKind::Normal)
                        .map(|e| e.from)
                        .collect()
                })
                .unwrap_or_default()
        });
        let mut expected = vec![header, body];
        expected.sort();
        assert_eq!(natural, expected);

        let post = PostDominators::normal(&m, f);
        assert!(post.reaches_exit(header));
        assert_eq!(post.ipostdom(header), Some(exit));
    }
}
