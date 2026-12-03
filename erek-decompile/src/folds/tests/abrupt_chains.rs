//! Unit tests for `unnest_deep_abrupt_else_chains` (`>= 16` abrupt `if/else` guard chains).

use super::*;

fn build_abrupt_chain(depth: usize, with_prefix_decl: bool) -> SNode {
    let mut cur = run(vec![Leaf::Raw(Stmt::Return(Some(num(0.0))))]);
    for i in (0..depth).rev() {
        let abrupt_leaf = match i % 4 {
            0 => Leaf::Raw(Stmt::Throw(num(i as f64))),
            1 => Leaf::Raw(Stmt::Return(Some(num(i as f64)))),
            2 => {
                let then_arm = vec![
                    SNode::Break { label: None },
                    SNode::Honest("after break".to_string()),
                ];
                let mut else_arm = Vec::new();
                if with_prefix_decl {
                    else_arm.push(run(vec![decl(
                        &format!("tmp_{i}"),
                        (i + 10) as u32,
                        num(i as f64),
                    )]));
                }
                else_arm.push(cur);
                cur = if_node(ident(&format!("c{i}")), then_arm, else_arm);
                continue;
            }
            _ => {
                let then_arm = vec![SNode::Continue { label: None }];
                let mut else_arm = Vec::new();
                if with_prefix_decl {
                    else_arm.push(run(vec![decl(
                        &format!("tmp_{i}"),
                        (i + 10) as u32,
                        num(i as f64),
                    )]));
                }
                else_arm.push(cur);
                cur = if_node(ident(&format!("c{i}")), then_arm, else_arm);
                continue;
            }
        };
        let then_arm = vec![
            run(vec![
                abrupt_leaf,
                Leaf::Raw(Stmt::Unreachable),
                elided("guard"),
            ]),
            SNode::Honest("trailing note".to_string()),
        ];
        let mut else_arm = Vec::new();
        if with_prefix_decl {
            else_arm.push(run(vec![decl(
                &format!("tmp_{i}"),
                (i + 10) as u32,
                num(i as f64),
            )]));
        }
        else_arm.push(cur);
        else_arm.push(SNode::Honest(format!("else-tail-{i}")));
        cur = if_node(ident(&format!("c{i}")), then_arm, else_arm);
    }
    cur
}

fn max_else_nesting(root: &[SNode]) -> usize {
    let mut best = 0usize;
    let mut stack: Vec<(&[SNode], usize)> = vec![(root, 0)];
    while let Some((seq, depth)) = stack.pop() {
        best = best.max(depth);
        for n in seq {
            if let SNode::If {
                then, otherwise, ..
            } = n
            {
                stack.push((then, depth));
                if !otherwise.is_empty() {
                    stack.push((otherwise, depth + 1));
                }
            }
        }
    }
    best
}

#[test]
fn short_abrupt_else_chains_below_threshold_stay_intact() {
    let original = vec![build_abrupt_chain(15, false)];
    let mut body = original.clone();
    unnest_deep_abrupt_else_chains(&mut body);
    assert_eq!(body, original);
    assert_eq!(max_else_nesting(&body), 15);
}

#[test]
fn deep_abrupt_else_chains_flatten_across_all_abrupt_forms_and_prefix_stmts() {
    let mut body = vec![build_abrupt_chain(24, true)];
    unnest_deep_abrupt_else_chains(&mut body);
    assert_eq!(
        max_else_nesting(&body),
        0,
        "all 24 abrupt else arms must flatten: {body:?}"
    );
    let if_count = body
        .iter()
        .filter(|n| {
            matches!(
                n,
                SNode::If { otherwise, .. } if otherwise.is_empty()
            )
        })
        .count();
    assert_eq!(if_count, 24);
}

#[test]
fn declaration_collision_and_used_after_preserve_scope_boundary_safely() {
    // Build a 36-deep chain where step 18's `otherwise` declares `let clash = 1;`
    // colliding with `let clash = 0;` already in the enclosing sequence, AND
    // check that steps 18..36 still flatten cleanly inside that single kept `else`!
    let mut inner = build_abrupt_chain(18, false);
    for i in (0..18).rev() {
        let mut else_arm = Vec::new();
        if i == 17 {
            else_arm.push(run(vec![Leaf::Decl {
                name: "clash".to_string(),
                mutable: true,
                value: Some(num(1.0)),
            }]));
        }
        else_arm.push(inner);
        inner = if_node(
            ident(&format!("outer_{i}")),
            vec![run(vec![Leaf::Raw(Stmt::Throw(num(i as f64)))])],
            else_arm,
        );
    }

    let mut body = vec![
        run(vec![Leaf::Decl {
            name: "clash".to_string(),
            mutable: true,
            value: Some(num(0.0)),
        }]),
        inner,
    ];
    unnest_deep_abrupt_else_chains(&mut body);
    // Exactly 1 `else` boundary remains (around the colliding `let clash = 1;`),
    // while both the outer 17 guards and the inner 18 guards flatten completely!
    assert_eq!(max_else_nesting(&body), 1, "{body:?}");

    // Also verify `used_after`: a trailing sibling reading `shadowed` prevents
    // hoisting `const { a: shadowed, ...rest } = obj` into the enclosing scope.
    let mut tail_chain = run(vec![Leaf::Raw(Stmt::Return(None))]);
    for i in (0..16).rev() {
        let mut else_arm = Vec::new();
        if i == 0 {
            else_arm.push(run(vec![Leaf::Destructure {
                obj: ident("src"),
                keys: vec![("a".to_string(), "shadowed".to_string())],
                rest: "rest_bind".to_string(),
            }]));
        }
        else_arm.push(tail_chain);
        tail_chain = if_node(
            ident(&format!("g_{i}")),
            vec![SNode::Break { label: None }],
            else_arm,
        );
    }
    let mut seq = vec![tail_chain, run(vec![expr_stmt(ident("shadowed"))])];
    unnest_deep_abrupt_else_chains(&mut seq);
    // Outer `If` keeps its `else` boundary so `shadowed` does not leak onto the
    // trailing `shadowed;` expression statement; inner 15 steps (< 16) stay intact.
    assert!(matches!(
        &seq[0],
        SNode::If { otherwise, .. } if !otherwise.is_empty()
    ));
}
