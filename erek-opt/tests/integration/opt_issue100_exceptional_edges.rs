//! Issue `#100(a)` optimizer regression suite:
//!
//! 1. `Sccp` + `CfgSimplify` folding a conditional/arithmetic throw into a
//!    non-throwing constant prunes stale `EdgeKind::Exceptional` edges,
//!    collapses reduced catch-header & downstream `Op::Phi`s, and sweeps
//!    dead catch handlers + empty `TryRegion`s.
//! 2. `Sccp` + `CfgSimplify` on a `TryRegion` whose last throw folded away
//!    while `handler` remains `Normal`-reachable AND uses `catch.exception`
//!    retains `Catch` + `TryRegion` (with `0` `Exceptional` edges) and
//!    passes `erek_ir::verify_module` (`ForeignValue`-free).
//! 3. `CfgSimplify` on `[non_throwing_a1 -> non_throwing_a2 -> throwing_b]`
//!    inside one `TryRegion` merges `a1 + a2` while refusing to merge
//!    non-throwing `a1` with throwing `b`, preserves lexical `TryRegion.protected`
//!    (`X5`), isolates `Normal` vs `Exceptional` handler phi keys, and never
//!    re-inserts pruned `Exceptional` edges on `rebuild_predecessors`.
//! 4. `Inline` of a pure non-throwing callee (and a mixed pure/throwing
//!    multi-block callee) into a `try`-protected call site prunes non-throwing
//!    `Exceptional` edges while extending `TryRegion.protected` (`X5`), passing
//!    `erek_ir::verify_module` both right after `inline_module` and after
//!    `optimize_module`.

use crate::common::V2Builder;
use erek_ir::{
    BinOp, BlockId, CallKind, CmpOp, Const, DynPrim, Edge, EdgeKind, EnvBase, FuncId, FunctionKind,
    Modifiers, Module, Op, Ty, UnOp, ValueDef, verify_module,
};
use erek_opt::dce::{Adce, CfgSimplify};
use erek_opt::inline::{InlinePolicy, inline_module};
use erek_opt::sccp::Sccp;
use erek_opt::{FuncPass, optimize_module};

fn verify_ok(module: &Module) {
    let report = verify_module(module);
    assert!(
        report.is_ok(),
        "module failed verification: {:?}",
        report.errors
    );
}

fn create_static_fn(module: &mut Module, name: &str) -> FuncId {
    let f = V2Builder::create_function(module, name, FunctionKind::Function);
    module.functions[f.index()].modifiers = Modifiers::STATIC;
    f
}

/// 1a. `Sccp` + `CfgSimplify` folding both a conditional throw branch and an
///     untyped-phi arithmetic coercion throw into constants prunes all
///     `EdgeKind::Exceptional` edges, collapses downstream join `Op::Phi`s,
///     and sweeps the dead catch handler and `TryRegion`.
#[test]
fn sccp_and_cfg_simplify_fold_throws_prune_exc_edges_and_sweep_dead_handler() {
    let mut module = Module::new();
    let func = create_static_fn(&mut module, "fold_all_throws");
    let (try_arith, dead_throw, handler, join, join_phi_iid);
    {
        let mut b = V2Builder::new(&mut module, func);
        let entry = b.entry();
        try_arith = b.create_block();
        dead_throw = b.create_block();
        let norm_ok = b.create_block();
        handler = b.create_block();
        join = b.create_block();

        b.add_predecessor(try_arith, entry);
        b.add_predecessor(dead_throw, try_arith);
        b.add_predecessor(norm_ok, try_arith);
        b.add_predecessor(join, norm_ok);
        b.add_predecessor(join, handler);

        let v_ten = b.emit_number(10.0);
        let v_twenty = b.emit_number(20.0);
        let v_err = b.emit_number(999.0);
        b.emit_void(Op::Branch { dest: try_arith });

        // `try_arith`: `x` is a 1-entry `Op::Phi` (`Ty::Any`), so `x + 20.0` has
        // `may_throw == true` pre-SCCP, and folds to `LoadConst(30.0)` in SCCP!
        b.set_insert_block(try_arith);
        let x = b.emit_val(Op::Phi {
            entries: vec![(
                Edge {
                    from: entry,
                    kind: EdgeKind::Normal,
                },
                v_ten,
            )],
        });
        let sum = b.emit_val(Op::BinaryOp {
            op: BinOp::Add,
            lhs: v_twenty,
            rhs: x,
        });
        let is_bad = b.emit_val(Op::Compare {
            op: CmpOp::StrictEq,
            lhs: v_ten,
            rhs: v_twenty,
        });
        b.emit_void(Op::CondBranch {
            cond: is_bad,
            true_dest: dead_throw,
            false_dest: norm_ok,
        });

        // `dead_throw`: untaken conditional `Throw` inside the same `TryRegion`.
        b.set_insert_block(dead_throw);
        b.emit_void(Op::Throw { value: v_err });
        b.emit_void(Op::Unreachable);

        b.set_insert_block(norm_ok);
        b.emit_void(Op::Branch { dest: join });

        b.set_insert_block(handler);
        let hphi = b.emit_val(Op::Phi {
            entries: vec![
                (
                    Edge {
                        from: try_arith,
                        kind: EdgeKind::Exceptional,
                    },
                    v_ten,
                ),
                (
                    Edge {
                        from: dead_throw,
                        kind: EdgeKind::Exceptional,
                    },
                    v_twenty,
                ),
            ],
        });
        b.emit_void(Op::Branch { dest: join });

        b.set_insert_block(join);
        let (jp_id, jp_val) = b.emit(Op::Phi {
            entries: vec![
                (
                    Edge {
                        from: norm_ok,
                        kind: EdgeKind::Normal,
                    },
                    sum,
                ),
                (
                    Edge {
                        from: handler,
                        kind: EdgeKind::Normal,
                    },
                    hphi,
                ),
            ],
        });
        join_phi_iid = jp_id;
        b.emit_void(Op::Return { value: jp_val });

        b.add_try(vec![try_arith, dead_throw, norm_ok], handler);
        // `norm_ok` is already non-throwing (`Branch`), so strip its initial
        // exceptional edge to start from exact `#100(a)` verified IR.
        b.module.blocks[handler.index()]
            .preds
            .retain(|e| e.from != norm_ok);
    }
    verify_ok(&module);

    assert!(Sccp.run(&mut module, func));
    verify_ok(&module);

    assert!(CfgSimplify.run(&mut module, func));
    verify_ok(&module);

    let fdata = module.func(func).unwrap();
    assert!(
        !fdata.blocks.contains(&dead_throw),
        "untaken throw block must be swept: {:?}",
        fdata.blocks
    );
    assert!(
        !fdata.blocks.contains(&handler),
        "catch handler must be swept once all protected blocks become non-throwing: {:?}",
        fdata.blocks
    );
    assert!(
        fdata.try_regions.is_empty(),
        "dead TryRegion must be pruned once handler is unreachable: {:?}",
        fdata.try_regions
    );
    for &bb in &fdata.blocks {
        assert!(
            module.blocks[bb.index()]
                .preds
                .iter()
                .all(|e| e.kind != EdgeKind::Exceptional),
            "zero Exceptional edges may remain in {bb}"
        );
        assert!(
            module.blocks[bb.index()]
                .insts
                .iter()
                .all(|&iid| !module.insts[iid.index()].op.is_phi()),
            "collapsed join/entry phis must be eliminated in {bb}"
        );
    }
    let ret_val = fdata
        .blocks
        .iter()
        .flat_map(|&bb| module.blocks[bb.index()].insts.iter().copied())
        .find_map(|iid| match module.insts[iid.index()].op {
            Op::Return { value } => value,
            _ => None,
        })
        .expect("Return instruction must survive");
    let ValueDef::Inst(def_iid) = module.values[ret_val.index()].def else {
        panic!("folded return value must be defined by LoadConst");
    };
    assert!(
        matches!(module.insts[def_iid.index()].op, Op::LoadConst(cid) if module.consts.get(cid) == Some(&Const::number(30.0))),
        "folded return value must equal 30.0"
    );
    let _ = (join, join_phi_iid);
}

/// 1b. When one of two throwing blocks in a `TryRegion` folds to pure while the
///     second still throws, `CfgSimplify` prunes the folded block's
///     `Exceptional` edge, collapses the catch `Op::Phi` (and transitive
///     downstream `Op::Phi`) to a single value, and keeps both blocks in
///     `TryRegion.protected` (`X5`).
#[test]
fn sccp_and_cfg_simplify_partial_throw_fold_collapses_catch_phi_and_keeps_protected() {
    let mut module = Module::new();
    let func = create_static_fn(&mut module, "partial_fold");
    let (p_folded, p_live_throw, handler, hphi_iid);
    {
        let mut b = V2Builder::new(&mut module, func);
        let entry = b.entry();
        let cond = b.create_param();
        p_folded = b.create_block();
        p_live_throw = b.create_block();
        let exit = b.create_block();
        handler = b.create_block();

        b.add_predecessor(p_folded, entry);
        b.add_predecessor(p_live_throw, entry);
        b.add_predecessor(exit, p_folded);
        b.add_predecessor(exit, p_live_throw);
        b.add_predecessor(exit, handler);

        let v_a = b.emit_number(11.0);
        let v_b = b.emit_number(22.0);
        b.emit_void(Op::CondBranch {
            cond,
            true_dest: p_folded,
            false_dest: p_live_throw,
        });

        b.set_insert_block(p_folded);
        let x = b.emit_val(Op::Phi {
            entries: vec![(
                Edge {
                    from: entry,
                    kind: EdgeKind::Normal,
                },
                v_a,
            )],
        });
        let folded_sum = b.emit_val(Op::BinaryOp {
            op: BinOp::Add,
            lhs: v_b,
            rhs: x,
        });
        b.emit_void(Op::Branch { dest: exit });

        b.set_insert_block(p_live_throw);
        let g = b.sym("stillThrows");
        let live_v = b.emit_val(Op::TryGetGlobal {
            name: g,
            default: None,
        });
        b.emit_void(Op::Branch { dest: exit });

        b.set_insert_block(handler);
        let (hid, hval) = b.emit(Op::Phi {
            entries: vec![
                (
                    Edge {
                        from: p_folded,
                        kind: EdgeKind::Exceptional,
                    },
                    v_a,
                ),
                (
                    Edge {
                        from: p_live_throw,
                        kind: EdgeKind::Exceptional,
                    },
                    v_b,
                ),
            ],
        });
        hphi_iid = hid;
        b.emit_void(Op::Branch { dest: exit });

        b.set_insert_block(exit);
        let out_phi = b.emit_val(Op::Phi {
            entries: vec![
                (
                    Edge {
                        from: p_folded,
                        kind: EdgeKind::Normal,
                    },
                    folded_sum,
                ),
                (
                    Edge {
                        from: p_live_throw,
                        kind: EdgeKind::Normal,
                    },
                    live_v,
                ),
                (
                    Edge {
                        from: handler,
                        kind: EdgeKind::Normal,
                    },
                    hval.unwrap(),
                ),
            ],
        });
        b.emit_void(Op::Return {
            value: Some(out_phi),
        });

        b.add_try(vec![p_folded, p_live_throw], handler);
    }
    verify_ok(&module);

    assert!(Sccp.run(&mut module, func));
    assert!(CfgSimplify.run(&mut module, func));
    verify_ok(&module);

    let fdata = module.func(func).unwrap();
    assert_eq!(fdata.try_regions.len(), 1);
    // X5: non-throwing `p_folded` MUST remain in `TryRegion.protected`!
    assert!(fdata.try_regions[0].protected.contains(&p_folded));
    assert!(fdata.try_regions[0].protected.contains(&p_live_throw));
    assert_eq!(
        module.blocks[handler.index()].preds,
        vec![Edge {
            from: p_live_throw,
            kind: EdgeKind::Exceptional
        }],
        "only the still-throwing block keeps an Exceptional edge"
    );
    assert!(
        !module.blocks[handler.index()].insts.contains(&hphi_iid),
        "1-arm catch Op::Phi must be collapsed and removed from handler"
    );
}

/// 2. `Sccp` + `CfgSimplify` on a `TryRegion` whose last throw folded away
///    while `handler` remains `Normal`-reachable AND uses `catch.exception`
///    retains `Catch` + `TryRegion` (with `0` `Exceptional` edges) and passes
///    `verify_module` (`ForeignValue`-free). Also covers the case where all
///    `protected` blocks were unreachable and swept while `handler` stayed
///    `Normal`-reachable and used `catch.exception`.
#[test]
fn normal_reachable_handler_using_exception_param_retains_try_region_and_verifies() {
    let mut module = Module::new();
    let func = create_static_fn(&mut module, "normal_handler_uses_exc");
    let (try_bb, handler, exc_val);
    {
        let mut b = V2Builder::new(&mut module, func);
        let entry = b.entry();
        let cond = b.create_param();
        try_bb = b.create_block();
        handler = b.create_block();

        b.add_predecessor(try_bb, entry);
        b.add_predecessor(handler, entry);

        let v5 = b.emit_number(5.0);
        let v9 = b.emit_number(9.0);
        b.emit_void(Op::CondBranch {
            cond,
            true_dest: try_bb,
            false_dest: handler,
        });

        b.set_insert_block(try_bb);
        let x = b.emit_val(Op::Phi {
            entries: vec![(
                Edge {
                    from: entry,
                    kind: EdgeKind::Normal,
                },
                v5,
            )],
        });
        let sum = b.emit_val(Op::BinaryOp {
            op: BinOp::Add,
            lhs: v5,
            rhs: x,
        });
        b.emit_void(Op::Return { value: Some(sum) });

        exc_val = b.add_try(vec![try_bb], handler);
        b.set_insert_block(handler);
        let hphi = b.emit_val(Op::Phi {
            entries: vec![
                (
                    Edge {
                        from: entry,
                        kind: EdgeKind::Normal,
                    },
                    v5,
                ),
                (
                    Edge {
                        from: try_bb,
                        kind: EdgeKind::Exceptional,
                    },
                    v9,
                ),
            ],
        });
        let cmp = b.emit_val(Op::Compare {
            op: CmpOp::StrictEq,
            lhs: exc_val,
            rhs: hphi,
        });
        b.emit_void(Op::Return { value: Some(cmp) });
    }
    verify_ok(&module);

    assert!(Sccp.run(&mut module, func));
    assert!(CfgSimplify.run(&mut module, func));
    verify_ok(&module);

    let fdata = module.func(func).unwrap();
    assert_eq!(fdata.try_regions.len(), 1, "TryRegion must be retained");
    assert_eq!(fdata.try_regions[0].protected, vec![try_bb]);
    assert_eq!(fdata.try_regions[0].catches.len(), 1);
    assert_eq!(fdata.try_regions[0].catches[0].handler, handler);
    assert_eq!(fdata.try_regions[0].catches[0].exception, exc_val);
    assert_eq!(
        module.blocks[handler.index()].preds,
        vec![Edge {
            from: entry_of(&module, func),
            kind: EdgeKind::Normal,
        }],
        "Exceptional edge must be pruned while Normal edge survives"
    );

    // Full pipeline also keeps `Catch` + `TryRegion` intact and verifier-clean.
    optimize_module(&mut module);
    verify_ok(&module);
    assert_eq!(module.func(func).unwrap().try_regions.len(), 1);

    // Companion case: all `protected` blocks are dead/unreachable, while
    // `handler` is `Normal`-reachable from `entry` and uses `catch.exception`.
    let mut m2 = Module::new();
    let f2 = create_static_fn(&mut m2, "dead_protected_live_normal_handler");
    {
        let mut b = V2Builder::new(&mut m2, f2);
        let entry = b.entry();
        let dead_try = b.create_block();
        let h2 = b.create_block();

        b.add_predecessor(h2, entry);
        b.emit_void(Op::Branch { dest: h2 });

        b.set_insert_block(dead_try);
        let g = b.sym("deadThrow");
        let _ = b.emit_val(Op::TryGetGlobal {
            name: g,
            default: None,
        });
        b.emit_void(Op::Return { value: None });

        let exc2 = b.add_try(vec![dead_try], h2);
        b.set_insert_block(h2);
        b.emit_void(Op::Return { value: Some(exc2) });
    }
    verify_ok(&m2);
    optimize_module(&mut m2);
    verify_ok(&m2);
}

fn entry_of(module: &Module, func: FuncId) -> BlockId {
    module.func(func).unwrap().blocks[0]
}

/// 3. `CfgSimplify` on `[non_throwing_a1 -> non_throwing_a2 -> throwing_b]`
///    inside one `TryRegion`:
///    - merges `a1` + `a2` (both non-throwing) while refusing to merge
///      non-throwing `a1` with throwing `b`;
///    - keeps both `a1` and `b` in `TryRegion.protected` (`X5`);
///    - never re-inserts `Exceptional(a1)` on `rebuild_predecessors` or
///      corrupts `handler`'s `Op::Phi`;
///    - isolates `EdgeKind::Normal` from `EdgeKind::Exceptional` in
///      `contract_chains_once`'s `handler_phi_vals` lookup.
#[test]
fn cfg_simplify_merges_same_throw_status_only_and_preserves_protected_region() {
    let mut module = Module::new();
    let func = create_static_fn(&mut module, "mixed_try_chain");
    let (a1, a2, b_throw, handler, hphi_iid);
    {
        let mut b = V2Builder::new(&mut module, func);
        let entry = b.entry();
        a1 = b.create_block();
        a2 = b.create_block();
        b_throw = b.create_block();
        handler = b.create_block();

        b.add_predecessor(a1, entry);
        b.add_predecessor(a2, a1);
        b.add_predecessor(b_throw, a2);

        let c1 = b.emit_number(1.0);
        let c2 = b.emit_number(2.0);
        b.emit_void(Op::Branch { dest: a1 });

        b.set_insert_block(a1);
        let x1 = b.emit_val(Op::Compare {
            op: CmpOp::StrictEq,
            lhs: c1,
            rhs: c2,
        });
        b.emit_void(Op::Branch { dest: a2 });

        b.set_insert_block(a2);
        let x2 = b.emit_val(Op::Compare {
            op: CmpOp::StrictNotEq,
            lhs: x1,
            rhs: c1,
        });
        b.emit_void(Op::Branch { dest: b_throw });

        b.set_insert_block(b_throw);
        let g = b.sym("throwsHere");
        let gv = b.emit_val(Op::TryGetGlobal {
            name: g,
            default: None,
        });
        let ok = b.emit_val(Op::Compare {
            op: CmpOp::StrictEq,
            lhs: gv,
            rhs: x2,
        });
        b.emit_void(Op::Return { value: Some(ok) });

        let _exc = b.add_try(vec![a1, a2, b_throw], handler);
        // Strip non-throwing `a1` and `a2` exceptional preds so input is
        // already `#100(a)` normalized with only `Exceptional(b_throw)`.
        b.module.blocks[handler.index()]
            .preds
            .retain(|e| e.from == b_throw);

        b.set_insert_block(handler);
        let (hid, hval) = b.emit(Op::Phi {
            entries: vec![(
                Edge {
                    from: b_throw,
                    kind: EdgeKind::Exceptional,
                },
                c1,
            )],
        });
        hphi_iid = hid;
        b.emit_void(Op::Return { value: hval });
    }
    verify_ok(&module);

    assert!(CfgSimplify.run(&mut module, func));
    verify_ok(&module);

    let fdata = module.func(func).unwrap();
    assert!(
        fdata.blocks.contains(&a1) && !fdata.blocks.contains(&a2),
        "two non-throwing protected blocks must merge into a1: {:?}",
        fdata.blocks
    );
    assert!(
        fdata.blocks.contains(&b_throw),
        "non-throwing a1 must NOT merge with throwing b_throw: {:?}",
        fdata.blocks
    );
    assert_eq!(
        fdata.try_regions[0].protected,
        vec![a1, b_throw],
        "X5: non-throwing a1 and throwing b_throw must both stay in TryRegion.protected"
    );
    assert_eq!(
        module.blocks[handler.index()].preds,
        vec![Edge {
            from: b_throw,
            kind: EdgeKind::Exceptional,
        }],
        "rebuild_predecessors must not re-insert Exceptional(a1)"
    );
    assert!(
        module.blocks[handler.index()].insts.contains(&hphi_iid),
        "handler Op::Phi keyed on b_throw must remain intact when b_throw was untouched"
    );

    optimize_module(&mut module);
    verify_ok(&module);
    let fdata = module.func(func).unwrap();
    assert_eq!(fdata.try_regions[0].protected, vec![a1, b_throw]);
}

/// 3b. `contract_chains_once` filters `handler_phi_vals` strictly to
///     `EdgeKind::Exceptional`, so a `Normal` edge from `b` to `handler` with a
///     different value never aliases or corrupts `Exceptional` phi agreement.
#[test]
fn cfg_simplify_isolates_normal_vs_exceptional_handler_phi_entries() {
    let mut module = Module::new();
    let func = create_static_fn(&mut module, "normal_and_exc_to_handler");
    let (t1, t2, handler);
    {
        let mut b = V2Builder::new(&mut module, func);
        let entry = b.entry();
        t1 = b.create_block();
        t2 = b.create_block();
        handler = b.create_block();

        b.add_predecessor(t1, entry);
        b.add_predecessor(t2, t1);
        b.add_predecessor(handler, t2); // Normal edge t2 -> handler!

        let c_exc = b.emit_number(7.0);
        let c_norm = b.emit_number(99.0);
        b.emit_void(Op::Branch { dest: t1 });

        let g = b.sym("throws");
        b.set_insert_block(t1);
        let _ = b.emit_val(Op::TryGetGlobal {
            name: g,
            default: None,
        });
        b.emit_void(Op::Branch { dest: t2 });

        b.set_insert_block(t2);
        let _ = b.emit_val(Op::TryGetGlobal {
            name: g,
            default: None,
        });
        b.emit_void(Op::Branch { dest: handler });

        let _exc = b.add_try(vec![t1, t2], handler);
        b.set_insert_block(handler);
        // Exceptional arms agree on `c_exc`, while `Normal(t2)` carries `c_norm`
        // (listed AFTER `Exceptional(t2)` so an unfiltered map would overwrite
        // `(phi, t2)` with `c_norm`!).
        let hphi = b.emit_val(Op::Phi {
            entries: vec![
                (
                    Edge {
                        from: t1,
                        kind: EdgeKind::Exceptional,
                    },
                    c_exc,
                ),
                (
                    Edge {
                        from: t2,
                        kind: EdgeKind::Exceptional,
                    },
                    c_exc,
                ),
                (
                    Edge {
                        from: t2,
                        kind: EdgeKind::Normal,
                    },
                    c_norm,
                ),
            ],
        });
        b.emit_void(Op::Return { value: Some(hphi) });
    }
    verify_ok(&module);

    assert!(CfgSimplify.run(&mut module, func));
    verify_ok(&module);

    let fdata = module.func(func).unwrap();
    assert!(
        fdata.blocks.contains(&t1) && !fdata.blocks.contains(&t2),
        "t1 and t2 must merge because their Exceptional phi arms agree: {:?}",
        fdata.blocks
    );
}

/// 4. `Inline` of a pure non-throwing callee (and a mixed pure/throwing
///    multi-block callee) into a `try`-protected call site prunes non-throwing
///    `EdgeKind::Exceptional` edges while extending `TryRegion.protected`
///    (`X5`), passing `verify_module` right after `Inline` AND after
///    `optimize_module`.
#[test]
fn inline_pure_and_mixed_callees_in_try_region_prunes_non_throwing_exc_edges() {
    // Part A: Pure multi-block callee inlined into a call site whose only
    // throwing instruction was `Op::Call`.
    let mut module = Module::new();
    let pure_callee = create_static_fn(&mut module, "pure_callee");
    {
        let mut b = V2Builder::new(&mut module, pure_callee);
        for _ in 0..3 {
            b.create_param();
        }
        let x = b.create_param();
        let t_bb = b.create_block();
        let f_bb = b.create_block();
        b.add_predecessor(t_bb, b.entry());
        b.add_predecessor(f_bb, b.entry());
        let zero = b.emit_number(0.0);
        let is_zero = b.emit_val(Op::Compare {
            op: CmpOp::StrictEq,
            lhs: zero,
            rhs: x,
        });
        b.emit_void(Op::CondBranch {
            cond: is_zero,
            true_dest: t_bb,
            false_dest: f_bb,
        });
        b.set_insert_block(t_bb);
        let one = b.emit_number(1.0);
        b.emit_void(Op::Return { value: Some(one) });
        b.set_insert_block(f_bb);
        let two = b.emit_number(2.0);
        b.emit_void(Op::Return { value: Some(two) });
    }

    let caller = create_static_fn(&mut module, "caller_pure");
    let (call_block, handler);
    {
        let mut b = V2Builder::new(&mut module, caller);
        let arg = b.create_param();
        call_block = b.entry();
        handler = b.create_block();

        let fallback = b.emit_number(404.0);
        let df = b.emit_val(Op::DefineFunc {
            body: pure_callee,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        });
        let cl = b.emit_val(Op::AllocClosure { func: df });
        let call_res = b.emit_val(Op::Call {
            callee: cl,
            this: None,
            args: vec![arg],
            kind: CallKind::Dynamic,
        });
        // Post-call `StrictEq(call_res, fallback)` in `cont` is also pure!
        let eq = b.emit_val(Op::Compare {
            op: CmpOp::StrictEq,
            lhs: fallback,
            rhs: call_res,
        });
        b.emit_void(Op::Return { value: Some(eq) });

        let _exc = b.add_try(vec![call_block], handler);
        b.set_insert_block(handler);
        let hphi = b.emit_val(Op::Phi {
            entries: vec![(
                Edge {
                    from: call_block,
                    kind: EdgeKind::Exceptional,
                },
                fallback,
            )],
        });
        b.emit_void(Op::Return { value: Some(hphi) });
    }
    verify_ok(&module);

    let rep = inline_module(&mut module, &InlinePolicy::default());
    assert_eq!(rep.sites_inlined, 1, "{rep:?}");
    // Must pass `verify_module` immediately after `Inline`!
    verify_ok(&module);

    assert!(
        module.blocks[handler.index()].preds.is_empty(),
        "pure inline must prune Exceptional(call_block) and add 0 new Exceptional edges"
    );
    assert_eq!(
        module.func(caller).unwrap().try_regions[0].protected.len(),
        1 + 3 + 1,
        "X5: call_block + 3 cloned blocks + cont must all be in TryRegion.protected"
    );

    // Must also pass `verify_module` after `optimize_module`, sweeping the now-dead handler!
    optimize_module(&mut module);
    verify_ok(&module);
    assert!(!module.func(caller).unwrap().blocks.contains(&handler));
    assert!(module.func(caller).unwrap().try_regions.is_empty());

    // Part B: Mixed multi-block callee (1 pure block + 1 throwing block) inlined
    // into a pure `call_block` with pure `cont`: ONLY the throwing cloned block
    // gets an `Exceptional` edge!
    let mut m_mix = Module::new();
    let mix_callee = create_static_fn(&mut m_mix, "mix_callee");
    {
        let mut b = V2Builder::new(&mut m_mix, mix_callee);
        for _ in 0..3 {
            b.create_param();
        }
        let x = b.create_param();
        let throw_bb = b.create_block();
        let pure_bb = b.create_block();
        b.add_predecessor(throw_bb, b.entry());
        b.add_predecessor(pure_bb, b.entry());
        b.emit_void(Op::CondBranch {
            cond: x,
            true_dest: throw_bb,
            false_dest: pure_bb,
        });
        b.set_insert_block(throw_bb);
        let g = b.sym("calleeThrows");
        let tv = b.emit_val(Op::TryGetGlobal {
            name: g,
            default: None,
        });
        b.emit_void(Op::Return { value: Some(tv) });
        b.set_insert_block(pure_bb);
        let pv = b.emit_number(7.0);
        b.emit_void(Op::Return { value: Some(pv) });
    }

    let mix_caller = create_static_fn(&mut m_mix, "caller_mix");
    let mix_handler;
    {
        let mut b = V2Builder::new(&mut m_mix, mix_caller);
        let arg = b.create_param();
        let cb = b.entry();
        mix_handler = b.create_block();
        let c0 = b.emit_number(0.0);
        let df = b.emit_val(Op::DefineFunc {
            body: mix_callee,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        });
        let cl = b.emit_val(Op::AllocClosure { func: df });
        let res = b.emit_val(Op::Call {
            callee: cl,
            this: None,
            args: vec![arg],
            kind: CallKind::Dynamic,
        });
        b.emit_void(Op::Return { value: Some(res) });

        let _exc = b.add_try(vec![cb], mix_handler);
        b.set_insert_block(mix_handler);
        let hphi = b.emit_val(Op::Phi {
            entries: vec![(
                Edge {
                    from: cb,
                    kind: EdgeKind::Exceptional,
                },
                c0,
            )],
        });
        b.emit_void(Op::Return { value: Some(hphi) });
    }
    verify_ok(&m_mix);

    let rep = inline_module(&mut m_mix, &InlinePolicy::default());
    assert_eq!(rep.sites_inlined, 1, "{rep:?}");
    verify_ok(&m_mix);
    assert_eq!(
        m_mix.blocks[mix_handler.index()].preds.len(),
        1,
        "only the single throwing cloned block may have an Exceptional edge to mix_handler"
    );
    assert_eq!(
        m_mix.func(mix_caller).unwrap().try_regions[0]
            .protected
            .len(),
        1 + 3 + 1,
        "X5: all 5 blocks remain in TryRegion.protected"
    );

    optimize_module(&mut m_mix);
    verify_ok(&m_mix);
    assert!(
        m_mix
            .func(mix_caller)
            .unwrap()
            .blocks
            .contains(&mix_handler)
    );
}

/// 4b. Post-call instruction in `cont` whose `may_throw` status turns `false`
///     once `call_result` is substituted by the pure callee's constant return
///     (`BinaryOp(Add, const, call_result)` -> `BinaryOp(Add, const, LoadConst)`):
///     `Inline` immediately sees `cont` is non-throwing and omits `Exceptional(cont)`.
#[test]
fn inline_constant_return_refines_cont_may_throw_immediately() {
    let mut module = Module::new();
    let const_callee = create_static_fn(&mut module, "const_callee");
    {
        let mut b = V2Builder::new(&mut module, const_callee);
        for _ in 0..3 {
            b.create_param();
        }
        let v = b.emit_number(40.0);
        b.emit_void(Op::Return { value: Some(v) });
    }

    let caller = create_static_fn(&mut module, "caller_const_cont");
    let handler;
    {
        let mut b = V2Builder::new(&mut module, caller);
        let cb = b.entry();
        handler = b.create_block();
        let two = b.emit_number(2.0);
        let df = b.emit_val(Op::DefineFunc {
            body: const_callee,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        });
        let cl = b.emit_val(Op::AllocClosure { func: df });
        let r = b.emit_val(Op::Call {
            callee: cl,
            this: None,
            args: Vec::new(),
            kind: CallKind::Dynamic,
        });
        let sum = b.emit_val(Op::BinaryOp {
            op: BinOp::Add,
            lhs: two,
            rhs: r,
        });
        b.emit_void(Op::Return { value: Some(sum) });

        let exc = b.add_try(vec![cb], handler);
        b.set_insert_block(handler);
        b.emit_void(Op::Return { value: Some(exc) });
    }
    verify_ok(&module);

    let rep = inline_module(&mut module, &InlinePolicy::default());
    assert_eq!(rep.sites_inlined, 1, "{rep:?}");
    verify_ok(&module);
    assert!(
        module.blocks[handler.index()].preds.is_empty(),
        "cont's Add(2.0, 40.0) is pure after call_result substitution, so 0 Exceptional edges remain"
    );

    optimize_module(&mut module);
    verify_ok(&module);
    assert!(module.func(caller).unwrap().try_regions.is_empty());
}

/// 5 (`Codex P1 #2` — `Inliner`): when `call_result` carries a narrow `Value.ty`
///   (`Ty::DynPrim(DynPrim::Number)`) that proves `UnOp::ToNumber(call_result)`
///   in a subsequent `TryRegion`-protected block cannot throw, inlining a
///   multi-return OR single-return callee whose returned constants carry
///   `Ty::Any` must preserve `Ty::DynPrim(DynPrim::Number)` on `replacement`
///   and keep `verify_module` clean both right after `inline_module` and after
///   `optimize_module`.
#[test]
fn inline_preserves_narrow_call_result_ty_for_downstream_protected_tonumber() {
    for multi_return in [false, true] {
        let mut module = Module::new();
        let callee = create_static_fn(&mut module, "num_callee");
        {
            let mut b = V2Builder::new(&mut module, callee);
            for _ in 0..3 {
                b.create_param();
            }
            let cond = b.create_param();
            if multi_return {
                let t_bb = b.create_block();
                let f_bb = b.create_block();
                b.add_predecessor(t_bb, b.entry());
                b.add_predecessor(f_bb, b.entry());
                b.emit_void(Op::CondBranch {
                    cond,
                    true_dest: t_bb,
                    false_dest: f_bb,
                });
                b.set_insert_block(t_bb);
                let v1 = b.emit_number(1.0); // Value.ty == Ty::Any
                b.emit_void(Op::Return { value: Some(v1) });
                b.set_insert_block(f_bb);
                let v2 = b.emit_number(2.0); // Value.ty == Ty::Any
                b.emit_void(Op::Return { value: Some(v2) });
            } else {
                let v1 = b.emit_number(1.0); // Value.ty == Ty::Any
                b.emit_void(Op::Return { value: Some(v1) });
            }
        }

        let caller = create_static_fn(&mut module, "caller_narrow_ty");
        let (call_bb, later_protected_bb, handler);
        {
            let mut b = V2Builder::new(&mut module, caller);
            let p_cond = b.create_param();
            let entry = b.entry();
            call_bb = b.create_block();
            later_protected_bb = b.create_block();
            handler = b.create_block();

            b.add_predecessor(call_bb, entry);
            b.add_predecessor(later_protected_bb, call_bb);

            let init_v = b.emit_number(0.0);
            b.emit_void(Op::Branch { dest: call_bb });

            b.set_insert_block(call_bb);
            let g = b.sym("throwsBefore");
            let _ = b.emit_val(Op::TryGetGlobal {
                name: g,
                default: None,
            });
            let df = b.emit_val(Op::DefineFunc {
                body: callee,
                env: EnvBase::Current,
                captures: Vec::new(),
                length: 1,
            });
            let cl = b.emit_val(Op::AllocClosure { func: df });
            let call_res = b.emit_val(Op::Call {
                callee: cl,
                this: None,
                args: vec![p_cond],
                kind: CallKind::Dynamic,
            });
            b.module.values[call_res.index()].ty = Ty::DynPrim(DynPrim::Number);
            b.emit_void(Op::Branch {
                dest: later_protected_bb,
            });

            // Subsequent protected block: `ToNumber(call_res)` has `may_throw == false`
            // ONLY because `call_res.ty == Ty::DynPrim(DynPrim::Number)`!
            b.set_insert_block(later_protected_bb);
            let coerced = b.emit_val(Op::UnaryOp {
                op: UnOp::ToNumber,
                operand: call_res,
            });
            b.emit_void(Op::Return {
                value: Some(coerced),
            });

            let _exc = b.add_try(vec![call_bb, later_protected_bb], handler);
            b.module.blocks[handler.index()]
                .preds
                .retain(|e| e.from == call_bb);

            b.set_insert_block(handler);
            let hphi = b.emit_val(Op::Phi {
                entries: vec![(
                    Edge {
                        from: call_bb,
                        kind: EdgeKind::Exceptional,
                    },
                    init_v,
                )],
            });
            b.emit_void(Op::Return { value: Some(hphi) });
        }
        verify_ok(&module);
        assert!(!erek_ir::block_may_throw(&module, later_protected_bb));

        let rep = inline_module(&mut module, &InlinePolicy::default());
        assert_eq!(rep.sites_inlined, 1, "multi_return={multi_return}: {rep:?}");
        verify_ok(&module);
        assert!(
            !erek_ir::block_may_throw(&module, later_protected_bb),
            "multi_return={multi_return}: later_protected_bb must stay non-throwing"
        );

        optimize_module(&mut module);
        verify_ok(&module);
    }
}

/// 6 (`Codex P1 #2` — `CfgSimplify` + `Adce`): collapsing a single-input or
///   reduced `Op::Phi` whose `result.ty == Ty::DynPrim(DynPrim::Number)` while
///   `incoming.ty == Ty::Any` (both in `contract_chains_once` linear chain
///   merging and in `simplify_reduced_phis`) demotes the `Phi` to a typed
///   `Op::Mov` instead of widening `result` to `Ty::Any`, keeping protected
///   `ToNumber` non-throwing and `verify_module` clean across `CfgSimplify`,
///   `Adce`, and `optimize_module`.
#[test]
fn cfg_simplify_and_adce_preserve_narrow_phi_ty_in_protected_blocks() {
    // Part A: Linear chain merge (`p_head -> p_abs`) inside a `TryRegion` whose
    // handler carries an `Op::Phi`.
    let mut m_chain = Module::new();
    let f_chain = create_static_fn(&mut m_chain, "chain_narrow_phi");
    let (p_head, p_abs);
    {
        let mut b = V2Builder::new(&mut m_chain, f_chain);
        let entry = b.entry();
        let throw_bb = b.create_block();
        p_head = b.create_block();
        p_abs = b.create_block();
        let handler = b.create_block();

        b.add_predecessor(throw_bb, entry);
        b.add_predecessor(p_head, throw_bb);
        b.add_predecessor(p_abs, p_head);

        let untyped_in = b.create_param(); // Ty::Any!
        let c0 = b.emit_number(0.0);
        b.emit_void(Op::Branch { dest: throw_bb });

        b.set_insert_block(throw_bb);
        let g = b.sym("throwsEarlier");
        let _ = b.emit_val(Op::TryGetGlobal {
            name: g,
            default: None,
        });
        b.emit_void(Op::Branch { dest: p_head });

        b.set_insert_block(p_head);
        let side = b.emit_val(Op::Compare {
            op: CmpOp::StrictEq,
            lhs: untyped_in,
            rhs: c0,
        });
        b.emit_void(Op::Branch { dest: p_abs });

        b.set_insert_block(p_abs);
        let typed_phi = b.emit_val(Op::Phi {
            entries: vec![(
                Edge {
                    from: p_head,
                    kind: EdgeKind::Normal,
                },
                untyped_in,
            )],
        });
        b.module.values[typed_phi.index()].ty = Ty::DynPrim(DynPrim::Number);
        let untyped_phi = b.emit_val(Op::Phi {
            entries: vec![(
                Edge {
                    from: p_head,
                    kind: EdgeKind::Normal,
                },
                side,
            )],
        });
        let coerced = b.emit_val(Op::UnaryOp {
            op: UnOp::ToNumber,
            operand: typed_phi,
        });
        let _ = b.emit_val(Op::Compare {
            op: CmpOp::StrictEq,
            lhs: coerced,
            rhs: untyped_phi,
        });
        b.emit_void(Op::Return {
            value: Some(coerced),
        });

        let _exc = b.add_try(vec![throw_bb, p_head, p_abs], handler);
        b.module.blocks[handler.index()]
            .preds
            .retain(|e| e.from == throw_bb);

        b.set_insert_block(handler);
        let hphi = b.emit_val(Op::Phi {
            entries: vec![(
                Edge {
                    from: throw_bb,
                    kind: EdgeKind::Exceptional,
                },
                c0,
            )],
        });
        b.emit_void(Op::Return { value: Some(hphi) });
    }
    verify_ok(&m_chain);

    assert!(CfgSimplify.run(&mut m_chain, f_chain));
    verify_ok(&m_chain);
    assert!(
        m_chain.func(f_chain).unwrap().blocks.contains(&p_head)
            && !m_chain.func(f_chain).unwrap().blocks.contains(&p_abs),
        "p_abs must merge into p_head while preserving typed Mov"
    );
    assert!(!erek_ir::block_may_throw(&m_chain, p_head));

    let _ = Adce.run(&mut m_chain, f_chain);
    verify_ok(&m_chain);
    optimize_module(&mut m_chain);
    verify_ok(&m_chain);

    // Part B: Reduced multi-entry `Op::Phi` in `simplify_reduced_phis` (with a
    // sibling surviving `Op::Phi` in the same block to also pin `PhiAfterNonPhi`
    // ordering) inside an outer `TryRegion` whose handler carries an `Op::Phi`.
    let mut m_red = Module::new();
    let f_red = create_static_fn(&mut m_red, "reduced_narrow_phi");
    let inner_handler;
    {
        let mut b = V2Builder::new(&mut m_red, f_red);
        let entry = b.entry();
        let p_cond = b.create_param();
        let untyped_in = b.create_param(); // Ty::Any!
        let outer_throw = b.create_block();
        let inner_non_throwing = b.create_block();
        inner_handler = b.create_block();
        let outer_handler = b.create_block();

        b.add_predecessor(outer_throw, entry);
        b.add_predecessor(inner_non_throwing, outer_throw);
        b.add_predecessor(inner_handler, outer_throw);
        b.add_predecessor(inner_handler, inner_non_throwing);

        let c1 = b.emit_number(1.0);
        let c2 = b.emit_number(2.0);
        b.emit_void(Op::Branch { dest: outer_throw });

        b.set_insert_block(outer_throw);
        let g = b.sym("outerThrows");
        let _ = b.emit_val(Op::TryGetGlobal {
            name: g,
            default: None,
        });
        b.emit_void(Op::CondBranch {
            cond: p_cond,
            true_dest: inner_non_throwing,
            false_dest: inner_handler,
        });

        // `inner_non_throwing`: pure block whose stale `Exceptional` edge to
        // `inner_handler` will be stripped by `prune_non_throwing_exceptional_edges`!
        b.set_insert_block(inner_non_throwing);
        b.emit_void(Op::Branch {
            dest: inner_handler,
        });

        let _inner_exc = b.add_try(vec![inner_non_throwing], inner_handler);

        // `inner_handler` is ALSO protected by `outer_handler` (`outer_handler`
        // has an `Op::Phi` keyed on `Exceptional(outer_throw)`).
        b.set_insert_block(inner_handler);
        let narrow_phi = b.emit_val(Op::Phi {
            entries: vec![
                (
                    Edge {
                        from: outer_throw,
                        kind: EdgeKind::Normal,
                    },
                    untyped_in,
                ),
                (
                    Edge {
                        from: inner_non_throwing,
                        kind: EdgeKind::Normal,
                    },
                    untyped_in,
                ),
                (
                    Edge {
                        from: inner_non_throwing,
                        kind: EdgeKind::Exceptional,
                    },
                    c1,
                ),
            ],
        });
        b.module.values[narrow_phi.index()].ty = Ty::DynPrim(DynPrim::Number);
        let surviving_phi = b.emit_val(Op::Phi {
            entries: vec![
                (
                    Edge {
                        from: outer_throw,
                        kind: EdgeKind::Normal,
                    },
                    c1,
                ),
                (
                    Edge {
                        from: inner_non_throwing,
                        kind: EdgeKind::Normal,
                    },
                    c2,
                ),
                (
                    Edge {
                        from: inner_non_throwing,
                        kind: EdgeKind::Exceptional,
                    },
                    c2,
                ),
            ],
        });
        let coerced = b.emit_val(Op::UnaryOp {
            op: UnOp::ToNumber,
            operand: narrow_phi,
        });
        let cmp = b.emit_val(Op::Compare {
            op: CmpOp::StrictEq,
            lhs: coerced,
            rhs: surviving_phi,
        });
        b.emit_void(Op::Return { value: Some(cmp) });

        let _outer_exc = b.add_try(vec![outer_throw, inner_handler], outer_handler);
        b.module.blocks[outer_handler.index()]
            .preds
            .retain(|e| e.from == outer_throw);

        b.set_insert_block(outer_handler);
        let ohphi = b.emit_val(Op::Phi {
            entries: vec![(
                Edge {
                    from: outer_throw,
                    kind: EdgeKind::Exceptional,
                },
                c1,
            )],
        });
        b.emit_void(Op::Return { value: Some(ohphi) });
    }
    verify_ok(&m_red);

    assert!(CfgSimplify.run(&mut m_red, f_red));
    verify_ok(&m_red);
    assert!(
        !erek_ir::block_may_throw(&m_red, inner_handler),
        "demoting narrow_phi to Mov must preserve Ty::DynPrim(Number) so ToNumber stays pure"
    );

    let _ = Adce.run(&mut m_red, f_red);
    verify_ok(&m_red);
    optimize_module(&mut m_red);
    verify_ok(&m_red);
}
