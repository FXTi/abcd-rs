//! Stage 0 (`#107`, `ADR-26`) regression suite for `erek-opt`:
//!
//! 1. `Sccp` constant-discriminant `Op::Switch` folding (`eval_strict_eq` case
//!    declaration order, first-match wins, shared-target edge preservation,
//!    fallthrough to `default_dest`, `-0.0 === +0.0`, `NaN !== NaN`, conservative
//!    `None` case handling, `Bottom` discriminant reachability, and `N23` dead
//!    predecessor + `Op::Phi` edge pruning).
//! 2. `Peephole` and `CfgSimplify` single-target `Op::Switch -> Op::Branch`
//!    collapse (`normal_succs(&op).len() == 1`), empty-jump redirection into
//!    `SwitchData`, and linear-chain merging across `Op::Switch` blocks.
//! 3. `inline::inline_module` cloning multi-way `Op::Switch` callees, re-keying
//!    post-call `Op::Switch` terminators on `cont`, and gating on
//!    `FrameAbi`, `Modifiers::{CONCURRENT, SENDABLE}`, `EnvBase` (`Op::GetEnv`),
//!    and `Op::RequireModule` + `ModuleRecord` / `module.class_es_module`.

use crate::common::V2Builder;
use erek_ir::{
    BinOp, Block, BlockId, CallKind, ClassData, ClassId, ClassRole, Const, Edge, EdgeKind, EnvBase,
    EsModule, FrameAbi, FuncId, FunctionData, FunctionKind, InstId, Modifiers, Module,
    ModuleRecord, ModuleRecordKind, ModuleRequest, Op, SwitchData, ValueDef, verify_module,
};
use erek_opt::dce::{Adce, CfgSimplify};
use erek_opt::inline::{InlinePolicy, SkipReason, inline_module};
use erek_opt::peephole::Peephole;
use erek_opt::sccp::Sccp;
use erek_opt::{FuncPass, optimize_func, optimize_module};

fn verify_ok(module: &Module) {
    let report = verify_module(module);
    assert!(
        report.is_ok(),
        "module failed verification: {:?}",
        report.errors
    );
}

fn loaded_const(module: &Module, iid: InstId) -> Option<Const> {
    match &module.inst(iid)?.op {
        Op::LoadConst(cid) => module.consts.get(*cid).cloned(),
        _ => None,
    }
}

fn add_class(module: &mut Module, desc: &str, role: ClassRole) -> ClassId {
    let sym = module.sym.intern(desc);
    let cid = ClassId::new(module.classes.len() as u32);
    let mut cls = ClassData::new(sym, sym);
    cls.role = role;
    module.classes.push(cls);
    cid
}

fn add_func_in_class(
    module: &mut Module,
    cid: ClassId,
    name: &str,
    modifiers: Modifiers,
    frame_abi: FrameAbi,
) -> FuncId {
    let sym = module.sym.intern(name);
    let fid = FuncId::new(module.functions.len() as u32);
    let mut fd = FunctionData::new(cid, sym, FunctionKind::Function);
    fd.modifiers = modifiers;
    fd.frame_abi = frame_abi;
    let entry = BlockId::new(module.blocks.len() as u32);
    module.blocks.push(Block::default());
    fd.blocks.push(entry);
    module.functions.push(fd);
    module.classes[cid.index()].methods.push(fid);
    fid
}

/// 1a. `Sccp` folds a constant-discriminant `Op::Switch` to `Op::Branch` when
///     matching a `case` (preserving a shared target edge when `target_bb` also
///     appears in a later unmatched `case`, while pruning all untaken arms'
///     `EdgeKind::Normal` preds and `Op::Phi` entries) and when falling through
///     to `default_dest`.
#[test]
fn sccp_folds_switch_case_hit_shared_target_and_default_with_phi_pruning() {
    for (disc_val, expect_hit_arm, want_ret) in [(10.0, true, 111.0), (99.0, false, 333.0)] {
        let mut module = Module::new();
        let cid = add_class(&mut module, "LMain;", ClassRole::Global);
        let func = add_func_in_class(
            &mut module,
            cid,
            "entry",
            Modifiers::STATIC,
            FrameAbi::DYNAMIC_DEFAULT,
        );

        let (entry, arm_hit, arm_dead, arm_def, join, join_phi_iid);
        {
            let mut b = V2Builder::new(&mut module, func);
            entry = b.entry();
            arm_hit = b.create_block();
            arm_dead = b.create_block();
            arm_def = b.create_block();
            join = b.create_block();

            b.add_predecessor(arm_hit, entry);
            b.add_predecessor(arm_dead, entry);
            b.add_predecessor(arm_def, entry);
            b.add_predecessor(join, arm_hit);
            b.add_predecessor(join, arm_dead);
            b.add_predecessor(join, arm_def);

            // Compute `disc = (disc_val - 3.0) + 3.0` so `disc` starts at Top
            // and resolves through SCCP's lattice.
            let raw = b.emit_number(disc_val);
            let three = b.emit_number(3.0);
            let sub = b.emit_val(Op::BinaryOp {
                op: BinOp::Sub,
                lhs: raw,
                rhs: three,
            });
            let disc = b.emit_val(Op::BinaryOp {
                op: BinOp::Add,
                lhs: sub,
                rhs: three,
            });

            let c_ten_a = b.konst(Const::number(10.0));
            let c_ten_b = b.konst(Const::Int32(10));
            let c_twenty = b.konst(Const::number(20.0));

            let seed_hit = b.emit_number(111.0);
            let seed_dead = b.emit_number(222.0);
            let seed_def = b.emit_number(333.0);

            // Note: `(c_ten_a, arm_hit)` precedes `(c_ten_b, arm_dead)` (first
            // match wins!), AND `arm_hit` is also listed on `(c_twenty, arm_hit)`
            // so folding to `arm_hit` must NOT prune `arm_hit`'s own edge!
            b.emit_void(Op::Switch(Box::new(SwitchData {
                discriminant: disc,
                cases: vec![(c_ten_a, arm_hit), (c_ten_b, arm_dead), (c_twenty, arm_hit)],
                default_dest: arm_def,
            })));

            let norm_entry = Edge {
                from: entry,
                kind: EdgeKind::Normal,
            };

            b.set_insert_block(arm_hit);
            let p_hit = b.emit_val(Op::Phi {
                entries: vec![(norm_entry, seed_hit)],
            });
            b.emit_void(Op::Branch { dest: join });

            b.set_insert_block(arm_dead);
            let p_dead = b.emit_val(Op::Phi {
                entries: vec![(norm_entry, seed_dead)],
            });
            b.emit_void(Op::Branch { dest: join });

            b.set_insert_block(arm_def);
            let p_def = b.emit_val(Op::Phi {
                entries: vec![(norm_entry, seed_def)],
            });
            b.emit_void(Op::Branch { dest: join });

            b.set_insert_block(join);
            let (jp_id, jp_val) = b.emit(Op::Phi {
                entries: vec![
                    (
                        Edge {
                            from: arm_hit,
                            kind: EdgeKind::Normal,
                        },
                        p_hit,
                    ),
                    (
                        Edge {
                            from: arm_dead,
                            kind: EdgeKind::Normal,
                        },
                        p_dead,
                    ),
                    (
                        Edge {
                            from: arm_def,
                            kind: EdgeKind::Normal,
                        },
                        p_def,
                    ),
                ],
            });
            join_phi_iid = jp_id;
            b.emit_void(Op::Return { value: jp_val });
        }
        verify_ok(&module);

        assert!(Sccp.run(&mut module, func));
        verify_ok(&module);

        let expected_target = if expect_hit_arm { arm_hit } else { arm_def };
        let term = *module.blocks[entry.index()].insts.last().unwrap();
        assert_eq!(
            module.insts[term.index()].op,
            Op::Branch {
                dest: expected_target
            }
        );
        assert_eq!(module.blocks[expected_target.index()].preds.len(), 1);
        assert!(module.blocks[arm_dead.index()].preds.is_empty());
        if expect_hit_arm {
            assert!(module.blocks[arm_def.index()].preds.is_empty());
        } else {
            assert!(module.blocks[arm_hit.index()].preds.is_empty());
        }
        assert_eq!(
            loaded_const(&module, join_phi_iid),
            Some(Const::number(want_ret)),
            "join Phi must fold in a single Sccp run"
        );

        optimize_module(&mut module);
        verify_ok(&module);
        assert_eq!(module.functions[func.index()].blocks, vec![entry]);
    }
}

/// 1b. `Sccp` `Op::Switch` honors IEEE-754 `-0.0 === +0.0` (`true`),
///     `NaN !== NaN` (`false`, falling through to `default_dest`), conservative
///     `None` case evaluation (`Const::Int64`), and `Bottom` discriminants.
#[test]
fn sccp_switch_signed_zero_nan_unknown_case_and_bottom_discriminant() {
    // Part A: `-0.0` discriminant hits `case +0.0`; `NaN` discriminant skips
    // `case NaN` and falls through to `default_dest`.
    for (is_nan_probe, want_val) in [(false, 10.0), (true, 99.0)] {
        let mut module = Module::new();
        let func = V2Builder::create_function(&mut module, "probe", FunctionKind::Function);
        let (entry, b_zero, b_nan, b_def);
        {
            let mut b = V2Builder::new(&mut module, func);
            entry = b.entry();
            b_zero = b.create_block();
            b_nan = b.create_block();
            b_def = b.create_block();

            b.add_predecessor(b_zero, entry);
            b.add_predecessor(b_nan, entry);
            b.add_predecessor(b_def, entry);

            let disc = if is_nan_probe {
                let z1 = b.emit_number(0.0);
                let z2 = b.emit_number(0.0);
                b.emit_val(Op::BinaryOp {
                    op: BinOp::Div,
                    lhs: z1,
                    rhs: z2,
                })
            } else {
                let z = b.emit_number(0.0);
                b.emit_val(Op::UnaryOp {
                    op: erek_ir::UnOp::Minus,
                    operand: z,
                })
            };

            let c_pos_zero = b.konst(Const::number(0.0));
            let c_nan = b.konst(Const::number(f64::NAN));
            b.emit_void(Op::Switch(Box::new(SwitchData {
                discriminant: disc,
                cases: vec![(c_pos_zero, b_zero), (c_nan, b_nan)],
                default_dest: b_def,
            })));

            b.set_insert_block(b_zero);
            let v0 = b.emit_number(10.0);
            b.emit_void(Op::Return { value: Some(v0) });

            b.set_insert_block(b_nan);
            let vn = b.emit_number(20.0);
            b.emit_void(Op::Return { value: Some(vn) });

            b.set_insert_block(b_def);
            let vd = b.emit_number(99.0);
            b.emit_void(Op::Return { value: Some(vd) });
        }
        verify_ok(&module);

        assert!(Sccp.run(&mut module, func));
        verify_ok(&module);

        let want_dest = if is_nan_probe { b_def } else { b_zero };
        let term = *module.blocks[entry.index()].insts.last().unwrap();
        assert_eq!(
            module.insts[term.index()].op,
            Op::Branch { dest: want_dest }
        );

        optimize_module(&mut module);
        verify_ok(&module);
        let ret_iid = *module.blocks[entry.index()].insts.last().unwrap();
        let Op::Return { value: Some(rv) } = module.insts[ret_iid.index()].op else {
            panic!("expected Return(Some)");
        };
        let ValueDef::Inst(def_iid) = module.values[rv.index()].def else {
            panic!("expected LoadConst");
        };
        assert_eq!(
            loaded_const(&module, def_iid),
            Some(Const::number(want_val))
        );
    }

    // Part B: `None` before hit (`Const::Int64` case) keeps the `Switch`
    // unfolded while skipping earlier `Some(false)` arms and marking the `None`
    // arm, subsequent arms, and `default_dest` reachable.
    let mut m_unk = Module::new();
    let f_unk = V2Builder::create_function(&mut m_unk, "unk", FunctionKind::Function);
    let (u_entry, arm_false, arm_unk, arm_after, arm_def, join_phi);
    {
        let mut b = V2Builder::new(&mut m_unk, f_unk);
        u_entry = b.entry();
        arm_false = b.create_block();
        arm_unk = b.create_block();
        arm_after = b.create_block();
        arm_def = b.create_block();
        let join = b.create_block();

        for &arm in &[arm_false, arm_unk, arm_after, arm_def] {
            b.add_predecessor(arm, u_entry);
            b.add_predecessor(join, arm);
        }

        let disc = b.emit_number(2.0);
        let c_one = b.konst(Const::number(1.0));
        let c_i64 = b.konst(Const::Int64(2)); // non-JS-prim scalar -> `eval_strict_eq` returns `None`
        let c_two = b.konst(Const::number(2.0));
        b.emit_void(Op::Switch(Box::new(SwitchData {
            discriminant: disc,
            cases: vec![(c_one, arm_false), (c_i64, arm_unk), (c_two, arm_after)],
            default_dest: arm_def,
        })));

        // `arm_false` carries `999.0` (must NOT pollute `join_phi`!), while
        // `arm_unk`, `arm_after`, and `arm_def` all carry `77.0`.
        b.set_insert_block(arm_false);
        let v_dead = b.emit_number(999.0);
        b.emit_void(Op::Branch { dest: join });

        b.set_insert_block(arm_unk);
        let v_u = b.emit_number(77.0);
        b.emit_void(Op::Branch { dest: join });

        b.set_insert_block(arm_after);
        let v_a = b.emit_number(77.0);
        b.emit_void(Op::Branch { dest: join });

        b.set_insert_block(arm_def);
        let v_d = b.emit_number(77.0);
        b.emit_void(Op::Branch { dest: join });

        b.set_insert_block(join);
        let (jp_id, jp_val) = b.emit(Op::Phi {
            entries: vec![
                (
                    Edge {
                        from: arm_false,
                        kind: EdgeKind::Normal,
                    },
                    v_dead,
                ),
                (
                    Edge {
                        from: arm_unk,
                        kind: EdgeKind::Normal,
                    },
                    v_u,
                ),
                (
                    Edge {
                        from: arm_after,
                        kind: EdgeKind::Normal,
                    },
                    v_a,
                ),
                (
                    Edge {
                        from: arm_def,
                        kind: EdgeKind::Normal,
                    },
                    v_d,
                ),
            ],
        });
        join_phi = jp_id;
        b.emit_void(Op::Return { value: jp_val });
    }
    verify_ok(&m_unk);
    assert!(Sccp.run(&mut m_unk, f_unk));
    verify_ok(&m_unk);
    let u_term = *m_unk.blocks[u_entry.index()].insts.last().unwrap();
    assert!(
        matches!(m_unk.insts[u_term.index()].op, Op::Switch(_)),
        "Switch with unresolved None case must stay intact"
    );
    assert_eq!(
        loaded_const(&m_unk, join_phi),
        Some(Const::number(77.0)),
        "earlier Some(false) arm must stay unreachable while UnknownFrom(1..) + default are reached"
    );

    // Part C: `Bottom` discriminant (param) reaches all `normal_succs`.
    let mut m_bot = Module::new();
    let f_bot = V2Builder::create_function(&mut m_bot, "bot", FunctionKind::Function);
    let bot_add_iid;
    {
        let mut b = V2Builder::new(&mut m_bot, f_bot);
        let entry = b.entry();
        let p = b.create_param();
        let a1 = b.create_block();
        let a2 = b.create_block();
        b.add_predecessor(a1, entry);
        b.add_predecessor(a2, entry);
        let c1 = b.konst(Const::number(1.0));
        b.emit_void(Op::Switch(Box::new(SwitchData {
            discriminant: p,
            cases: vec![(c1, a1)],
            default_dest: a2,
        })));
        b.set_insert_block(a1);
        let x = b.emit_number(4.0);
        let y = b.emit_number(6.0);
        let (aid, av) = b.emit(Op::BinaryOp {
            op: BinOp::Add,
            lhs: x,
            rhs: y,
        });
        bot_add_iid = aid;
        b.emit_void(Op::Return { value: av });
        b.set_insert_block(a2);
        let z = b.emit_number(0.0);
        b.emit_void(Op::Return { value: Some(z) });
    }
    verify_ok(&m_bot);
    assert!(Sccp.run(&mut m_bot, f_bot));
    verify_ok(&m_bot);
    assert_eq!(loaded_const(&m_bot, bot_add_iid), Some(Const::number(10.0)));
}

/// 2. `Peephole` and `CfgSimplify` collapse single-target `Op::Switch`
///    (`normal_succs(&op).len() == 1`) into `Op::Branch { dest: default_dest }`
///    (preserving effectful discriminant producers), and `CfgSimplify` remaps
///    `SwitchData` targets across empty-jump threading and block-chain merges.
#[test]
fn peephole_and_cfg_simplify_collapse_and_remap_switch_targets() {
    // 2a) Direct single-target `Switch` collapse in both `Peephole` and `CfgSimplify`.
    for use_peephole in [true, false] {
        let mut module = Module::new();
        let func = V2Builder::create_function(&mut module, "collapse", FunctionKind::Function);
        let (entry, dest, getter_iid);
        {
            let mut b = V2Builder::new(&mut module, func);
            entry = b.entry();
            dest = b.create_block();
            b.add_predecessor(dest, entry);

            let g = b.sym("observableGetter");
            let (gid, disc) = b.emit(Op::TryGetGlobal {
                name: g,
                default: None,
            });
            getter_iid = gid;
            let v42 = b.emit_number(42.0);
            let c1 = b.konst(Const::number(1.0));
            let c2 = b.konst(Const::number(2.0));
            b.emit_void(Op::Switch(Box::new(SwitchData {
                discriminant: disc.unwrap(),
                cases: vec![(c1, dest), (c2, dest)],
                default_dest: dest,
            })));

            b.set_insert_block(dest);
            let pv = b.emit_val(Op::Phi {
                entries: vec![(
                    Edge {
                        from: entry,
                        kind: EdgeKind::Normal,
                    },
                    v42,
                )],
            });
            b.emit_void(Op::Return { value: Some(pv) });
        }
        verify_ok(&module);

        if use_peephole {
            assert!(Peephole.run(&mut module, func));
            verify_ok(&module);
            let term = *module.blocks[entry.index()].insts.last().unwrap();
            assert_eq!(module.insts[term.index()].op, Op::Branch { dest });
            let _ = Adce.run(&mut module, func);
            verify_ok(&module);
        } else {
            assert!(CfgSimplify.run(&mut module, func));
            verify_ok(&module);
            assert_eq!(
                module.functions[func.index()].blocks,
                vec![entry],
                "CfgSimplify must collapse single-target Switch and merge dest into entry"
            );
        }
        let getter_alive = module.functions[func.index()]
            .blocks
            .iter()
            .any(|&bb| module.blocks[bb.index()].insts.contains(&getter_iid));
        assert!(getter_alive, "throwing discriminant producer must survive");
    }

    // 2b) Empty-jump threading redirects `SwitchData` `cases` & `default_dest`;
    //     when all arms converge on `merge`, `CfgSimplify` collapses the `Switch`
    //     to `Branch` and merges `merge` into `head`.
    let mut m_thread = Module::new();
    let f_thread = V2Builder::create_function(&mut m_thread, "thread_sw", FunctionKind::Function);
    let entry_bb;
    {
        let mut b = V2Builder::new(&mut m_thread, f_thread);
        entry_bb = b.entry();
        let p = b.create_param();
        let j1 = b.create_block();
        let j2 = b.create_block();
        let merge = b.create_block();

        b.add_predecessor(j1, entry_bb);
        b.add_predecessor(j2, entry_bb);
        b.add_predecessor(merge, j1);
        b.add_predecessor(merge, j2);

        let c1 = b.konst(Const::number(1.0));
        b.emit_void(Op::Switch(Box::new(SwitchData {
            discriminant: p,
            cases: vec![(c1, j1)],
            default_dest: j2,
        })));

        b.set_insert_block(j1);
        b.emit_void(Op::Branch { dest: merge });

        b.set_insert_block(j2);
        b.emit_void(Op::Branch { dest: merge });

        b.set_insert_block(merge);
        let res = b.emit_number(7.0);
        b.emit_void(Op::Return { value: Some(res) });
    }
    verify_ok(&m_thread);
    assert!(CfgSimplify.run(&mut m_thread, f_thread));
    verify_ok(&m_thread);
    assert_eq!(m_thread.functions[f_thread.index()].blocks, vec![entry_bb]);

    // 2c) Linear chain merge `entry -> mid` where `mid` ends in a multi-target
    //     `Op::Switch` feeding successor `Op::Phi`s: `mid` merges into `entry`
    //     and successor `Op::Phi` edges re-key from `mid` to `entry`.
    let mut m_chain = Module::new();
    let f_chain = V2Builder::create_function(&mut m_chain, "chain_sw", FunctionKind::Function);
    let (c_entry, arm_a, arm_b);
    {
        let mut b = V2Builder::new(&mut m_chain, f_chain);
        c_entry = b.entry();
        let p = b.create_param();
        let mid = b.create_block();
        arm_a = b.create_block();
        arm_b = b.create_block();

        b.add_predecessor(mid, c_entry);
        b.add_predecessor(arm_a, mid);
        b.add_predecessor(arm_b, mid);

        let v1 = b.emit_number(10.0);
        b.emit_void(Op::Branch { dest: mid });

        b.set_insert_block(mid);
        let v2 = b.emit_number(20.0);
        let c_zero = b.konst(Const::number(0.0));
        b.emit_void(Op::Switch(Box::new(SwitchData {
            discriminant: p,
            cases: vec![(c_zero, arm_a)],
            default_dest: arm_b,
        })));

        b.set_insert_block(arm_a);
        let pa = b.emit_val(Op::Phi {
            entries: vec![(
                Edge {
                    from: mid,
                    kind: EdgeKind::Normal,
                },
                v1,
            )],
        });
        b.emit_void(Op::Return { value: Some(pa) });

        b.set_insert_block(arm_b);
        let pb = b.emit_val(Op::Phi {
            entries: vec![(
                Edge {
                    from: mid,
                    kind: EdgeKind::Normal,
                },
                v2,
            )],
        });
        b.emit_void(Op::Return { value: Some(pb) });
    }
    verify_ok(&m_chain);
    assert!(CfgSimplify.run(&mut m_chain, f_chain));
    verify_ok(&m_chain);
    assert_eq!(
        m_chain.functions[f_chain.index()].blocks,
        vec![c_entry, arm_a, arm_b]
    );
}

/// 3. Inlining a non-static `FrameAbi::HERMES_DEFAULT` callee containing a
///    multi-way `Op::Switch` into a `try`-protected caller block that itself
///    ends with an `Op::Switch` remaps both callee and continuation `SwitchData`
///    cleanly, and subsequent `optimize_func` constant-folds the spliced `Switch`.
#[test]
fn inline_splices_callee_with_switch_and_rekeys_caller_post_call_switch() {
    let mut module = Module::new();
    let cid = add_class(&mut module, "LMain;", ClassRole::Global);

    // Non-static callee with `FrameAbi::HERMES_DEFAULT` (`params[0] = this`, `params[1] = x`).
    let callee = add_func_in_class(
        &mut module,
        cid,
        "dispatch",
        Modifiers::NONE,
        FrameAbi::HERMES_DEFAULT,
    );
    {
        let mut b = V2Builder::new(&mut module, callee);
        let this_p = b.create_param();
        let x_p = b.create_param();
        let entry = b.entry();
        let c1_bb = b.create_block();
        let c2_bb = b.create_block();
        let def_bb = b.create_block();

        b.add_predecessor(c1_bb, entry);
        b.add_predecessor(c2_bb, entry);
        b.add_predecessor(def_bb, entry);

        let k1 = b.konst(Const::number(1.0));
        let k2 = b.konst(Const::number(2.0));
        b.emit_void(Op::Switch(Box::new(SwitchData {
            discriminant: x_p,
            cases: vec![(k1, c1_bb), (k2, c2_bb)],
            default_dest: def_bb,
        })));

        b.set_insert_block(c1_bb);
        let ten = b.emit_number(10.0);
        let sum = b.emit_val(Op::BinaryOp {
            op: BinOp::Add,
            lhs: this_p,
            rhs: ten,
        });
        b.emit_void(Op::Return { value: Some(sum) });

        b.set_insert_block(c2_bb);
        let twenty = b.emit_number(20.0);
        b.emit_void(Op::Return {
            value: Some(twenty),
        });

        b.set_insert_block(def_bb);
        let thirty = b.emit_number(30.0);
        b.emit_void(Op::Return {
            value: Some(thirty),
        });
    }

    let caller = add_func_in_class(
        &mut module,
        cid,
        "entry",
        Modifiers::STATIC,
        FrameAbi::DYNAMIC_DEFAULT,
    );
    {
        let mut b = V2Builder::new(&mut module, caller);
        let call_bb = b.entry();
        let s_15 = b.create_block();
        let s_other = b.create_block();
        let handler = b.create_block();

        b.add_predecessor(s_15, call_bb);
        b.add_predecessor(s_other, call_bb);

        let recv = b.emit_number(5.0);
        let arg = b.emit_number(1.0);
        let df = b.emit_val(Op::DefineFunc {
            body: callee,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        });
        let cl = b.emit_val(Op::AllocClosure { func: df });
        let call_res = b.emit_val(Op::Call {
            callee: cl,
            this: Some(recv),
            args: vec![arg],
            kind: CallKind::Direct,
        });
        let k15 = b.konst(Const::number(15.0));
        b.emit_void(Op::Switch(Box::new(SwitchData {
            discriminant: call_res,
            cases: vec![(k15, s_15)],
            default_dest: s_other,
        })));

        let norm_call = Edge {
            from: call_bb,
            kind: EdgeKind::Normal,
        };
        b.set_insert_block(s_15);
        let ok_phi = b.emit_val(Op::Phi {
            entries: vec![(norm_call, call_res)],
        });
        let hundred = b.emit_number(100.0);
        let out = b.emit_val(Op::BinaryOp {
            op: BinOp::Add,
            lhs: ok_phi,
            rhs: hundred,
        });
        b.emit_void(Op::Return { value: Some(out) });

        b.set_insert_block(s_other);
        let bad_phi = b.emit_val(Op::Phi {
            entries: vec![(norm_call, recv)],
        });
        b.emit_void(Op::Return {
            value: Some(bad_phi),
        });

        let exc = b.add_try(vec![call_bb], handler);
        b.set_insert_block(handler);
        b.emit_void(Op::Return { value: Some(exc) });
    }
    verify_ok(&module);

    let rep = inline_module(&mut module, &InlinePolicy::default());
    assert_eq!(rep.sites_inlined, 1, "{rep:?}");
    verify_ok(&module);

    assert!(optimize_func(&mut module, caller));
    verify_ok(&module);

    let caller_blocks = &module.functions[caller.index()].blocks;
    assert_eq!(
        caller_blocks.len(),
        1,
        "both inlined and continuation Switches plus dead catch handler fold down to 1 block"
    );
    let ret_iid = *module.blocks[caller_blocks[0].index()]
        .insts
        .last()
        .unwrap();
    let Op::Return { value: Some(rv) } = module.insts[ret_iid.index()].op else {
        panic!("expected Return(Some)");
    };
    let ValueDef::Inst(def_iid) = module.values[rv.index()].def else {
        panic!("expected LoadConst");
    };
    assert_eq!(loaded_const(&module, def_iid), Some(Const::number(115.0)));
}

/// 4. Inline gates for `FrameAbi` (`explicit` vs unannotated non-static),
///    `Modifiers::{CONCURRENT, SENDABLE}`, `EnvBase` (`Op::GetEnv` direct and
///    nested), and `Op::RequireModule` + `ModuleRecord` / `module.class_es_module`.
#[test]
fn inline_gates_frame_abi_modifiers_getenv_and_require_module_records() {
    let mut module = Module::new();
    let class_a = add_class(&mut module, "LModA;", ClassRole::ModuleRecord);
    let class_b = add_class(&mut module, "LModB;", ClassRole::ModuleRecord);

    let dep_sym = module.sym.intern("./dep");
    let rec_a = module.add_module_record(ModuleRecord {
        name: dep_sym,
        owner_class: Some(class_a),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule {
            imports: Vec::new(),
            exports: Vec::new(),
            module_requests: vec![ModuleRequest {
                specifier: dep_sym,
                lazy: false,
            }],
        }),
    });
    let rec_b = module.add_module_record(ModuleRecord {
        name: dep_sym,
        owner_class: Some(class_b),
        entry_func: None,
        kind: ModuleRecordKind::Cjs { module_id: Some(1) },
    });
    assert_eq!(module.classes[class_a.index()].module_record, Some(rec_a));
    assert_eq!(module.classes[class_b.index()].module_record, Some(rec_b));
    assert!(module.class_es_module(class_a).is_some());
    assert!(module.class_es_module(class_b).is_none());

    // 1) Non-static callee with explicit `FrameAbi::from_call_type_bits(0)` -> inlines!
    let g_explicit_abi = add_func_in_class(
        &mut module,
        class_a,
        "g_explicit_abi",
        Modifiers::NONE,
        FrameAbi::from_call_type_bits(0),
    );
    {
        let mut b = V2Builder::new(&mut module, g_explicit_abi);
        let x = b.create_param();
        b.emit_void(Op::Return { value: Some(x) });
    }

    // 2) Non-static callee with unannotated `FrameAbi::DYNAMIC_DEFAULT` -> `CallTypeUnknown`.
    let g_unknown_abi = add_func_in_class(
        &mut module,
        class_a,
        "g_unknown_abi",
        Modifiers::NONE,
        FrameAbi::DYNAMIC_DEFAULT,
    );
    {
        let mut b = V2Builder::new(&mut module, g_unknown_abi);
        for _ in 0..4 {
            b.create_param();
        }
        let x = b.module.functions[g_unknown_abi.index()].params[3];
        b.emit_void(Op::Return { value: Some(x) });
    }

    // 3) Direct `Op::GetEnv` in callee -> `CalleeUsesLexEnv`.
    let g_getenv = add_func_in_class(
        &mut module,
        class_a,
        "g_getenv",
        Modifiers::STATIC,
        FrameAbi::from_call_type_bits(0),
    );
    {
        let mut b = V2Builder::new(&mut module, g_getenv);
        let env_v = b.emit_val(Op::GetEnv {
            env: EnvBase::Current,
            level: 0,
        });
        b.emit_void(Op::Return { value: Some(env_v) });
    }

    // 4) Nested closure whose body uses `Op::GetEnv { env: EnvBase::Value(..), level: 0 }` -> `CalleeDefinesClosure`.
    let nested_getenv = add_func_in_class(
        &mut module,
        class_a,
        "nested_getenv",
        Modifiers::NONE,
        FrameAbi::HERMES_DEFAULT,
    );
    {
        let mut b = V2Builder::new(&mut module, nested_getenv);
        let _this = b.create_param();
        let outer = b.create_param();
        let env_v = b.emit_val(Op::GetEnv {
            env: EnvBase::Value(outer),
            level: 0,
        });
        b.emit_void(Op::Return { value: Some(env_v) });
    }
    let g_nested_getenv = add_func_in_class(
        &mut module,
        class_a,
        "g_nested_getenv",
        Modifiers::STATIC,
        FrameAbi::from_call_type_bits(0),
    );
    {
        let mut b = V2Builder::new(&mut module, g_nested_getenv);
        let df = b.emit_val(Op::DefineFunc {
            body: nested_getenv,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        });
        let cl = b.emit_val(Op::AllocClosure { func: df });
        b.emit_void(Op::Return { value: Some(cl) });
    }

    // 5) Same-module `Op::RequireModule` -> inlines!
    let g_req_same = add_func_in_class(
        &mut module,
        class_a,
        "g_req_same",
        Modifiers::STATIC,
        FrameAbi::from_call_type_bits(0),
    );
    {
        let mut b = V2Builder::new(&mut module, g_req_same);
        let spec_c = b.konst(Const::String(dep_sym));
        let spec_v = b.emit_val(Op::LoadConst(spec_c));
        let m = b.emit_val(Op::RequireModule { specifier: spec_v });
        b.emit_void(Op::Return { value: Some(m) });
    }

    // 6) Cross-module `Op::RequireModule` (`class_b` != `class_a`) -> `CalleeForeignValue`!
    let g_req_cross = add_func_in_class(
        &mut module,
        class_b,
        "g_req_cross",
        Modifiers::STATIC,
        FrameAbi::from_call_type_bits(0),
    );
    {
        let mut b = V2Builder::new(&mut module, g_req_cross);
        let spec_c = b.konst(Const::String(dep_sym));
        let spec_v = b.emit_val(Op::LoadConst(spec_c));
        let m = b.emit_val(Op::RequireModule { specifier: spec_v });
        b.emit_void(Op::Return { value: Some(m) });
    }

    // 7) `Modifiers::CONCURRENT` and `Modifiers::SENDABLE` -> `CalleeKind`!
    let g_conc = add_func_in_class(
        &mut module,
        class_a,
        "g_conc",
        Modifiers::STATIC | Modifiers::CONCURRENT,
        FrameAbi::from_call_type_bits(0),
    );
    {
        let mut b = V2Builder::new(&mut module, g_conc);
        let v = b.emit_number(1.0);
        b.emit_void(Op::Return { value: Some(v) });
    }
    let g_send = add_func_in_class(
        &mut module,
        class_a,
        "g_send",
        Modifiers::STATIC | Modifiers::SENDABLE,
        FrameAbi::from_call_type_bits(0),
    );
    {
        let mut b = V2Builder::new(&mut module, g_send);
        let v = b.emit_number(2.0);
        b.emit_void(Op::Return { value: Some(v) });
    }

    let caller = add_func_in_class(
        &mut module,
        class_a,
        "caller",
        Modifiers::STATIC,
        FrameAbi::DYNAMIC_DEFAULT,
    );
    {
        let mut b = V2Builder::new(&mut module, caller);
        let arg = b.emit_number(9.0);
        let mut last = None;
        for target in [
            g_explicit_abi,
            g_unknown_abi,
            g_getenv,
            g_nested_getenv,
            g_req_same,
            g_req_cross,
            g_conc,
            g_send,
        ] {
            let df = b.emit_val(Op::DefineFunc {
                body: target,
                env: EnvBase::Current,
                captures: Vec::new(),
                length: 1,
            });
            let cl = b.emit_val(Op::AllocClosure { func: df });
            last = Some(b.emit_val(Op::Call {
                callee: cl,
                this: None,
                args: vec![arg],
                kind: CallKind::Dynamic,
            }));
        }
        b.emit_void(Op::Return { value: last });
    }
    verify_ok(&module);

    let report = inline_module(&mut module, &InlinePolicy::default());
    verify_ok(&module);
    assert_eq!(
        report.sites_inlined, 2,
        "g_explicit_abi and g_req_same must inline: {report:?}"
    );
    assert_eq!(report.skips.get(&SkipReason::CallTypeUnknown), Some(&1));
    assert_eq!(report.skips.get(&SkipReason::CalleeUsesLexEnv), Some(&1));
    assert_eq!(
        report.skips.get(&SkipReason::CalleeDefinesClosure),
        Some(&1)
    );
    assert_eq!(report.skips.get(&SkipReason::CalleeForeignValue), Some(&1));
    assert_eq!(report.skips.get(&SkipReason::CalleeKind), Some(&2));
}

/// 5 (`P3-1` — `Op::Switch` `ic8` inline-cache slot budget): each `Switch`
///   `case` lowers to a `Stricteq(ic8, disc_reg)` consuming 1 8-bit IC slot
///   (`sw.cases.len()` total). Even when `callee.inst_count == 5 <= 64`, a
///   254-case `Op::Switch` (`1` `DefineFunc` + `254` `Switch` cases = `255 > 254`
///   `MAX_CALLER_IC8_SLOTS`) must be skipped with `SkipReason::CallerBudgetExhausted`,
///   whereas a 253-case `Op::Switch` (`1 + 253 == 254 <= 254`) inlines cleanly.
#[test]
fn inline_counts_switch_cases_toward_ic8_slot_budget() {
    for (num_cases, expect_inlined) in [(254usize, false), (253usize, true)] {
        let mut module = Module::new();
        let cid = add_class(&mut module, "LMain;", ClassRole::Global);

        let callee = add_func_in_class(
            &mut module,
            cid,
            "big_switch",
            Modifiers::STATIC,
            FrameAbi::from_call_type_bits(0),
        );
        {
            let mut b = V2Builder::new(&mut module, callee);
            let disc = b.create_param();
            let entry = b.entry();
            let hit_bb = b.create_block();
            let def_bb = b.create_block();
            b.add_predecessor(hit_bb, entry);
            b.add_predecessor(def_bb, entry);

            let mut cases = Vec::with_capacity(num_cases);
            for i in 0..num_cases {
                let c = b.konst(Const::Int32(i as u32));
                cases.push((c, hit_bb));
            }
            b.emit_void(Op::Switch(Box::new(SwitchData {
                discriminant: disc,
                cases,
                default_dest: def_bb,
            })));

            b.set_insert_block(hit_bb);
            let one = b.emit_number(1.0);
            b.emit_void(Op::Return { value: Some(one) });

            b.set_insert_block(def_bb);
            let zero = b.emit_number(0.0);
            b.emit_void(Op::Return { value: Some(zero) });
        }

        let caller = add_func_in_class(
            &mut module,
            cid,
            "entry",
            Modifiers::STATIC,
            FrameAbi::DYNAMIC_DEFAULT,
        );
        {
            let mut b = V2Builder::new(&mut module, caller);
            let x = b.create_param();
            let df = b.emit_val(Op::DefineFunc {
                body: callee,
                env: EnvBase::Current,
                captures: Vec::new(),
                length: 1,
            });
            let cl = b.emit_val(Op::AllocClosure { func: df });
            let res = b.emit_val(Op::Call {
                callee: cl,
                this: None,
                args: vec![x],
                kind: CallKind::Dynamic,
            });
            b.emit_void(Op::Return { value: Some(res) });
        }
        verify_ok(&module);

        let report = inline_module(&mut module, &InlinePolicy::default());
        verify_ok(&module);
        if expect_inlined {
            assert_eq!(
                report.sites_inlined, 1,
                "num_cases={num_cases} (total ic8 = 254) must fit in budget: {report:?}"
            );
        } else {
            assert_eq!(
                report.sites_inlined, 0,
                "num_cases={num_cases} (total ic8 = 255 > 254) must skip: {report:?}"
            );
            assert_eq!(
                report.skips.get(&SkipReason::CallerBudgetExhausted),
                Some(&1),
                "expected CallerBudgetExhausted for num_cases={num_cases}: {report:?}"
            );
        }
    }
}
