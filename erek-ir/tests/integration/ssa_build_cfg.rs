//! Integration tests for `erek_ir::ssa_build::cfg` and `erek_ir::ssa_build::arenas`:
//! leader partitioning, multi-arm switch deduplication, `R2-C2` throwing-aware
//! `try` boundary splitting, `R2-C1` handler-liveness pre-write splitting
//! (both accumulator-seeded and `Catch`-dest-reg-seeded handlers), `CfgError`
//! bounds validation, `LocalArenas`, `emit_inst`, and `shrink_function_data`.

use erek_ir::ssa_build::{
    CfgError, CfgInsn, InsnControl, IrArenas, LocalArenas, RawCatch, RawTryBlock, RegOrAcc,
    build_raw_cfg, emit_inst, shrink_function_data,
};
use erek_ir::{
    Block, BlockId, Catch, ClassId, ColumnEntry, Const, DebugData, Edge, EdgeKind, FunctionData,
    FunctionKind, LineEntry, LocalName, LocalScope, Module, Op, Sym, TryRegion, Ty, Value,
    ValueDef, ValueId,
};

/// Neutral synthetic VM instruction covering both accumulator+register and
/// pure-register bytecode patterns.
#[derive(Clone, Debug)]
enum TestInsn {
    /// Pure non-throwing nop / fallthrough.
    Nop,
    /// Non-throwing load into `Acc`.
    LoadConstAcc,
    /// Non-throwing store `Acc -> Reg(dst)` (reads `Acc`, writes `Reg(dst)`).
    StoreAcc(u16),
    /// Non-throwing load `Reg(src) -> Acc` (reads `Reg(src)`, writes `Acc`).
    LoadRegAcc(u16),
    /// Non-throwing register move `Reg(src) -> Reg(dst)`.
    MovReg { dst: u16, src: u16 },
    /// Throwing call writing `Acc` (`reads` optional regs).
    ThrowCallAcc { reads: Vec<u16> },
    /// Throwing call writing `Reg(dst)` (`reads` regs).
    ThrowCallReg { dst: u16, reads: Vec<u16> },
    /// Explicit handler-entry `Catch { dst }` instruction (`is_handler_exc_seed_write == true`).
    CatchReg { dst: u16, marked_may_throw: bool },
    /// Unconditional jump to `target`.
    Jmp(usize),
    /// Conditional jump reading `Acc` (`may_throw = false`).
    CondJmpAcc(usize),
    /// Conditional jump reading `Reg(cond)` (`may_throw = false`).
    CondJmpReg { cond: u16, target: usize },
    /// Multi-arm switch reading `Reg(disc)`.
    Switch {
        disc: u16,
        default_target: usize,
        case_targets: Vec<usize>,
    },
    /// Terminal return reading `Acc`.
    RetAcc,
    /// Terminal return reading `Reg(src)`.
    RetReg(u16),
    /// Terminal return with no operands.
    RetVoid,
    /// Terminal throw reading `Acc` (`may_throw = true`).
    ThrowAcc,
    /// Terminal throw reading `Reg(src)` (`may_throw = true`).
    ThrowReg(u16),
}

impl CfgInsn for TestInsn {
    fn control(&self, _pc: usize) -> InsnControl {
        match self {
            Self::Nop
            | Self::LoadConstAcc
            | Self::StoreAcc(_)
            | Self::LoadRegAcc(_)
            | Self::MovReg { .. }
            | Self::ThrowCallAcc { .. }
            | Self::ThrowCallReg { .. }
            | Self::CatchReg { .. } => InsnControl::Fallthrough,
            Self::Jmp(target) => InsnControl::Jump {
                target: *target,
                conditional: false,
            },
            Self::CondJmpAcc(target) | Self::CondJmpReg { target, .. } => InsnControl::Jump {
                target: *target,
                conditional: true,
            },
            Self::Switch {
                default_target,
                case_targets,
                ..
            } => InsnControl::Switch {
                default_target: *default_target,
                case_targets: case_targets.clone(),
            },
            Self::RetAcc | Self::RetReg(_) | Self::RetVoid | Self::ThrowAcc | Self::ThrowReg(_) => {
                InsnControl::Terminal
            }
        }
    }

    fn may_throw_ir(&self) -> bool {
        match self {
            Self::ThrowCallAcc { .. }
            | Self::ThrowCallReg { .. }
            | Self::ThrowAcc
            | Self::ThrowReg(_) => true,
            Self::CatchReg {
                marked_may_throw, ..
            } => *marked_may_throw,
            Self::Nop
            | Self::LoadConstAcc
            | Self::StoreAcc(_)
            | Self::LoadRegAcc(_)
            | Self::MovReg { .. }
            | Self::Jmp(_)
            | Self::CondJmpAcc(_)
            | Self::CondJmpReg { .. }
            | Self::Switch { .. }
            | Self::RetAcc
            | Self::RetReg(_)
            | Self::RetVoid => false,
        }
    }

    fn for_each_loc_read<F: FnMut(RegOrAcc)>(&self, mut f: F) {
        match self {
            Self::Nop
            | Self::LoadConstAcc
            | Self::CatchReg { .. }
            | Self::Jmp(_)
            | Self::RetVoid => {}
            Self::StoreAcc(_) | Self::CondJmpAcc(_) | Self::RetAcc | Self::ThrowAcc => {
                f(RegOrAcc::Acc);
            }
            Self::LoadRegAcc(r)
            | Self::MovReg { src: r, .. }
            | Self::CondJmpReg { cond: r, .. }
            | Self::Switch { disc: r, .. }
            | Self::RetReg(r)
            | Self::ThrowReg(r) => f(RegOrAcc::Reg(*r)),
            Self::ThrowCallAcc { reads } | Self::ThrowCallReg { reads, .. } => {
                for &r in reads {
                    f(RegOrAcc::Reg(r));
                }
            }
        }
    }

    fn for_each_loc_write<F: FnMut(RegOrAcc)>(&self, mut f: F) {
        match self {
            Self::LoadConstAcc | Self::LoadRegAcc(_) | Self::ThrowCallAcc { .. } => {
                f(RegOrAcc::Acc);
            }
            Self::StoreAcc(dst)
            | Self::MovReg { dst, .. }
            | Self::ThrowCallReg { dst, .. }
            | Self::CatchReg { dst, .. } => {
                f(RegOrAcc::Reg(*dst));
            }
            Self::Nop
            | Self::Jmp(_)
            | Self::CondJmpAcc(_)
            | Self::CondJmpReg { .. }
            | Self::Switch { .. }
            | Self::RetAcc
            | Self::RetReg(_)
            | Self::RetVoid
            | Self::ThrowAcc
            | Self::ThrowReg(_) => {}
        }
    }

    fn is_handler_exc_seed_write(&self) -> bool {
        matches!(self, Self::CatchReg { .. })
    }
}

#[test]
fn straight_line_diamond_and_unconditional_jump_partition() {
    // Straight-line block `[0..3)`.
    let linear = [
        TestInsn::LoadConstAcc,
        TestInsn::StoreAcc(0),
        TestInsn::RetAcc,
    ];
    let cfg = build_raw_cfg(&linear, &[]).unwrap();
    assert_eq!(cfg.blocks.len(), 1);
    assert_eq!((cfg.blocks[0].start, cfg.blocks[0].end), (0, 3));
    assert!(cfg.blocks[0].succs.is_empty());

    // Diamond: b0 `[0..2)` -> b2 (`target = 4`) & b1 (`fall = 2`), joining at b3 (`5`).
    let diamond = [
        TestInsn::LoadConstAcc,  // 0
        TestInsn::CondJmpAcc(4), // 1 -> true: 4, fall: 2
        TestInsn::StoreAcc(0),   // 2
        TestInsn::Jmp(5),        // 3 -> 5
        TestInsn::StoreAcc(1),   // 4 (fallthrough -> 5)
        TestInsn::RetVoid,       // 5 (join)
    ];
    let d_cfg = build_raw_cfg(&diamond, &[]).unwrap();
    assert_eq!(d_cfg.blocks.len(), 4);
    assert_eq!(d_cfg.blocks[0].succs, vec![2, 1]);
    assert_eq!(d_cfg.blocks[1].succs, vec![3]);
    assert_eq!(d_cfg.blocks[2].succs, vec![3]);
    assert!(d_cfg.blocks[3].succs.is_empty());

    // Degenerate conditional jump targeting its own fall-through (`target == pc + 1`)
    // deduplicates `RawBlock::succs`.
    let degen = [TestInsn::CondJmpAcc(1), TestInsn::RetVoid];
    let degen_cfg = build_raw_cfg(&degen, &[]).unwrap();
    assert_eq!(degen_cfg.blocks.len(), 2);
    assert_eq!(degen_cfg.blocks[0].succs, vec![1]);
}

#[test]
fn natural_loop_and_irreducible_loop_partition() {
    // Natural loop with back-edge to header at pc 1 and self-backedge to pc 0.
    let nat_loop = [
        TestInsn::LoadConstAcc, // 0 -> 1
        TestInsn::ThrowCallReg {
            dst: 0,
            reads: vec![],
        }, // 1 (loop header)
        TestInsn::CondJmpReg { cond: 0, target: 1 }, // 2 -> 1 or 3
        TestInsn::RetReg(0),    // 3
    ];
    let l_cfg = build_raw_cfg(&nat_loop, &[]).unwrap();
    assert_eq!(l_cfg.blocks.len(), 3);
    assert_eq!((l_cfg.blocks[0].start, l_cfg.blocks[0].end), (0, 1));
    assert_eq!(l_cfg.blocks[0].succs, vec![1]);
    assert_eq!((l_cfg.blocks[1].start, l_cfg.blocks[1].end), (1, 3));
    assert_eq!(l_cfg.blocks[1].succs, vec![1, 2]);
    assert!(l_cfg.blocks[2].succs.is_empty());

    // Irreducible two-entry loop: entry conditionally jumps into either header A (pc 1)
    // or header B (pc 3), and A <-> B branch to each other before exiting to pc 5.
    let irred = [
        TestInsn::CondJmpReg { cond: 0, target: 3 }, // 0 -> B(3) or A(1)
        TestInsn::Nop,                               // 1 (A)
        TestInsn::CondJmpReg { cond: 1, target: 3 }, // 2 -> B(3) or B(3)? wait: fallthrough is 3, jump to 5!
        TestInsn::Nop,                               // 3 (B)
        TestInsn::CondJmpReg { cond: 2, target: 1 }, // 4 -> A(1) or exit(5)
        TestInsn::RetVoid,                           // 5 (exit)
    ];
    let mut irred_fixed = irred;
    irred_fixed[2] = TestInsn::CondJmpReg { cond: 1, target: 5 };
    let i_cfg = build_raw_cfg(&irred_fixed, &[]).unwrap();
    assert_eq!(i_cfg.blocks.len(), 4);
    assert_eq!(i_cfg.blocks[0].succs, vec![2, 1]); // entry -> B, A
    assert_eq!(i_cfg.blocks[1].succs, vec![3, 2]); // A -> exit, B
    assert_eq!(i_cfg.blocks[2].succs, vec![1, 3]); // B -> A, exit
    assert!(i_cfg.blocks[3].succs.is_empty());
}

#[test]
fn multi_arm_switch_deduplicates_in_encounter_order_including_large_tables() {
    // Small switch with duplicate case arms and default matching an existing arm.
    let small_sw = [
        TestInsn::Switch {
            disc: 0,
            default_target: 2,
            case_targets: vec![3, 1, 3, 2, 1],
        }, // 0
        TestInsn::RetReg(1), // 1 -> block 1
        TestInsn::RetReg(2), // 2 -> block 2
        TestInsn::RetReg(3), // 3 -> block 3
    ];
    let cfg = build_raw_cfg(&small_sw, &[]).unwrap();
    assert_eq!(cfg.blocks.len(), 4);
    // Encounter order across `case_targets` then `default_target`: pc 3 (b3), pc 1 (b1), pc 2 (b2).
    assert_eq!(cfg.blocks[0].succs, vec![3, 1, 2]);

    // Large switch (`40` distinct targets + repeated duplicates -> exercises `>= 32` `HashSet` spill).
    let mut large_insns = Vec::with_capacity(42);
    let mut cases = Vec::new();
    for t in (1..=40).rev() {
        cases.push(t);
        cases.push(t); // duplicate every arm
    }
    large_insns.push(TestInsn::Switch {
        disc: 0,
        default_target: 20, // already visited
        case_targets: cases,
    });
    for i in 1..=40 {
        large_insns.push(TestInsn::RetReg(i as u16));
    }
    let l_cfg = build_raw_cfg(&large_insns, &[]).unwrap();
    assert_eq!(l_cfg.blocks.len(), 41);
    let expected: Vec<usize> = (1..=40).rev().collect();
    assert_eq!(l_cfg.blocks[0].succs, expected);
}

#[test]
fn r2_c2_mid_block_try_start_and_try_end_splitting() {
    // 1. Throwing prefix before `try_start` AND throwing suffix after `try_end` -> splits BOTH!
    let throwing_neighbors = [
        TestInsn::ThrowCallAcc { reads: vec![] }, // 0 (outside try, may_throw -> forces split at try_start=1)
        TestInsn::ThrowCallAcc { reads: vec![] }, // 1 (inside try [1..2))
        TestInsn::ThrowCallAcc { reads: vec![] }, // 2 (outside try, may_throw -> forces split at try_end=2)
        TestInsn::RetAcc,                         // 3
        TestInsn::RetVoid,                        // 4 (handler)
    ];
    let try_blocks = [RawTryBlock {
        start: 1,
        len: 1,
        catches: vec![RawCatch {
            handler: 4,
            len: Some(1),
        }],
    }];
    let cfg = build_raw_cfg(&throwing_neighbors, &try_blocks).unwrap();
    assert_eq!(cfg.blocks.len(), 4);
    assert_eq!((cfg.blocks[0].start, cfg.blocks[0].end), (0, 1));
    assert!(cfg.blocks[0].catch_succs.is_empty());
    assert_eq!((cfg.blocks[1].start, cfg.blocks[1].end), (1, 2));
    assert_eq!(cfg.blocks[1].catch_succs, vec![3]);
    assert_eq!((cfg.blocks[2].start, cfg.blocks[2].end), (2, 4));
    assert!(cfg.blocks[2].catch_succs.is_empty());

    // 2. Non-throwing prefix before `try_start` and pure `Jmp` back-edge at `try_end` -> stays merged!
    let pure_neighbors = [
        TestInsn::LoadConstAcc,                   // 0 (non-throwing prefix)
        TestInsn::ThrowCallAcc { reads: vec![] }, // 1 (try [1..2))
        TestInsn::Jmp(0),                         // 2 (pure jump at try_end = 2)
        TestInsn::RetVoid,                        // 3 (handler)
    ];
    let pure_try = [RawTryBlock {
        start: 1,
        len: 1,
        catches: vec![RawCatch {
            handler: 3,
            len: Some(1),
        }],
    }];
    let p_cfg = build_raw_cfg(&pure_neighbors, &pure_try).unwrap();
    assert_eq!(p_cfg.blocks.len(), 2);
    assert_eq!((p_cfg.blocks[0].start, p_cfg.blocks[0].end), (0, 3));
    assert_eq!(p_cfg.blocks[0].succs, vec![0]);
    assert_eq!(p_cfg.blocks[0].catch_succs, vec![1]);
}

#[test]
fn r2_c1_acc_seeded_handler_splits_only_handler_live_registers() {
    // Accumulator-seeded handler (`pc 6..10`):
    // - `StoreAcc(0)` reads `Acc` (exception seed!) and kills `Reg(0)`;
    // - `LoadRegAcc(2)` reads `Reg(2)` (`Reg(2)` IS handler-live!);
    // - `Reg(1)` and `Reg(3)` are dead at handler entry.
    let make = |tail_reg: u16| {
        vec![
            TestInsn::LoadConstAcc,                   // 0 (non-throwing)
            TestInsn::StoreAcc(2),                    // 1 (before any may_throw -> MUST NOT split!)
            TestInsn::ThrowCallAcc { reads: vec![] }, // 2 (may_throw, writes Acc)
            TestInsn::StoreAcc(0), // 3 (Reg(0) killed at handler -> MUST NOT split!)
            TestInsn::ThrowCallAcc { reads: vec![] }, // 4 (may_throw, writes Acc -> MUST NOT split!)
            TestInsn::StoreAcc(tail_reg),             // 5 (splits iff tail_reg == 2!)
            TestInsn::RetAcc,                         // 6
            // Handler at pc 7:
            TestInsn::StoreAcc(0),   // 7 (reads Acc, kills Reg(0))
            TestInsn::LoadRegAcc(2), // 8 (reads Reg(2))
            TestInsn::ThrowAcc,      // 9
        ]
    };
    let tries = [RawTryBlock {
        start: 0,
        len: 7,
        catches: vec![RawCatch {
            handler: 7,
            len: Some(3),
        }],
    }];

    // Dead `Reg(1)`: zero splits inside `[0..7)`!
    let dead_cfg = build_raw_cfg(&make(1), &tries).unwrap();
    assert_eq!(dead_cfg.blocks.len(), 2);
    assert_eq!((dead_cfg.blocks[0].start, dead_cfg.blocks[0].end), (0, 7));

    // Handler-live `Reg(2)`: splits strictly at `pc = 5` (`[0..5)` and `[5..7)`),
    // NOT at `pc = 1` (pre-throw), `pc = 3` (killed `Reg(0)`), or `pc = 4` (`Acc` write)!
    let live_cfg = build_raw_cfg(&make(2), &tries).unwrap();
    assert_eq!(live_cfg.blocks.len(), 3);
    assert_eq!((live_cfg.blocks[0].start, live_cfg.blocks[0].end), (0, 5));
    assert_eq!((live_cfg.blocks[1].start, live_cfg.blocks[1].end), (5, 7));
    assert_eq!((live_cfg.blocks[2].start, live_cfg.blocks[2].end), (7, 10));
}

#[test]
fn r2_c1_catch_dest_reg_seeded_handler_kills_catch_reg_and_splits_live_reg() {
    // Pure-register handler (`len: None`) with nested outer handler:
    // - Inner handler (`pc 6`) begins with `CatchReg { dst: 0, marked_may_throw: true }`
    //   (verifying `is_handler_exc_seed_write()` kills `Reg(0)` in both `kill` and
    //   `pre_throw_kill` even when nested under an outer handler at `pc 9` that reads `Reg(0)`!).
    // - Inner handler also reads `Reg(2)` (`live_in = {Reg(2)}`).
    let insns = [
        TestInsn::MovReg { dst: 2, src: 4 }, // 0 (pre-throw write -> no split)
        TestInsn::ThrowCallReg {
            dst: 0,
            reads: vec![],
        }, // 1 (writes Reg(0), killed by CatchReg(0) -> no split)
        TestInsn::MovReg { dst: 0, src: 4 }, // 2 (writes Reg(0) after throw -> STILL no split!)
        TestInsn::ThrowCallReg {
            dst: 2,
            reads: vec![],
        }, // 3 (writes live Reg(2) after pc 1 throw -> SPLITS at 3, AND re-arms seen_may_throw!)
        TestInsn::MovReg { dst: 2, src: 4 }, // 4 (writes live Reg(2) after pc 3 throw -> SPLITS at 4!)
        TestInsn::RetReg(2),                 // 5
        // Inner handler (pc 6..9), covered by outer try `[6..9)` -> pc 9:
        TestInsn::CatchReg {
            dst: 0,
            marked_may_throw: true,
        }, // 6 (seeds/kills Reg(0))
        TestInsn::ThrowCallReg {
            dst: 1,
            reads: vec![0, 2],
        }, // 7 (reads Reg(0) & Reg(2), may throw to outer handler)
        TestInsn::RetReg(1), // 8
        // Outer handler (pc 9..11): reads Reg(0) to test `pre_throw_kill` on inner CatchReg!
        TestInsn::CatchReg {
            dst: 5,
            marked_may_throw: false,
        }, // 9
        TestInsn::ThrowReg(0), // 10 (reads Reg(0) and rethrows)
    ];
    let tries = [
        RawTryBlock {
            start: 0,
            len: 6,
            catches: vec![RawCatch {
                handler: 6,
                len: None,
            }],
        },
        RawTryBlock {
            start: 6,
            len: 3,
            catches: vec![RawCatch {
                handler: 9,
                len: None,
            }],
        },
    ];

    let cfg = build_raw_cfg(&insns, &tries).unwrap();
    let ranges: Vec<(usize, usize)> = cfg.blocks.iter().map(|b| (b.start, b.end)).collect();
    assert_eq!(ranges, vec![(0, 3), (3, 4), (4, 6), (6, 9), (9, 11)]);
    assert_eq!(cfg.blocks[0].catch_succs, vec![3]);
    assert_eq!(cfg.blocks[1].catch_succs, vec![3]);
    assert_eq!(cfg.blocks[2].catch_succs, vec![3]);
    assert_eq!(cfg.blocks[3].catch_succs, vec![4]);
    assert!(cfg.blocks[4].catch_succs.is_empty());
}

#[test]
fn all_five_cfg_error_bounds_variants_are_reported() {
    // 1. EmptyBytecode
    assert_eq!(
        build_raw_cfg::<TestInsn>(&[], &[]).unwrap_err(),
        CfgError::EmptyBytecode
    );

    // 2. JumpTargetOutOfBounds (Jump, Switch default, Switch case)
    assert_eq!(
        build_raw_cfg(&[TestInsn::Jmp(5)], &[]).unwrap_err(),
        CfgError::JumpTargetOutOfBounds {
            pc: 0,
            target: 5,
            len: 1,
        }
    );
    assert_eq!(
        build_raw_cfg(
            &[TestInsn::Switch {
                disc: 0,
                default_target: 2,
                case_targets: vec![0],
            }],
            &[],
        )
        .unwrap_err(),
        CfgError::JumpTargetOutOfBounds {
            pc: 0,
            target: 2,
            len: 1,
        }
    );
    assert_eq!(
        build_raw_cfg(
            &[TestInsn::Switch {
                disc: 0,
                default_target: 0,
                case_targets: vec![0, 9],
            }],
            &[],
        )
        .unwrap_err(),
        CfgError::JumpTargetOutOfBounds {
            pc: 0,
            target: 9,
            len: 1,
        }
    );

    // 3. FallthroughOutOfBounds (Fallthrough and conditional Jump at end)
    assert_eq!(
        build_raw_cfg(&[TestInsn::Nop], &[]).unwrap_err(),
        CfgError::FallthroughOutOfBounds { pc: 0, len: 1 }
    );
    assert_eq!(
        build_raw_cfg(&[TestInsn::CondJmpAcc(0)], &[]).unwrap_err(),
        CfgError::FallthroughOutOfBounds { pc: 0, len: 1 }
    );

    // 4. TryRangeOutOfBounds (range past end + u32::MAX overflow)
    let valid_code = [TestInsn::LoadConstAcc, TestInsn::RetAcc];
    assert_eq!(
        build_raw_cfg(
            &valid_code,
            &[RawTryBlock {
                start: 1,
                len: 2,
                catches: vec![],
            }],
        )
        .unwrap_err(),
        CfgError::TryRangeOutOfBounds {
            start: 1,
            len: 2,
            bytecode_len: 2,
        }
    );
    assert_eq!(
        build_raw_cfg(
            &valid_code,
            &[RawTryBlock {
                start: 1,
                len: u32::MAX,
                catches: vec![],
            }],
        )
        .unwrap_err(),
        CfgError::TryRangeOutOfBounds {
            start: 1,
            len: u32::MAX,
            bytecode_len: 2,
        }
    );

    // 5. CatchRangeOutOfBounds (`len: Some(...)` and `len: None`)
    let err_some = build_raw_cfg(
        &valid_code,
        &[RawTryBlock {
            start: 0,
            len: 1,
            catches: vec![RawCatch {
                handler: 1,
                len: Some(2),
            }],
        }],
    )
    .unwrap_err();
    assert_eq!(
        err_some,
        CfgError::CatchRangeOutOfBounds {
            handler: 1,
            len: Some(2),
            bytecode_len: 2,
        }
    );
    assert!(err_some.to_string().contains("[1..1+2)"));

    let err_none = build_raw_cfg(
        &valid_code,
        &[RawTryBlock {
            start: 0,
            len: 1,
            catches: vec![RawCatch {
                handler: 2,
                len: None,
            }],
        }],
    )
    .unwrap_err();
    assert_eq!(
        err_none,
        CfgError::CatchRangeOutOfBounds {
            handler: 2,
            len: None,
            bytecode_len: 2,
        }
    );
    assert!(err_none.to_string().contains("@2"));
}

#[test]
fn local_arenas_emit_inst_phi_prefix_and_shrink_function_data() {
    let mut arenas = LocalArenas::with_capacity(8, 16, 16);
    assert!(arenas.blocks().is_empty());
    assert!(arenas.insts().is_empty());
    assert!(arenas.values().is_empty());

    let b0 = BlockId::new(0);
    arenas.blocks_mut().push(Block {
        insts: Vec::with_capacity(32),
        preds: Vec::with_capacity(16),
    });
    arenas.blocks_mut()[0].preds.push(Edge {
        from: b0,
        kind: EdgeKind::Normal,
    });

    let mut module = Module::new();
    let cid = module.consts.intern(Const::Bool(true));

    // Emit a non-phi first, then two late phis: phis must stay at the leading prefix
    // in insertion order (`[phi0, phi1, load_const, ret]`).
    let (lc_iid, lc_val) = emit_inst(&mut arenas, b0, Op::LoadConst(cid), None);
    let v_lc = lc_val.unwrap();
    let (phi0_iid, phi0_val) = emit_inst(
        &mut arenas,
        b0,
        Op::Phi {
            entries: vec![(
                Edge {
                    from: b0,
                    kind: EdgeKind::Normal,
                },
                v_lc,
            )],
        },
        None,
    );
    let (phi1_iid, _) = emit_inst(
        &mut arenas,
        b0,
        Op::Phi {
            entries: vec![(
                Edge {
                    from: b0,
                    kind: EdgeKind::Normal,
                },
                phi0_val.unwrap(),
            )],
        },
        None,
    );
    let (ret_iid, ret_val) = emit_inst(&mut arenas, b0, Op::Return { value: Some(v_lc) }, None);
    assert!(ret_val.is_none());
    assert_eq!(
        arenas.blocks()[0].insts,
        vec![phi0_iid, phi1_iid, lc_iid, ret_iid]
    );

    // Exercise `shrink_function_data` across all owned vectors + debug + try_regions.
    let mut fd = FunctionData::new(ClassId::new(0), Sym::new(0), FunctionKind::Function);
    fd.params = Vec::with_capacity(16);
    fd.params.push(ValueId::new(0));
    fd.frame_init_consts = Vec::with_capacity(8);
    fd.blocks = Vec::with_capacity(8);
    fd.blocks.push(b0);
    let mut prot = Vec::with_capacity(8);
    prot.push(b0);
    let mut catches = Vec::with_capacity(8);
    catches.push(Catch {
        handler: b0,
        exception: ValueId::new(0),
        type_class: None,
    });
    fd.try_regions = Vec::with_capacity(8);
    fd.try_regions.push(TryRegion {
        protected: prot,
        catches,
    });
    fd.annotations = Vec::with_capacity(8);
    let mut line_table = Vec::with_capacity(8);
    line_table.push(LineEntry {
        inst: lc_iid,
        line: 10,
    });
    let mut column_table = Vec::with_capacity(8);
    column_table.push(ColumnEntry {
        inst: lc_iid,
        column: 4,
    });
    let mut local_names = Vec::with_capacity(8);
    local_names.push(LocalName {
        name: Sym::new(0),
        ty: None,
        scope: Some(LocalScope {
            start: lc_iid,
            end: ret_iid,
        }),
    });
    fd.debug = Some(DebugData {
        source_file: None,
        source_code: None,
        line_table,
        column_table,
        local_names,
        param_names: Vec::with_capacity(8),
        scope_names: None,
    });

    let _ = arenas.values().len();
    arenas.values_mut().push(Value {
        def: ValueDef::Param(0),
        ty: Ty::Any,
    });
    shrink_function_data(&mut fd, &mut arenas);
    assert_eq!(fd.params.capacity(), 1);
    assert_eq!(fd.blocks.capacity(), 1);
    assert_eq!(arenas.blocks()[0].insts.capacity(), 4);
    assert_eq!(arenas.blocks()[0].preds.capacity(), 1);
}
