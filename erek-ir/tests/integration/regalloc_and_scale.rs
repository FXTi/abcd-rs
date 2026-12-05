//! Integration and 256 KiB-stack scale tests for `erek_ir::regalloc` (`DomColorer`,
//! `N21` catch-handler phi pinning, `HandlerStorePlan`, `verify_coloring`, and `merge_try_block_ranges`).

use erek_ir::regalloc::{
    ColorConfig, ColoringConflict, DomColorer, RegAllocHooks, allocate_registers_with_hooks,
    count_colorable_values, count_colorable_values_with_hooks, merge_try_block_ranges,
    partition_handler_phi_stores, verify_coloring, verify_coloring_with_hooks,
};
use erek_ir::{
    BinOp, BlockId, CallKind, Catch, Dialect, Edge, EdgeKind, FrameAbi, FuncBuilder, FunctionKind,
    InstId, Module, Op, TryRegion, Ty, UnOp, ValueDef, ValueId, resolve_parallel_copies,
    verify_module,
};

#[test]
fn deep_2000_block_chain_diamond_and_try_catch_phi_colors_on_256_kib_stack() {
    let handle = std::thread::Builder::new()
        .name("regalloc-2000-256k".into())
        .stack_size(256 * 1024)
        .spawn(|| {
            let mut module = Module::new();
            let fname = module.sym.intern("deep_chain_diamond_try");
            let mut b = FuncBuilder::new(
                &mut module,
                fname,
                FunctionKind::Function,
                Dialect::DynamicEcma,
                FrameAbi::HERMES_DEFAULT,
                &[Ty::Any, Ty::Any, Ty::Any],
            );
            let p0 = b.param(0).expect("receiver");
            let p1 = b.param(1).expect("arg 0");
            let p2 = b.param(2).expect("arg 1");

            let entry = b.entry_block();
            // Create catch handler block up front so protected stages can wire Exceptional joins:
            let catch_bb = b.new_block();
            b.switch_to_block(catch_bb);
            let exc_param = b.exception_param(Ty::Any);

            b.switch_to_block(entry);
            let c_one = b.const_i32(1);
            let mut acc = b.emit_val(
                Op::BinaryOp {
                    op: BinOp::Add,
                    lhs: p1,
                    rhs: p2,
                },
                Ty::Any,
            );

            // Build >= 2,000 blocks mixing linear links, 2-way diamonds with normal Phis,
            // and throwing protected blocks feeding a multi-arm catch-handler Phi (`N21`).
            // 670 stages * 3 blocks (left, right, join) + entry + catch = 2,012 blocks!
            let mut protected_blocks: Vec<BlockId> = Vec::with_capacity(140);
            let mut handler_phi_arms: Vec<(Edge, ValueId)> = Vec::with_capacity(140);
            let mut cur_bb = entry;

            for step in 0..670u32 {
                let left_bb = b.new_block();
                let right_bb = b.new_block();
                let join_bb = b.new_block();

                b.switch_to_block(cur_bb);
                b.cond_branch(p1, left_bb, right_bb);

                b.switch_to_block(left_bb);
                let pre_throw_snap = if step % 5 == 0 {
                    // Non-throwing def in `left_bb` prior to any throwing op (`N45` split dominance):
                    Some(b.emit_val(Op::Mov { src: acc }, Ty::Any))
                } else {
                    None
                };
                let left_v = b.emit_val(
                    Op::BinaryOp {
                        op: BinOp::Add,
                        lhs: acc,
                        rhs: c_one,
                    },
                    Ty::Any,
                );
                if let Some(snap_v) = pre_throw_snap {
                    // Protected throwing call inside `left_bb` feeding `catch_bb` phi:
                    let _ = b.emit_val(
                        Op::Call {
                            kind: CallKind::Dynamic,
                            callee: p2,
                            this: Some(p0),
                            args: vec![left_v],
                        },
                        Ty::Any,
                    );
                    protected_blocks.push(left_bb);
                    handler_phi_arms.push((
                        Edge {
                            from: left_bb,
                            kind: EdgeKind::Exceptional,
                        },
                        snap_v,
                    ));
                }
                b.branch(join_bb);

                b.switch_to_block(right_bb);
                let right_v = b.emit_val(
                    Op::BinaryOp {
                        op: BinOp::Sub,
                        lhs: acc,
                        rhs: p2,
                    },
                    Ty::Any,
                );
                b.branch(join_bb);

                b.switch_to_block(join_bb);
                acc = b.emit_phi(vec![(left_bb, left_v), (right_bb, right_v)], Ty::Any);
                cur_bb = join_bb;
            }

            b.switch_to_block(cur_bb);
            b.ret(Some(acc));

            b.add_try_region(TryRegion {
                protected: protected_blocks.clone(),
                catches: vec![Catch {
                    handler: catch_bb,
                    exception: exc_param,
                    type_class: None,
                }],
            });

            b.switch_to_block(catch_bb);
            let caught_state = b.emit_phi_edges(handler_phi_arms, Ty::Any);
            let recovered = b.emit_val(
                Op::BinaryOp {
                    op: BinOp::Add,
                    lhs: caught_state,
                    rhs: exc_param,
                },
                Ty::Any,
            );
            b.ret(Some(recovered));

            let fid = b.finish();
            let func_block_count = module.func(fid).expect("func").blocks.len();
            assert!(
                func_block_count >= 2_000,
                "expected >= 2,000 blocks, got {func_block_count}"
            );
            assert!(verify_module(&module).is_ok());

            // 1. Register-VM preset (`first_alloc_color = 6`, `color_all_exception_params = true`):
            let reg_cfg = ColorConfig::register_vm(6, 65_536);
            let reg_res = DomColorer::allocate(&module, fid, &reg_cfg).expect("register_vm alloc");
            assert_eq!(verify_coloring(&module, fid, &reg_res, &reg_cfg), Ok(()));
            assert_eq!(reg_res.rpo.len(), func_block_count);
            assert_eq!(reg_res.handler_phi_stores.len(), protected_blocks.len());

            // Determinism check (`N20`): repeated run produces bit-identical colors & copies!
            let reg_res_2 =
                DomColorer::allocate(&module, fid, &reg_cfg).expect("second register_vm alloc");
            assert_eq!(reg_res.entry_consts, reg_res_2.entry_consts);
            assert_eq!(reg_res.handler_phi_stores, reg_res_2.handler_phi_stores);
            assert_eq!(reg_res.phi_copies, reg_res_2.phi_copies);
            assert_eq!(reg_res.store_plan, reg_res_2.store_plan);
            for &bb in &reg_res.rpo {
                if let Some(blk) = module.block(bb) {
                    for &iid in &blk.insts {
                        if let Some(v) = module.inst(iid).and_then(|i| i.result) {
                            assert_eq!(reg_res.color_of(v), reg_res_2.color_of(v));
                        }
                    }
                }
            }

            // Every normal-edge parallel copy bundle resolves cleanly without self-clobber:
            for copies in reg_res.phi_copies.values() {
                let slot_pairs: Vec<(u16, u16)> = copies
                    .iter()
                    .map(|&(s, d)| {
                        (
                            reg_res.color_of(s).expect("src colored"),
                            reg_res.color_of(d).expect("dst colored"),
                        )
                    })
                    .collect();
                assert!(resolve_parallel_copies(&slot_pairs, Some(65_530u16)).is_ok());
            }

            // 2. Accumulator-VM preset (`first_alloc_color = 0`, precolored high params, reserved window):
            let precolored = [(p0, 50u16), (p1, 51u16), (p2, 52u16)];
            let forbidden = [(0u16, 2u16)];
            let acc_cfg = ColorConfig::accumulator_vm(0xfff0, &precolored, &forbidden);
            let acc_res =
                DomColorer::allocate(&module, fid, &acc_cfg).expect("accumulator_vm alloc");
            assert_eq!(verify_coloring(&module, fid, &acc_res, &acc_cfg), Ok(()));
            assert_eq!(acc_res.color_of(p0), Some(50));
            assert_eq!(acc_res.color_of(p1), Some(51));
            assert_eq!(acc_res.color_of(p2), Some(52));
            assert_eq!(
                count_colorable_values(&module, fid, &reg_res.rpo, true),
                reg_res.allocation.len()
            );
            assert_eq!(
                count_colorable_values(&module, fid, &acc_res.rpo, false),
                acc_res.allocation.len()
            );

            // Standalone `partition_handler_phi_stores` matches inline definitions in protected blocks:
            let standalone_plan =
                partition_handler_phi_stores(&module, fid, &acc_res.handler_phi_stores);
            assert_eq!(
                standalone_plan.inst_write_through.len(),
                protected_blocks.len()
            );
            assert!(standalone_plan.block_entry_write_through.is_empty());

            // `merge_try_block_ranges` splits across non-protected diamond arms (`N43`):
            let spans = merge_try_block_ranges(&protected_blocks, |bb| {
                let base = bb.raw().saturating_mul(10);
                Some((base, base + 4))
            });
            assert_eq!(spans.len(), protected_blocks.len());
        })
        .expect("spawn 256 KiB regalloc thread");

    handle.join().expect("256 KiB regalloc thread panicked");
}

struct FusedCondHooks {
    fused_inst: InstId,
    fused_val: ValueId,
    inner_operand: ValueId,
}

impl RegAllocHooks for FusedCondHooks {
    fn skip_inst(&self, inst_id: InstId) -> bool {
        inst_id == self.fused_inst
    }

    fn skip_value(&self, val: ValueId) -> bool {
        val == self.fused_val
    }

    fn for_each_effective_operand(
        &self,
        module: &Module,
        inst_id: InstId,
        f: &mut dyn FnMut(ValueId),
    ) {
        if self.skip_inst(inst_id) {
            return;
        }
        if let Some(inst) = module.inst(inst_id) {
            inst.op.for_each_operand(|v| {
                if v == self.fused_val {
                    f(self.inner_operand);
                } else {
                    f(v);
                }
            });
        }
    }
}

#[test]
fn regalloc_fusion_hooks_and_coloring_verifier_conflict_detection() {
    let mut module = Module::new();
    let fname = module.sym.intern("fused_branch");
    let mut b = FuncBuilder::new(
        &mut module,
        fname,
        FunctionKind::Function,
        Dialect::DynamicEcma,
        FrameAbi::HERMES_DEFAULT,
        &[Ty::Any, Ty::Any],
    );
    let p0 = b.param(0).expect("p0");
    let p1 = b.param(1).expect("p1");
    let then_bb = b.new_block();
    let else_bb = b.new_block();

    let live_across = b.emit_val(
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: p0,
            rhs: p1,
        },
        Ty::Any,
    );
    let (eqz_iid, eqz_val) = b.emit_val_with_id(
        Op::UnaryOp {
            op: UnOp::JumpEqz,
            operand: p1,
        },
        Ty::Any,
    );
    b.cond_branch(eqz_val, then_bb, else_bb);

    b.switch_to_block(then_bb);
    b.ret(Some(live_across));

    b.switch_to_block(else_bb);
    let sum2 = b.emit_val(
        Op::BinaryOp {
            op: BinOp::Sub,
            lhs: live_across,
            rhs: p0,
        },
        Ty::Any,
    );
    b.ret(Some(sum2));

    let fid = b.finish();
    assert!(verify_module(&module).is_ok());

    let hooks = FusedCondHooks {
        fused_inst: eqz_iid,
        fused_val: eqz_val,
        inner_operand: p1,
    };
    let cfg = ColorConfig {
        first_alloc_color: 2,
        max_colors: 64,
        precolored: &[(p0, 0), (p1, 1)],
        initial_in_use: &[5],
        ..ColorConfig::default()
    };
    let mut res = allocate_registers_with_hooks(&module, fid, &cfg, &hooks).expect("fused alloc");
    assert_eq!(res.color_of(eqz_val), None);
    assert_eq!(
        count_colorable_values_with_hooks(&module, fid, &res.rpo, true, &hooks),
        res.allocation.len()
    );
    assert_eq!(
        verify_coloring_with_hooks(&module, fid, &res, &cfg, &hooks),
        Ok(())
    );
    for (&v, &c) in &res.allocation {
        if matches!(module.value(v).map(|val| val.def), Some(ValueDef::Inst(_))) {
            assert_ne!(c, 5, "initial_in_use color r5 must never be assigned");
            assert!(c >= 2, "general colors must respect first_alloc_color");
        }
    }

    // Corrupting `live_across` to collide with simultaneously-live `p0` (`r0` + < first_alloc_color):
    res.allocation.insert(live_across, 5);
    assert!(matches!(
        verify_coloring_with_hooks(&module, fid, &res, &cfg, &hooks),
        Err(ColoringConflict::ForbiddenColor {
            value,
            color: 5,
        }) if value == live_across
    ));

    // Assigning `live_across` and `p0` to the same non-forbidden slot by moving `p0` & `live_across` to `r2`:
    let cfg_relaxed = ColorConfig {
        first_alloc_color: 0,
        max_colors: 64,
        precolored: &[(p0, 2), (p1, 1)],
        ..ColorConfig::default()
    };
    let mut res2 =
        allocate_registers_with_hooks(&module, fid, &cfg_relaxed, &hooks).expect("alloc 2");
    assert_eq!(
        verify_coloring_with_hooks(&module, fid, &res2, &cfg_relaxed, &hooks),
        Ok(())
    );
    res2.allocation.insert(live_across, 2);
    assert!(matches!(
        verify_coloring_with_hooks(&module, fid, &res2, &cfg_relaxed, &hooks),
        Err(ColoringConflict::LiveRangeCollision { color: 2, .. })
    ));

    // Removing a value triggers `UncoloredValue`:
    res2.allocation.remove(&live_across);
    assert!(matches!(
        verify_coloring_with_hooks(&module, fid, &res2, &cfg_relaxed, &hooks),
        Err(ColoringConflict::UncoloredValue { value }) if value == live_across
    ));
}
