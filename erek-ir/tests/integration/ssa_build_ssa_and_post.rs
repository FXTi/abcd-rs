//! Integration tests for `erek_ir::ssa_build::ssa` and `erek_ir::ssa_build::post`:
//! diamond/loop/cyclic trivial-phi cascade collapse, mixed `Normal + Exceptional`
//! handler `Acc` phis, zero-predecessor `lexical_dom_pred` resolution,
//! `seal_ready_successors`, `prune_non_throwing_exceptional_edges` (`#100`),
//! `sweep_dead_blocks` (`N18`, `ADR-24` `X5`), and `256 KiB`-stack `2,500`-block
//! deep-chain verification.

use erek_ir::ssa_build::{
    RawBlock, RegOrAcc, SsaBuilder, compute_lexical_augmented_idom, emit_inst,
    prune_non_throwing_exceptional_edges, shrink_function_data, sweep_dead_blocks,
};
use erek_ir::{
    BinOp, Block, BlockId, CallKind, Catch, ClassData, ClassId, ColumnEntry, Const, DebugData,
    Edge, EdgeKind, FuncId, FunctionData, FunctionKind, LineEntry, LocalName, LocalScope, Module,
    Op, Sym, TryRegion, Ty, Value, ValueDef, ValueId,
};

fn fresh_module_and_ssa() -> (Module, SsaBuilder) {
    let mut module = Module::new();
    let undef = module.consts.intern(Const::Undefined);
    let hole = module.consts.intern(Const::Hole);
    let ssa = SsaBuilder::new(undef, hole);
    (module, ssa)
}

fn register_single_func(module: &mut Module, name: &str, fd: FunctionData) -> FuncId {
    let cls_sym = module.sym.intern("TestCls");
    let fn_sym = module.sym.intern(name);
    let cls_id = ClassId::new(module.classes.len() as u32);
    let func_id = FuncId::new(module.functions.len() as u32);
    let mut cls = ClassData::new(cls_sym, cls_sym);
    cls.methods.push(func_id);
    module.classes.push(cls);
    let mut func = fd;
    func.class_id = cls_id;
    func.name = fn_sym;
    module.functions.push(func);
    func_id
}

fn push_block(module: &mut Module) -> BlockId {
    let id = BlockId::new(module.blocks.len() as u32);
    module.blocks.push(Block::default());
    id
}

fn add_edge(module: &mut Module, from: BlockId, to: BlockId, kind: EdgeKind) {
    module.blocks[to.index()].preds.push(Edge { from, kind });
}

fn new_val(module: &mut Module, def: ValueDef) -> ValueId {
    let id = ValueId::new(module.values.len() as u32);
    module.values.push(Value { def, ty: Ty::Any });
    id
}

#[test]
fn cascading_cyclic_trivial_phi_web_rewrites_operands_catches_and_debug() {
    let (mut module, mut ssa) = fresh_module_and_ssa();
    let entry = push_block(&mut module);
    let h1 = push_block(&mut module);
    let h2 = push_block(&mut module);
    let exit = push_block(&mut module);

    add_edge(&mut module, entry, h1, EdgeKind::Normal);
    add_edge(&mut module, h2, h1, EdgeKind::Normal);
    add_edge(&mut module, h1, h2, EdgeKind::Normal);
    add_edge(&mut module, h1, exit, EdgeKind::Normal);
    add_edge(&mut module, h2, exit, EdgeKind::Normal);

    let param0 = new_val(&mut module, ValueDef::Param(0));
    let cond_cid = module.consts.intern(Const::Bool(true));

    ssa.write_variable(RegOrAcc::Reg(0), entry, param0);
    emit_inst(&mut module, entry, Op::Branch { dest: h1 }, None);
    ssa.seal_block(entry, &mut module);

    // Read `Reg(0)` in unsealed `h1` -> incomplete `p1`, used by `BinaryOp` prior to sealing.
    let p1 = ssa.read_variable(RegOrAcc::Reg(0), h1, &mut module);
    let p1_iid = match module.values[p1.index()].def {
        ValueDef::Inst(iid) => iid,
        _ => panic!("expected incomplete phi inst"),
    };
    let (add_iid, add_res) = emit_inst(
        &mut module,
        h1,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: p1,
            rhs: p1,
        },
        None,
    );
    let (_, cond1) = emit_inst(&mut module, h1, Op::LoadConst(cond_cid), None);
    emit_inst(
        &mut module,
        h1,
        Op::CondBranch {
            cond: cond1.unwrap(),
            true_dest: h2,
            false_dest: exit,
        },
        None,
    );

    // Read `Reg(0)` in unsealed `h2` -> incomplete `p2`.
    let p2 = ssa.read_variable(RegOrAcc::Reg(0), h2, &mut module);
    let (_, _) = emit_inst(&mut module, h2, Op::Mov { src: p2 }, None);
    let (_, cond2) = emit_inst(&mut module, h2, Op::LoadConst(cond_cid), None);
    emit_inst(
        &mut module,
        h2,
        Op::CondBranch {
            cond: cond2.unwrap(),
            true_dest: h1,
            false_dest: exit,
        },
        None,
    );

    // Seal `exit` while `h1` and `h2` are unsealed so `p3 = phi(p1, p2)` is non-trivial initially.
    ssa.seal_block(exit, &mut module);
    let p3 = ssa.read_variable(RegOrAcc::Reg(0), exit, &mut module);
    assert_ne!(p3, param0);
    let (ret_iid, _) = emit_inst(
        &mut module,
        exit,
        Op::Return {
            value: Some(add_res.unwrap()),
        },
        None,
    );

    let sym = module.sym.intern("local_x");
    let mut fd = FunctionData::new(ClassId::new(0), Sym::new(0), FunctionKind::Function);
    fd.params.push(param0);
    fd.blocks = vec![entry, h1, h2, exit];
    fd.debug = Some(DebugData {
        source_file: Some(sym),
        source_code: None,
        line_table: vec![
            LineEntry {
                inst: p1_iid,
                line: 1,
            },
            LineEntry {
                inst: add_iid,
                line: 2,
            },
        ],
        column_table: vec![ColumnEntry {
            inst: p1_iid,
            column: 5,
        }],
        local_names: vec![LocalName {
            name: sym,
            ty: None,
            scope: Some(LocalScope {
                start: p1_iid,
                end: ret_iid,
            }),
        }],
        param_names: Vec::new(),
        scope_names: None,
    });

    // Seal `h1` and `h2`: `{p1, p2, p3}` must cascade completely to `param0`.
    ssa.seal_block(h1, &mut module);
    ssa.seal_block(h2, &mut module);
    assert_eq!(ssa.resolve_alias(p1), param0);
    assert_eq!(ssa.resolve_alias(p2), param0);
    assert_eq!(ssa.resolve_alias(p3), param0);

    ssa.finalize_function_data(&mut module, &mut fd);
    fd.frame_init_consts = ssa.frame_init_consts.clone();
    let func_id = register_single_func(&mut module, "fn_cascade", fd);

    for &bb in &module.functions[func_id.index()].blocks {
        assert!(
            module.blocks[bb.index()]
                .insts
                .iter()
                .all(|&iid| !module.insts[iid.index()].op.is_phi())
        );
    }
    assert!(matches!(
        module.insts[add_iid.index()].op,
        Op::BinaryOp { lhs, rhs, .. } if lhs == param0 && rhs == param0
    ));
    let dbg = module.functions[func_id.index()].debug.as_ref().unwrap();
    assert_eq!(dbg.line_table.len(), 1);
    assert_eq!(dbg.line_table[0].inst, add_iid);
    assert!(dbg.column_table.is_empty());
    assert_eq!(
        dbg.local_names[0].scope,
        Some(LocalScope {
            start: add_iid,
            end: ret_iid,
        })
    );
    let report = erek_ir::verify_module(&module);
    assert!(report.is_ok(), "verify errors: {:?}", report.errors);
}

#[test]
fn mixed_normal_and_exceptional_handler_merges_acc_with_exception_param() {
    let (mut module, mut ssa) = fresh_module_and_ssa();
    let entry = push_block(&mut module);
    let normal_arm = push_block(&mut module);
    let prot_arm = push_block(&mut module);
    let handler = push_block(&mut module);

    add_edge(&mut module, entry, normal_arm, EdgeKind::Normal);
    add_edge(&mut module, entry, prot_arm, EdgeKind::Normal);
    add_edge(&mut module, normal_arm, handler, EdgeKind::Normal);
    add_edge(&mut module, prot_arm, handler, EdgeKind::Exceptional);

    let param0 = new_val(&mut module, ValueDef::Param(0));
    let exc_val = new_val(&mut module, ValueDef::ExceptionParam(handler));
    ssa.set_mixed_handler_exc_acc(handler, exc_val);

    let cond_cid = module.consts.intern(Const::Bool(true));
    let num_cid = module.consts.intern(Const::number(7.0));

    // Entry branches to `normal_arm` or `prot_arm`.
    let (_, cond_v) = emit_inst(&mut module, entry, Op::LoadConst(cond_cid), None);
    emit_inst(
        &mut module,
        entry,
        Op::CondBranch {
            cond: cond_v.unwrap(),
            true_dest: normal_arm,
            false_dest: prot_arm,
        },
        None,
    );
    ssa.seal_block(entry, &mut module);

    // `normal_arm` sets `Acc = 7.0` and jumps normally to `handler`.
    let (_, c7_opt) = emit_inst(&mut module, normal_arm, Op::LoadConst(num_cid), None);
    let c7 = c7_opt.unwrap();
    ssa.write_variable(RegOrAcc::Acc, normal_arm, c7);
    emit_inst(&mut module, normal_arm, Op::Branch { dest: handler }, None);
    ssa.seal_block(normal_arm, &mut module);

    // `prot_arm` executes a throwing call (`Acc = call_res`) and returns on normal path.
    let (_, call_opt) = emit_inst(
        &mut module,
        prot_arm,
        Op::Call {
            kind: CallKind::Dynamic,
            callee: param0,
            this: None,
            args: Vec::new(),
        },
        None,
    );
    let call_val = call_opt.unwrap();
    ssa.write_variable(RegOrAcc::Acc, prot_arm, call_val);
    emit_inst(
        &mut module,
        prot_arm,
        Op::Return {
            value: Some(call_val),
        },
        None,
    );
    ssa.seal_block(prot_arm, &mut module);

    // `handler` reads `Acc`: must build `Op::Phi` with `(Normal(normal_arm), c7)`
    // and `(Exceptional(prot_arm), exc_val)`!
    ssa.seal_block(handler, &mut module);
    let merged_acc = ssa.read_variable(RegOrAcc::Acc, handler, &mut module);
    assert_ne!(merged_acc, c7);
    assert_ne!(merged_acc, exc_val);
    emit_inst(
        &mut module,
        handler,
        Op::Return {
            value: Some(merged_acc),
        },
        None,
    );

    let phi_iid = module.blocks[handler.index()].insts[0];
    assert_eq!(ssa.phi_loc(merged_acc), Some(RegOrAcc::Acc));
    assert_eq!(
        module.insts[phi_iid.index()].op,
        Op::Phi {
            entries: vec![
                (
                    Edge {
                        from: normal_arm,
                        kind: EdgeKind::Normal,
                    },
                    c7,
                ),
                (
                    Edge {
                        from: prot_arm,
                        kind: EdgeKind::Exceptional,
                    },
                    exc_val,
                ),
            ],
        }
    );

    let mut fd = FunctionData::new(ClassId::new(0), Sym::new(0), FunctionKind::Function);
    fd.params.push(param0);
    fd.blocks = vec![entry, normal_arm, prot_arm, handler];
    fd.try_regions.push(TryRegion {
        protected: vec![prot_arm],
        catches: vec![Catch {
            handler,
            exception: exc_val,
            type_class: None,
        }],
    });
    ssa.finalize_function_data(&mut module, &mut fd);
    fd.frame_init_consts = ssa.frame_init_consts.clone();
    register_single_func(&mut module, "fn_mixed_handler", fd);

    let report = erek_ir::verify_module(&module);
    assert!(report.is_ok(), "verify errors: {:?}", report.errors);
}

#[test]
fn zero_pred_catch_lexical_dom_and_seal_ready_successors() {
    let (mut module, mut ssa) = fresh_module_and_ssa();
    let entry = push_block(&mut module);
    let cold_handler = push_block(&mut module);
    let dom_prot = push_block(&mut module);
    let warm_handler = push_block(&mut module);

    add_edge(&mut module, entry, dom_prot, EdgeKind::Normal);
    let block_map = vec![entry, cold_handler, dom_prot, warm_handler];
    let raw_blocks = [
        RawBlock {
            start: 0,
            end: 1,
            succs: vec![2],
            catch_succs: vec![],
        },
        RawBlock {
            start: 1,
            end: 2,
            succs: vec![],
            catch_succs: vec![],
        },
        RawBlock {
            start: 2,
            end: 3,
            succs: vec![],
            catch_succs: vec![1, 3],
        },
        RawBlock {
            start: 3,
            end: 4,
            succs: vec![],
            catch_succs: vec![],
        },
    ];

    let exc_cold = new_val(&mut module, ValueDef::ExceptionParam(cold_handler));
    let exc_warm = new_val(&mut module, ValueDef::ExceptionParam(warm_handler));
    let mut fd = FunctionData::new(ClassId::new(0), Sym::new(0), FunctionKind::Function);
    fd.blocks = block_map.clone();
    fd.try_regions.push(TryRegion {
        protected: vec![dom_prot],
        catches: vec![
            Catch {
                handler: cold_handler,
                exception: exc_cold,
                type_class: None,
            },
            Catch {
                handler: warm_handler,
                exception: exc_warm,
                type_class: None,
            },
        ],
    });

    // Compute lexical-augmented idom: `dom_prot` (rel 2) dominates both zero-pred handlers!
    let idom = compute_lexical_augmented_idom(&fd, module.blocks.as_slice(), 0);
    assert_eq!(idom.idom(1), Some(2));
    assert_eq!(idom.idom(3), Some(2));
    ssa.set_lexical_dom_pred(cold_handler, dom_prot);
    ssa.set_lexical_dom_pred(warm_handler, dom_prot);
    assert_eq!(ssa.lexical_dom_pred(cold_handler), Some(dom_prot));
    assert_eq!(
        ssa.lexical_dom_children_of(dom_prot),
        Some([cold_handler, warm_handler].as_slice())
    );

    // 0. Translate `entry`, seal it, and call `seal_ready_successors` (seals `dom_prot`!).
    ssa.seal_block(entry, &mut module);
    emit_inst(&mut module, entry, Op::Branch { dest: dom_prot }, None);
    ssa.seal_ready_successors(entry, &raw_blocks[0], &block_map, &mut module);
    assert!(ssa.is_sealed(dom_prot));
    assert!(!ssa.is_sealed(cold_handler));

    // 1. Translate `cold_handler` BEFORE `dom_prot` defines `Reg(0)`: emits temporary incomplete phi.
    let cold_r0 = ssa.read_variable(RegOrAcc::Reg(0), cold_handler, &mut module);
    let (mov_iid, _) = emit_inst(&mut module, cold_handler, Op::Mov { src: cold_r0 }, None);
    emit_inst(
        &mut module,
        cold_handler,
        Op::Return {
            value: Some(exc_cold),
        },
        None,
    );

    // 2. Translate `dom_prot`: defines `Reg(0) = c42`, then `seal_ready_successors` seals
    //    BOTH `cold_handler` and `warm_handler` via `lexical_dom_children`!
    let c42_cid = module.consts.intern(Const::number(42.0));
    let (_, c42_opt) = emit_inst(&mut module, dom_prot, Op::LoadConst(c42_cid), None);
    let c42 = c42_opt.unwrap();
    ssa.write_variable(RegOrAcc::Reg(0), dom_prot, c42);
    emit_inst(&mut module, dom_prot, Op::Return { value: Some(c42) }, None);
    ssa.seal_ready_successors(dom_prot, &raw_blocks[2], &block_map, &mut module);
    assert!(ssa.is_sealed(cold_handler));
    assert!(ssa.is_sealed(warm_handler));

    // 3. `warm_handler` is already sealed: resolves `Reg(0)` directly to `c42`.
    let warm_r0 = ssa.read_variable(RegOrAcc::Reg(0), warm_handler, &mut module);
    assert_eq!(warm_r0, c42);
    assert_eq!(ssa.resolve_alias(cold_r0), c42);
    emit_inst(
        &mut module,
        warm_handler,
        Op::Return {
            value: Some(warm_r0),
        },
        None,
    );

    ssa.seal_remaining_blocks(&block_map, &mut module);
    ssa.finalize_function_data(&mut module, &mut fd);
    fd.frame_init_consts = ssa.frame_init_consts.clone();
    assert_eq!(module.insts[mov_iid.index()].op, Op::Mov { src: c42 });
    register_single_func(&mut module, "fn_lex_dom", fd);

    let report = erek_ir::verify_module(&module);
    assert!(report.is_ok(), "verify errors: {:?}", report.errors);
}

#[test]
fn prune_non_throwing_exceptional_edges_and_sweep_dead_blocks_preserve_x5() {
    // Build a function with:
    // - `entry` -> `prot_a` -> `prot_b` (both non-throwing after translation!)
    //   initially wired with `Exceptional` edges to `handler_live` (creating a 2-arm phi
    //   in `handler_live` for `Reg(0)`!).
    // - `dead_island` (unreachable normal block) + `dead_prot` / `dead_handler`
    //   (100%-unreachable `TryRegion` that MUST be swept!).
    // After `prune_non_throwing_exceptional_edges` + `sweep_dead_blocks` + `finalize_function_data`:
    // 1. Both `Exceptional` edges into `handler_live` are pruned because `prot_a` and `prot_b`
    //    have zero `may_throw` ops (`#100`);
    // 2. `handler_live`'s emptied `Op::Phi` resolves cleanly via `compute_lexical_augmented_idom`
    //    to `prot_a` (`entry`'s `v_init`, which dominates `{prot_a, prot_b}` -> `handler_live`!);
    // 3. `sweep_dead_blocks` PRESERVES `handler_live` (`ADR-24` `X5`: `prot_a` and `prot_b` are
    //    reachable!) while SWEEPING `dead_island`, `dead_prot`, and `dead_handler`!
    let (mut module, mut ssa) = fresh_module_and_ssa();
    let entry = push_block(&mut module);
    let prot_a = push_block(&mut module);
    let prot_b = push_block(&mut module);
    let handler_live = push_block(&mut module);
    let dead_island = push_block(&mut module);
    let dead_prot = push_block(&mut module);
    let dead_handler = push_block(&mut module);

    add_edge(&mut module, entry, prot_a, EdgeKind::Normal);
    add_edge(&mut module, prot_a, prot_b, EdgeKind::Normal);
    add_edge(&mut module, dead_island, prot_b, EdgeKind::Normal);
    add_edge(&mut module, prot_a, handler_live, EdgeKind::Exceptional);
    add_edge(&mut module, prot_b, handler_live, EdgeKind::Exceptional);
    add_edge(&mut module, dead_prot, dead_handler, EdgeKind::Exceptional);

    let c1_cid = module.consts.intern(Const::number(1.0));
    let c2_cid = module.consts.intern(Const::number(2.0));
    let c9_cid = module.consts.intern(Const::number(9.0));

    // `entry`: `Reg(0) = 1.0`, `Reg(1) = 1.0`.
    let (_, v1_opt) = emit_inst(&mut module, entry, Op::LoadConst(c1_cid), None);
    let v1 = v1_opt.unwrap();
    ssa.write_variable(RegOrAcc::Reg(0), entry, v1);
    ssa.write_variable(RegOrAcc::Reg(1), entry, v1);
    emit_inst(&mut module, entry, Op::Branch { dest: prot_a }, None);
    ssa.seal_block(entry, &mut module);

    // `prot_a`: pure non-throwing `Branch -> prot_b` (`Reg(0)` is still `v1`).
    emit_inst(&mut module, prot_a, Op::Branch { dest: prot_b }, None);
    ssa.seal_block(prot_a, &mut module);

    // `dead_island`: writes `Reg(1) = 9.0` and branches to `prot_b` (creates a 2-arm phi
    // in `prot_b` that will become trivial once `dead_island` is swept!).
    let (_, v9_opt) = emit_inst(&mut module, dead_island, Op::LoadConst(c9_cid), None);
    let v9 = v9_opt.unwrap();
    ssa.write_variable(RegOrAcc::Reg(1), dead_island, v9);
    emit_inst(&mut module, dead_island, Op::Branch { dest: prot_b }, None);
    ssa.seal_block(dead_island, &mut module);

    // `prot_b`: reads `Reg(1)` (non-trivial phi before sweep!), redefines `Reg(0) = 2.0`, returns.
    ssa.seal_block(prot_b, &mut module);
    let r1_in_prot_b = ssa.read_variable(RegOrAcc::Reg(1), prot_b, &mut module);
    assert_ne!(r1_in_prot_b, v1);
    let (_, v2_opt) = emit_inst(&mut module, prot_b, Op::LoadConst(c2_cid), None);
    let v2 = v2_opt.unwrap();
    ssa.write_variable(RegOrAcc::Reg(0), prot_b, v2);
    emit_inst(
        &mut module,
        prot_b,
        Op::Return {
            value: Some(r1_in_prot_b),
        },
        None,
    );

    // `handler_live`: sealed with 2 `Exceptional` preds (`prot_a`, `prot_b`) having distinct
    // `Reg(0)` defs (`v1` vs `v2`), producing a non-trivial `Op::Phi` initially!
    let exc_live = new_val(&mut module, ValueDef::ExceptionParam(handler_live));
    ssa.seal_block(handler_live, &mut module);
    let h_r0 = ssa.read_variable(RegOrAcc::Reg(0), handler_live, &mut module);
    assert_ne!(h_r0, v1);
    assert_ne!(h_r0, v2);
    let (h_ret_iid, _) = emit_inst(
        &mut module,
        handler_live,
        Op::Return { value: Some(h_r0) },
        None,
    );

    // `dead_prot` & `dead_handler`: completely unreachable try region.
    let exc_dead = new_val(&mut module, ValueDef::ExceptionParam(dead_handler));
    emit_inst(&mut module, dead_prot, Op::Unreachable, None);
    emit_inst(
        &mut module,
        dead_handler,
        Op::Return {
            value: Some(exc_dead),
        },
        None,
    );
    ssa.seal_block(dead_prot, &mut module);
    ssa.seal_block(dead_handler, &mut module);

    let mut fd = FunctionData::new(ClassId::new(0), Sym::new(0), FunctionKind::Function);
    fd.blocks = vec![
        entry,
        prot_a,
        prot_b,
        handler_live,
        dead_island,
        dead_prot,
        dead_handler,
    ];
    fd.try_regions = vec![
        TryRegion {
            protected: vec![prot_a, prot_b],
            catches: vec![Catch {
                handler: handler_live,
                exception: exc_live,
                type_class: None,
            }],
        },
        TryRegion {
            protected: vec![dead_prot],
            catches: vec![Catch {
                handler: dead_handler,
                exception: exc_dead,
                type_class: None,
            }],
        },
    ];

    prune_non_throwing_exceptional_edges(&fd, &mut module, &mut ssa, 0);
    assert!(
        module.blocks[handler_live.index()].preds.is_empty(),
        "non-throwing exceptional edges into handler_live must be stripped"
    );

    sweep_dead_blocks(&mut fd, &mut module, 0);
    assert_eq!(
        fd.blocks,
        vec![entry, prot_a, prot_b, handler_live],
        "X5: handler_live stays live via reachable prot_a/prot_b; dead blocks are swept"
    );
    assert_eq!(fd.try_regions.len(), 1);
    assert_eq!(fd.try_regions[0].catches[0].handler, handler_live);

    ssa.finalize_function_data(&mut module, &mut fd);
    fd.frame_init_consts = ssa.frame_init_consts.clone();
    shrink_function_data(&mut fd, &mut module);

    // `prot_a` dominates `{prot_a, prot_b}` -> `handler_live`, so `h_r0` resolved to `v1`,
    // AND `r1_in_prot_b` collapsed to `v1` once `dead_island` was swept!
    assert_eq!(
        module.insts[h_ret_iid.index()].op,
        Op::Return { value: Some(v1) }
    );
    for &bb in &fd.blocks {
        assert!(
            module.blocks[bb.index()]
                .insts
                .iter()
                .all(|&iid| !module.insts[iid.index()].op.is_phi())
        );
    }

    register_single_func(&mut module, "fn_prune_sweep", fd);
    let report = erek_ir::verify_module(&module);
    assert!(report.is_ok(), "verify errors: {:?}", report.errors);
}

#[test]
fn deep_2500_block_chain_on_256_kib_stack_verifies_cleanly() {
    let handle = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let mut module = Module::new();
            let undef = module.consts.intern(Const::Undefined);
            let hole = module.consts.intern(Const::Hole);
            let cond_cid = module.consts.intern(Const::Bool(true));

            let n = 2_500usize;
            let mut ssa = SsaBuilder::with_blocks(undef, hole, 0, n);
            let mut blocks = Vec::with_capacity(n);
            for _ in 0..n {
                blocks.push(push_block(&mut module));
            }

            let param0 = new_val(&mut module, ValueDef::Param(0));
            let param1 = new_val(&mut module, ValueDef::Param(1));
            ssa.write_variable(RegOrAcc::Reg(0), blocks[0], param0);
            ssa.write_variable(RegOrAcc::Reg(1), blocks[0], param1);

            // Wire a 2,500-block chain mixing diamonds and linear steps so both
            // `EnterRead` chain walking (`> 64` `seen_large` spill) and deep
            // `FillPhi` / trivial-phi cascade execute on a 256 KiB stack.
            let mut i = 0usize;
            while i + 3 < n {
                if i < 600 {
                    // First 200 diamonds (600 blocks): exercise multi-pred `FillPhi` + cascade.
                    let head = blocks[i];
                    let left = blocks[i + 1];
                    let right = blocks[i + 2];
                    let merge = blocks[i + 3];
                    add_edge(&mut module, head, left, EdgeKind::Normal);
                    add_edge(&mut module, head, right, EdgeKind::Normal);
                    add_edge(&mut module, left, merge, EdgeKind::Normal);
                    add_edge(&mut module, right, merge, EdgeKind::Normal);

                    let (_, cond) = emit_inst(&mut module, head, Op::LoadConst(cond_cid), None);
                    emit_inst(
                        &mut module,
                        head,
                        Op::CondBranch {
                            cond: cond.unwrap(),
                            true_dest: left,
                            false_dest: right,
                        },
                        None,
                    );
                    if i == 0 {
                        ssa.write_variable(RegOrAcc::Reg(1), right, param0);
                    }
                    emit_inst(&mut module, left, Op::Branch { dest: merge }, None);
                    emit_inst(&mut module, right, Op::Branch { dest: merge }, None);
                    i += 3;
                } else {
                    // Remaining ~1,900 linear blocks: exercise deep `EnterRead` single-pred chain.
                    let cur = blocks[i];
                    let next = blocks[i + 1];
                    add_edge(&mut module, cur, next, EdgeKind::Normal);
                    emit_inst(&mut module, cur, Op::Branch { dest: next }, None);
                    i += 1;
                }
            }
            while i + 1 < n {
                let cur = blocks[i];
                let next = blocks[i + 1];
                add_edge(&mut module, cur, next, EdgeKind::Normal);
                emit_inst(&mut module, cur, Op::Branch { dest: next }, None);
                i += 1;
            }

            for &bb in &blocks {
                ssa.seal_block(bb, &mut module);
            }

            let tail = blocks[n - 1];
            let r0 = ssa.read_variable(RegOrAcc::Reg(0), tail, &mut module);
            assert_eq!(r0, param0);
            let r1 = ssa.read_variable(RegOrAcc::Reg(1), tail, &mut module);
            let uninit_reg = ssa.read_variable(RegOrAcc::Reg(2), tail, &mut module);
            let uninit_acc = ssa.read_variable(RegOrAcc::Acc, tail, &mut module);
            assert!(matches!(
                module.values[uninit_reg.index()].def,
                ValueDef::Const(_)
            ));
            assert!(matches!(
                module.values[uninit_acc.index()].def,
                ValueDef::Const(_)
            ));

            let (_, sum_opt) = emit_inst(
                &mut module,
                tail,
                Op::BinaryOp {
                    op: BinOp::Add,
                    lhs: r0,
                    rhs: r1,
                },
                None,
            );
            emit_inst(
                &mut module,
                tail,
                Op::Return {
                    value: Some(sum_opt.unwrap()),
                },
                None,
            );

            let mut fd = FunctionData::new(ClassId::new(0), Sym::new(0), FunctionKind::Function);
            fd.params = vec![param0, param1];
            fd.blocks = blocks;
            prune_non_throwing_exceptional_edges(&fd, &mut module, &mut ssa, 0);
            fd.frame_init_consts = ssa.frame_init_consts.clone();
            sweep_dead_blocks(&mut fd, &mut module, 0);
            ssa.finalize_function_data(&mut module, &mut fd);
            shrink_function_data(&mut fd, &mut module);

            register_single_func(&mut module, "fn_deep_2500", fd);
            let report = erek_ir::verify_module(&module);
            assert!(report.is_ok(), "verify errors: {:?}", report.errors);
        })
        .unwrap();
    handle.join().unwrap();
}

#[test]
fn unreachable_sealed_single_pred_cycle_terminates_without_hang() {
    let (mut module, mut ssa) = fresh_module_and_ssa();
    let entry = push_block(&mut module);
    let b1 = push_block(&mut module);
    let b2 = push_block(&mut module);
    let b3 = push_block(&mut module);
    add_edge(&mut module, b2, b1, EdgeKind::Normal);
    add_edge(&mut module, b1, b2, EdgeKind::Normal);
    add_edge(&mut module, b2, b3, EdgeKind::Normal);
    for bb in [entry, b1, b2, b3] {
        ssa.seal_block(bb, &mut module);
    }
    let val = ssa.read_variable(RegOrAcc::Reg(0), b3, &mut module);
    assert!(matches!(module.values[val.index()].def, ValueDef::Inst(_)));
}
