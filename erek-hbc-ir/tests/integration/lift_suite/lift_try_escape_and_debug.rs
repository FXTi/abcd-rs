//! Pure-Rust L1 tests for `erek_hbc_ir::lift` `CreateThis` escape analysis,
//! laminar `ExceptionHandlerInfo` try-region merging, zero-predecessor `catch`
//! sealing, and lexical `DebugData` invariants:
//! 1. `CreateThis` non-escaping live-range analysis with reused `r_this` registers
//!    (and `OrdinaryCreateFromConstructor` fallback when genuinely escaping);
//! 2. Merging split `ExceptionHandlerInfo` ranges belonging to the same JS `try/catch`
//!    while preserving inner-first priority (`R2-M7`) and laminar non-interleaving;
//! 3. `DebugData::local_names` remaining empty for lexical `scopeDescData` / `lexicalData`.

use erek_hbc::isa::{HbcOp, HbcVersion, Label, Reg, call_arg_reg};
use erek_hbc::{
    FunctionDebugOffsets, FunctionSpec, HbcBuilder, HbcDebugInfo, HbcFile, LabelExceptionHandler,
    LexicalScopeEntry, ScopeDescEntry,
};
use erek_hbc_ir::lift::{LiftOptions, lift_hbc_with_options};
use erek_ir::{CallKind, FuncId, Module, Op, UnOp, modules_structurally_eq, verify_module};

fn build_and_verify(b: &HbcBuilder) -> Module {
    let bytes = b.build().expect("HbcBuilder::build");
    let hbc = HbcFile::decode(&bytes).expect("HbcFile::decode");
    let par = lift_hbc_with_options(
        &hbc,
        LiftOptions {
            retain_tail_capacity: false,
            parallel: true,
            ..Default::default()
        },
    )
    .expect("parallel lift");
    let rep_par = verify_module(&par);
    assert!(
        rep_par.is_ok(),
        "parallel verify failed: {:?}",
        rep_par.errors
    );

    let seq = lift_hbc_with_options(
        &hbc,
        LiftOptions {
            retain_tail_capacity: false,
            parallel: false,
            ..Default::default()
        },
    )
    .expect("sequential lift");
    let rep_seq = verify_module(&seq);
    assert!(
        rep_seq.is_ok(),
        "sequential verify failed: {:?}",
        rep_seq.errors
    );
    modules_structurally_eq(&par, &seq).expect("N20 structural equality");
    par
}

fn func_ops(m: &Module, fid: FuncId) -> Vec<&Op> {
    m.func(fid)
        .unwrap()
        .blocks
        .iter()
        .flat_map(|&bb| &m.block(bb).unwrap().insts)
        .map(|&iid| &m.inst(iid).unwrap().op)
        .collect()
}

#[test]
fn create_this_reused_r_this_emits_zero_object_create_and_escaping_guards_proto() {
    let mut b = HbcBuilder::new(HbcVersion::V96);
    let g_name = b.add_identifier("global");
    let fn_reused_after = b.add_identifier("reusedAfterSelect");
    let fn_sel_self = b.add_identifier("selectIntoSameReg");
    let fn_escape_catch = b.add_identifier("escapeViaCatch");
    let fn_escape_null = b.add_identifier("escapeNullProto");
    let proto_sid = b.add_identifier("prototype");
    let proxy_sid = b.add_identifier("Proxy");
    let next_sid = b.add_identifier("NextGlobal");
    let create_sid_name = "create";

    let frame_size = 14u32;
    let r_this_arg = call_arg_reg(frame_size, 0).unwrap();
    let r_arg0 = call_arg_reg(frame_size, 1).unwrap();

    // fn0: global stub
    b.add_function(FunctionSpec::new(
        g_name,
        1,
        4,
        vec![
            HbcOp::LoadConstUndefined { dst: Reg(0) },
            HbcOp::Ret { value: Reg(0) },
        ],
    ));

    // fn1: `r2` written before `CreateThis r2, r2, r3`, passed to `Construct` + `SelectObject r0, r2, r0`,
    // and then overwritten by `TryGetById r2, r1, "NextGlobal"`!
    b.add_function(FunctionSpec::new(
        fn_reused_after,
        1,
        frame_size,
        vec![
            HbcOp::GetGlobalObject { dst: Reg(1) },
            HbcOp::TryGetById {
                dst: Reg(3),
                obj: Reg(1),
                cache_idx: 0,
                name_id: proxy_sid,
            },
            HbcOp::GetById {
                dst: Reg(2),
                obj: Reg(3),
                cache_idx: 0,
                name_id: proto_sid,
            },
            HbcOp::CreateThis {
                dst: Reg(2),
                prototype: Reg(2),
                closure: Reg(3),
            },
            HbcOp::Mov {
                dst: r_this_arg,
                src: Reg(2),
            },
            HbcOp::LoadConstInt {
                dst: r_arg0,
                value: 1,
            },
            HbcOp::Construct {
                dst: Reg(0),
                callee: Reg(3),
                argc: 2,
            },
            HbcOp::SelectObject {
                dst: Reg(0),
                this_obj: Reg(2),
                constructed: Reg(0),
            },
            HbcOp::TryGetById {
                dst: Reg(2),
                obj: Reg(1),
                cache_idx: 0,
                name_id: next_sid,
            },
            HbcOp::Add {
                dst: Reg(0),
                lhs: Reg(0),
                rhs: Reg(2),
            },
            HbcOp::Ret { value: Reg(0) },
        ],
    ));

    // fn2: `SelectObject r2, r2, r0` (`sel_dst == r_this` directly kills `r2` at `sel_pc`!).
    b.add_function(FunctionSpec::new(
        fn_sel_self,
        2,
        frame_size,
        vec![
            HbcOp::LoadParam {
                dst: Reg(3),
                param_idx: 1,
            },
            HbcOp::GetById {
                dst: Reg(2),
                obj: Reg(3),
                cache_idx: 0,
                name_id: proto_sid,
            },
            HbcOp::CreateThis {
                dst: Reg(2),
                prototype: Reg(2),
                closure: Reg(3),
            },
            HbcOp::Mov {
                dst: r_this_arg,
                src: Reg(2),
            },
            HbcOp::Construct {
                dst: Reg(0),
                callee: Reg(3),
                argc: 1,
            },
            HbcOp::SelectObject {
                dst: Reg(2),
                this_obj: Reg(2),
                constructed: Reg(0),
            },
            HbcOp::Ret { value: Reg(2) },
        ],
    ));

    // fn3: `CreateThis r2` inside `try` where `Construct` may throw and the `catch` handler reads `r2`!
    // `r2` genuinely escapes into `catch`, so `CreateThis` MUST expand `OrdinaryCreateFromConstructor`.
    let mut esc_catch_spec = FunctionSpec::new(
        fn_escape_catch,
        2,
        frame_size,
        vec![
            HbcOp::LoadParam {
                dst: Reg(3),
                param_idx: 1,
            }, // 0
            HbcOp::LoadConstUndefined { dst: Reg(2) }, // 1 (`Proxy.prototype === undefined`)
            HbcOp::CreateThis {
                dst: Reg(2),
                prototype: Reg(2),
                closure: Reg(3),
            }, // 2
            HbcOp::Mov {
                dst: r_this_arg,
                src: Reg(2),
            }, // 3 (try [3..5) -> 7)
            HbcOp::Construct {
                dst: Reg(0),
                callee: Reg(3),
                argc: 1,
            }, // 4
            HbcOp::SelectObject {
                dst: Reg(0),
                this_obj: Reg(2),
                constructed: Reg(0),
            }, // 5
            HbcOp::Ret { value: Reg(0) },              // 6
            HbcOp::Catch { dst: Reg(4) },              // 7
            HbcOp::Ret { value: Reg(2) },              // 8: reads escaping `r2`!
        ],
    );
    esc_catch_spec
        .label_exception_handlers
        .push(LabelExceptionHandler {
            start: Label(3),
            end: Label(5),
            target: Label(7),
        });
    b.add_function(esc_catch_spec);

    // fn4: standalone escaping `CreateThis` with `null` prototype -> must guard `proto !== null`
    // and fall back to `Object.prototype`.
    b.add_function(FunctionSpec::new(
        fn_escape_null,
        2,
        frame_size,
        vec![
            HbcOp::LoadParam {
                dst: Reg(3),
                param_idx: 1,
            },
            HbcOp::LoadConstNull { dst: Reg(1) },
            HbcOp::CreateThis {
                dst: Reg(2),
                prototype: Reg(1),
                closure: Reg(3),
            },
            HbcOp::Ret { value: Reg(2) },
        ],
    ));

    let m = build_and_verify(&b);

    // Verify fn1 & fn2 emitted `CallKind::New`, ZERO `Object.create` property loads, and ZERO `AllocObject`!
    for fid in [FuncId::new(1), FuncId::new(2)] {
        let ops = func_ops(&m, fid);
        assert!(
            ops.iter().any(|op| matches!(
                op,
                Op::Call {
                    kind: CallKind::New,
                    ..
                }
            )),
            "expected CallKind::New in {fid:?}"
        );
        assert!(
            !ops.iter().any(|op| matches!(op, Op::AllocObject { .. })),
            "non-escaping CreateThis in {fid:?} must not emit AllocObject"
        );
        assert!(
            !ops.iter().any(|op| match op {
                Op::LoadProp { name, .. } => m.sym.as_str(*name) == Some(create_sid_name),
                _ => false,
            }),
            "non-escaping CreateThis in {fid:?} must not emit Object.create"
        );
    }

    // Verify fn3 & fn4 expanded `OrdinaryCreateFromConstructor` (`TypeOf` + `Object.prototype` + `Object.create`).
    for fid in [FuncId::new(3), FuncId::new(4)] {
        let ops = func_ops(&m, fid);
        assert!(
            ops.iter().any(|op| matches!(
                op,
                Op::UnaryOp {
                    op: UnOp::TypeOf,
                    ..
                }
            )),
            "escaping CreateThis in {fid:?} must type-check prototype"
        );
        assert!(
            ops.iter().any(|op| match op {
                Op::LoadProp { name, .. } => m.sym.as_str(*name) == Some(create_sid_name),
                _ => false,
            }),
            "escaping CreateThis in {fid:?} must call Object.create(use_proto)"
        );
    }
}

#[test]
fn split_exception_handler_ranges_merge_when_laminar_and_stay_separate_on_priority_conflict() {
    let mut b = HbcBuilder::new(HbcVersion::V96);
    let g_name = b.add_identifier("splitIfElseTry");
    let conflict_name = b.add_identifier("priorityConflict");
    let fn_prop = b.add_identifier("work");

    // fn0: `branch-elimination/test-under-try-catch` shape:
    //   0: LoadParam r0, 1
    //   1: GetGlobalObject r1            (EH#1 start = 1)
    //   2: JmpTrue L6, r0
    //   3: TryGetById r2, r1, "work"
    //   4: Jmp L10                       (EH#1 end = 4; 4: Jmp L10 is unprotected exit jump!)
    //   5: Nop/LoadConstZero r2          (unprotected gap)
    //   6: TryGetById r2, r1, "work"     (EH#0 start = 6)
    //   7: Throw r2                      (EH#0 end = 8)
    //   8: Catch r3                      (shared handler = 8)
    //   9: Mov r2, r3
    //  10: Ret r2
    let mut split_spec = FunctionSpec::new(
        g_name,
        2,
        10,
        vec![
            HbcOp::LoadParam {
                dst: Reg(0),
                param_idx: 1,
            }, // 0
            HbcOp::GetGlobalObject { dst: Reg(1) }, // 1
            HbcOp::JmpTrue {
                target: Label(6),
                cond: Reg(0),
            }, // 2
            HbcOp::TryGetById {
                dst: Reg(2),
                obj: Reg(1),
                cache_idx: 0,
                name_id: fn_prop,
            }, // 3
            HbcOp::Jmp { target: Label(10) },       // 4 (unprotected jump between try slices!)
            HbcOp::LoadConstZero { dst: Reg(2) },   // 5
            HbcOp::TryGetById {
                dst: Reg(2),
                obj: Reg(1),
                cache_idx: 0,
                name_id: fn_prop,
            }, // 6
            HbcOp::Throw { value: Reg(2) },         // 7
            HbcOp::Catch { dst: Reg(3) },           // 8
            HbcOp::Mov {
                dst: Reg(2),
                src: Reg(3),
            }, // 9
            HbcOp::Ret { value: Reg(2) },           // 10
        ],
    );
    // Two disjoint ranges `[6..8) -> 8` and `[1..4) -> 8` targeting the exact same handler `8`.
    split_spec
        .label_exception_handlers
        .push(LabelExceptionHandler {
            start: Label(6),
            end: Label(8),
            target: Label(8),
        });
    split_spec
        .label_exception_handlers
        .push(LabelExceptionHandler {
            start: Label(1),
            end: Label(4),
            target: Label(8),
        });
    b.add_function(split_spec);

    // fn1: Priority-inversion guard (`R2-M7`):
    //   EH#0: [1..2) -> 5 (outer handler 5)
    //   EH#1: [2..4) -> 7 (inner handler 7, higher priority on [2..4)!)
    //   EH#2: [2..4) -> 5 (outer handler 5 covering [2..4), which intersects EH#1!)
    // Merging EH#2 into EH#0 (ahead of EH#1) would invert dispatch priority on `[2..4)`,
    // so EH#2 MUST NOT merge into EH#0!
    let mut conflict_spec = FunctionSpec::new(
        conflict_name,
        1,
        10,
        vec![
            HbcOp::GetGlobalObject { dst: Reg(0) }, // 0
            HbcOp::TryGetById {
                dst: Reg(1),
                obj: Reg(0),
                cache_idx: 0,
                name_id: fn_prop,
            }, // 1 (EH#0: [1..2) -> 5)
            HbcOp::TryGetById {
                dst: Reg(2),
                obj: Reg(0),
                cache_idx: 0,
                name_id: fn_prop,
            }, // 2 (EH#1: [2..4) -> 7, EH#2: [2..4) -> 5)
            HbcOp::Add {
                dst: Reg(2),
                lhs: Reg(1),
                rhs: Reg(2),
            }, // 3
            HbcOp::Ret { value: Reg(2) },           // 4
            HbcOp::Catch { dst: Reg(3) },           // 5: outer handler
            HbcOp::Ret { value: Reg(3) },           // 6
            HbcOp::Catch { dst: Reg(4) },           // 7: inner handler
            HbcOp::Ret { value: Reg(4) },           // 8
        ],
    );
    conflict_spec
        .label_exception_handlers
        .push(LabelExceptionHandler {
            start: Label(1),
            end: Label(2),
            target: Label(5),
        });
    conflict_spec
        .label_exception_handlers
        .push(LabelExceptionHandler {
            start: Label(2),
            end: Label(4),
            target: Label(7),
        });
    conflict_spec
        .label_exception_handlers
        .push(LabelExceptionHandler {
            start: Label(2),
            end: Label(5),
            target: Label(5),
        });
    b.add_function(conflict_spec);

    let m = build_and_verify(&b);

    // fn0 merged both slices into ONE `TryRegion`!
    assert_eq!(
        m.func(FuncId::new(0)).unwrap().try_regions.len(),
        1,
        "split ExceptionHandlerInfo slices with identical handler must merge into 1 TryRegion"
    );

    // fn1 kept all 3 `TryRegion`s separate so inner handler `7` retains priority over `5` on `[2..4)`!
    let f1_trs = &m.func(FuncId::new(1)).unwrap().try_regions;
    assert_eq!(f1_trs.len(), 3);
    assert_ne!(f1_trs[1].catches[0].handler, f1_trs[2].catches[0].handler);
}

#[test]
fn debug_data_keeps_local_names_empty_while_preserving_scope_names() {
    for ver in [HbcVersion::V84, HbcVersion::V96] {
        let mut b = HbcBuilder::new(ver);
        let g_name = b.add_identifier("scopedTryCatch");
        let prop_sid = b.add_identifier("val");
        let mut spec = FunctionSpec::new(
            g_name,
            1,
            8,
            vec![
                HbcOp::CreateEnvironment { dst: Reg(0) }, // 0
                HbcOp::GetGlobalObject { dst: Reg(1) },   // 1
                HbcOp::TryGetById {
                    dst: Reg(2),
                    obj: Reg(1),
                    cache_idx: 0,
                    name_id: prop_sid,
                }, // 2 (try [2..4) -> 5)
                HbcOp::StoreToEnvironment {
                    env: Reg(0),
                    slot: 0,
                    value: Reg(2),
                }, // 3
                HbcOp::Ret { value: Reg(2) },             // 4
                HbcOp::Catch { dst: Reg(3) },             // 5
                HbcOp::Ret { value: Reg(3) },             // 6
            ],
        );
        spec.environment_size = 1;
        spec.label_exception_handlers.push(LabelExceptionHandler {
            start: Label(2),
            end: Label(4),
            target: Label(5),
        });
        spec.debug_offsets = Some(FunctionDebugOffsets {
            source_locations: None,
            lexical_or_scope_data: Some(0),
            textified_callees: None,
        });
        b.add_function(spec);

        let dbg_info = if ver.has_scope_desc_debug() {
            HbcDebugInfo {
                filenames: Vec::new(),
                file_regions: Vec::new(),
                function_locations: Vec::new(),
                lexical_entries: Vec::new(),
                scope_descriptors: vec![ScopeDescEntry {
                    offset: 0,
                    parent_scope_offset: None,
                    is_inner_scope: false,
                    is_dynamic: false,
                    raw_flags: 0,
                    variable_names: vec!["a".to_string()],
                }],
                textified_callees: Vec::new(),
            }
        } else {
            HbcDebugInfo {
                filenames: Vec::new(),
                file_regions: Vec::new(),
                function_locations: Vec::new(),
                lexical_entries: vec![LexicalScopeEntry {
                    offset: 0,
                    parent_function_id: None,
                    variable_names: vec!["a".to_string()],
                }],
                scope_descriptors: Vec::new(),
                textified_callees: Vec::new(),
            }
        };
        b.set_debug_info(dbg_info);

        let m = build_and_verify(&b);
        let dbg = m
            .func(FuncId::new(0))
            .unwrap()
            .debug
            .as_ref()
            .expect("DebugData attached");
        assert!(
            dbg.local_names.is_empty(),
            "lexical scope names must not populate DebugData::local_names on {ver:?}"
        );
        assert!(
            dbg.scope_names.is_some(),
            "DebugData::scope_names must remain populated on {ver:?}"
        );
    }
}

#[test]
fn zero_pred_catch_handlers_seal_deterministically_in_try_region_order() {
    // Two non-throwing `try` regions (`LoadConstInt` has `may_throw == false`) with
    // distinct zero-predecessor catch handlers (`L6`, `L8`) sharing the same entry
    // lexical dominator and reading SSA `Reg(0)` (`L1` / `N20` deterministic iteration).
    let mut b = HbcBuilder::new(HbcVersion::V96);
    let fn_name = b.add_identifier("zeroPredHandlers");
    let mut spec = FunctionSpec::new(
        fn_name,
        2,
        8,
        vec![
            HbcOp::LoadParam {
                dst: Reg(0),
                param_idx: 1,
            }, // 0
            HbcOp::LoadConstInt {
                dst: Reg(1),
                value: 11,
            }, // 1 (non-throwing try #0: [1..2) -> 5)
            HbcOp::LoadConstInt {
                dst: Reg(2),
                value: 22,
            }, // 2 (non-throwing try #1: [2..3) -> 7)
            HbcOp::Add {
                dst: Reg(3),
                lhs: Reg(1),
                rhs: Reg(2),
            }, // 3
            HbcOp::Ret { value: Reg(3) }, // 4
            HbcOp::Catch { dst: Reg(4) }, // 5: zero-pred catch #0 reading `Reg(0)`
            HbcOp::Ret { value: Reg(0) }, // 6
            HbcOp::Catch { dst: Reg(5) }, // 7: zero-pred catch #1 reading `Reg(0)`
            HbcOp::Ret { value: Reg(0) }, // 8
        ],
    );
    spec.label_exception_handlers.push(LabelExceptionHandler {
        start: Label(1),
        end: Label(2),
        target: Label(5),
    });
    spec.label_exception_handlers.push(LabelExceptionHandler {
        start: Label(2),
        end: Label(3),
        target: Label(7),
    });
    b.add_function(spec);

    let bytes = b.build().expect("HbcBuilder::build");
    let hbc = HbcFile::decode(&bytes).expect("HbcFile::decode");
    let baseline = build_and_verify(&b);
    for _ in 0..8 {
        let rerun = lift_hbc_with_options(&hbc, LiftOptions::default()).expect("rerun lift");
        modules_structurally_eq(&baseline, &rerun)
            .expect("zero-pred catch lexical dominator registration must be N20 deterministic");
    }
}
