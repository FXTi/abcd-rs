//! Pure-Rust L1 tests for `erek_hbc_ir::lift`: `for..of`, `for..in`, `function*`
//! generators, `async` functions (`spawnAsync`), CommonJS / Metro `ModuleRecord`s,
//! `256 KiB` small-stack deep CFGs, `N20` parallel determinism, and malformed
//! `.hbc` `LiftError` honesty.

use erek_hbc::isa::{
    BigIntId, FunctionId, HbcBuiltin, HbcOp, HbcVersion, Label, Reg, RegExpId, StringId,
};
use erek_hbc::{
    CjsModuleEntry, ExceptionHandlerInfo, FunctionSpec, HbcBuilder, HbcFile, LabelExceptionHandler,
    SldValue,
};
use erek_hbc_ir::lift::{
    DEFAULT_MAX_SLD_ELEMENTS, LiftError, LiftOptions, lift_hbc, lift_hbc_with_options,
};
use erek_ir::{
    ClassRole, FuncId, FunctionKind, Module, ModuleRecordKind, Op, modules_structurally_eq,
    verify_module,
};

fn lift_both_and_verify(hbc: &HbcFile) -> Module {
    let par = lift_hbc_with_options(
        hbc,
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
        hbc,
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

    modules_structurally_eq(&par, &seq).expect("N20 parallel vs sequential structural equality");
    par
}

#[test]
fn for_of_for_in_generators_async_spawn_and_cjs_modules_verify() {
    let mut b = HbcBuilder::new(HbcVersion::V96);
    let g_name = b.add_identifier("global");
    let iter_fn_name = b.add_identifier("loopBoth");
    let gen_outer_name = b.add_identifier("myGen");
    let gen_inner_name = b.add_identifier("?anon_0_myGen");
    let async_fn_name = b.add_identifier("myAsync");
    let async_outer_name = b.add_identifier("?anon_0_myAsync");
    let async_inner_name = b.add_identifier("?anon_1_myAsync");
    let cjs_file_sid = b.add_string("index.js");
    let cjs_fn_name = b.add_identifier("cjsFactory");

    let spawn_idx = HbcBuiltin::HermesBuiltinSpawnAsync
        .to_index(HbcVersion::V96)
        .unwrap();

    b.add_function(FunctionSpec::new(
        g_name,
        1,
        8,
        vec![
            HbcOp::LoadConstUndefined { dst: Reg(0) },
            HbcOp::CreateClosure {
                dst: Reg(1),
                env: Reg(0),
                func_id: FunctionId(1),
            },
            HbcOp::CreateGeneratorClosure {
                dst: Reg(2),
                env: Reg(0),
                func_id: FunctionId(2),
            },
            HbcOp::CreateAsyncClosure {
                dst: Reg(3),
                env: Reg(0),
                func_id: FunctionId(4),
            },
            HbcOp::Ret { value: Reg(3) },
        ],
    ));

    let mut loop_spec = FunctionSpec::new(
        iter_fn_name,
        2,
        12,
        vec![
            HbcOp::LoadParam {
                dst: Reg(0),
                param_idx: 1,
            }, // 0
            HbcOp::Mov {
                dst: Reg(2),
                src: Reg(0),
            }, // 1
            HbcOp::IteratorBegin {
                iter_or_idx: Reg(1),
                source_or_next: Reg(2),
            }, // 2
            HbcOp::IteratorNext {
                dst: Reg(3),
                iter_or_idx: Reg(1),
                source_or_next: Reg(2),
            }, // 3 (try [3..6) -> 7)
            HbcOp::JmpUndefined {
                target: Label(9),
                cond: Reg(1),
            }, // 4
            HbcOp::IteratorClose {
                iter_or_idx: Reg(1),
                ignore_inner_exception: false,
            }, // 5
            HbcOp::Jmp { target: Label(9) }, // 6
            HbcOp::Catch { dst: Reg(4) },    // 7
            HbcOp::IteratorClose {
                iter_or_idx: Reg(1),
                ignore_inner_exception: true,
            }, // 8
            HbcOp::GetPNameList {
                prop_list: Reg(5),
                obj: Reg(0),
                iter_idx: Reg(6),
                list_size: Reg(7),
            }, // 9
            HbcOp::JmpUndefined {
                target: Label(14),
                cond: Reg(5),
            }, // 10
            HbcOp::GetNextPName {
                dst: Reg(8),
                prop_list: Reg(5),
                obj: Reg(0),
                iter_idx: Reg(6),
                list_size: Reg(7),
            }, // 11
            HbcOp::JmpUndefined {
                target: Label(14),
                cond: Reg(8),
            }, // 12
            HbcOp::Jmp { target: Label(11) }, // 13
            HbcOp::Ret { value: Reg(0) },    // 14
        ],
    );
    loop_spec
        .label_exception_handlers
        .push(LabelExceptionHandler {
            start: Label(3),
            end: Label(6),
            target: Label(7),
        });
    b.add_function(loop_spec);

    b.add_function(FunctionSpec::new(
        gen_outer_name,
        1,
        6,
        vec![
            HbcOp::LoadConstUndefined { dst: Reg(0) },
            HbcOp::CreateGenerator {
                dst: Reg(1),
                env: Reg(0),
                func_id: FunctionId(3),
            },
            HbcOp::Ret { value: Reg(1) },
        ],
    ));

    b.add_function(FunctionSpec::new(
        gen_inner_name,
        2,
        8,
        vec![
            HbcOp::StartGenerator, // 0
            HbcOp::ResumeGenerator {
                dst: Reg(0),
                is_return: Reg(1),
            }, // 1
            HbcOp::LoadParam {
                dst: Reg(2),
                param_idx: 1,
            }, // 2
            HbcOp::JmpTrue {
                target: Label(6),
                cond: Reg(2),
            }, // 3
            HbcOp::SaveGenerator { target: Label(8) }, // 4
            HbcOp::Ret { value: Reg(2) }, // 5
            HbcOp::SaveGenerator { target: Label(8) }, // 6
            HbcOp::Ret { value: Reg(0) }, // 7
            HbcOp::ResumeGenerator {
                dst: Reg(3),
                is_return: Reg(1),
            }, // 8
            HbcOp::CompleteGenerator, // 9
            HbcOp::Ret { value: Reg(3) }, // 10
        ],
    ));

    b.add_function(FunctionSpec::new(
        async_fn_name,
        2,
        10,
        vec![
            HbcOp::LoadConstUndefined { dst: Reg(0) },
            HbcOp::ReifyArguments { lazy_reg: Reg(0) },
            HbcOp::LoadParam {
                dst: Reg(1),
                param_idx: 0,
            },
            HbcOp::GetBuiltinClosure {
                dst: Reg(2),
                builtin_idx: spawn_idx,
            },
            HbcOp::LoadConstUndefined { dst: Reg(3) },
            HbcOp::CreateGeneratorClosure {
                dst: Reg(4),
                env: Reg(3),
                func_id: FunctionId(5),
            },
            HbcOp::Call4 {
                dst: Reg(5),
                callee: Reg(2),
                arg0: Reg(3),
                arg1: Reg(4),
                arg2: Reg(1),
                arg3: Reg(0),
            },
            HbcOp::Ret { value: Reg(5) },
        ],
    ));

    b.add_function(FunctionSpec::new(
        async_outer_name,
        1,
        6,
        vec![
            HbcOp::LoadConstUndefined { dst: Reg(0) },
            HbcOp::CreateGenerator {
                dst: Reg(1),
                env: Reg(0),
                func_id: FunctionId(6),
            },
            HbcOp::Ret { value: Reg(1) },
        ],
    ));

    b.add_function(FunctionSpec::new(
        async_inner_name,
        2,
        8,
        vec![
            HbcOp::StartGenerator, // 0
            HbcOp::ResumeGenerator {
                dst: Reg(0),
                is_return: Reg(1),
            }, // 1
            HbcOp::LoadParam {
                dst: Reg(2),
                param_idx: 1,
            }, // 2
            HbcOp::SaveGenerator { target: Label(5) }, // 3
            HbcOp::Ret { value: Reg(2) }, // 4
            HbcOp::ResumeGenerator {
                dst: Reg(3),
                is_return: Reg(1),
            }, // 5
            HbcOp::CompleteGenerator, // 6
            HbcOp::Ret { value: Reg(3) }, // 7
        ],
    ));

    let cjs_fid = b.add_function(FunctionSpec::new(
        cjs_fn_name,
        4,
        8,
        vec![
            HbcOp::LoadParam {
                dst: Reg(0),
                param_idx: 3,
            },
            HbcOp::Ret { value: Reg(0) },
        ],
    ));
    b.add_cjs_module(CjsModuleEntry::Dynamic {
        filename_id: cjs_file_sid,
        function_id: cjs_fid,
    });

    let hbc = HbcFile::decode(&b.build().unwrap()).unwrap();
    let m = lift_both_and_verify(&hbc);

    assert_eq!(
        m.func(FuncId::new(3)).unwrap().kind,
        FunctionKind::Generator
    );
    assert_eq!(m.func(FuncId::new(6)).unwrap().kind, FunctionKind::Async);
    assert!(
        m.func(FuncId::new(3))
            .unwrap()
            .blocks
            .iter()
            .flat_map(|&bb| &m.block(bb).unwrap().insts)
            .any(|&iid| matches!(m.inst(iid).unwrap().op, Op::SuspendGenerator { .. }))
    );
    assert!(
        m.func(FuncId::new(6))
            .unwrap()
            .blocks
            .iter()
            .flat_map(|&bb| &m.block(bb).unwrap().insts)
            .any(|&iid| matches!(m.inst(iid).unwrap().op, Op::Await { .. }))
    );

    assert_eq!(m.classes[0].role, ClassRole::Global);
    assert_eq!(m.classes[1].role, ClassRole::ModuleRecord);
    assert_eq!(m.module_records.len(), 1);
    assert!(matches!(
        m.module_records[0].kind,
        ModuleRecordKind::Cjs { module_id: None }
    ));

    let mut b_metro = HbcBuilder::new(HbcVersion::V96);
    let g2 = b_metro.add_identifier("global");
    let m_fn = b_metro.add_identifier("mod42");
    b_metro.add_function(FunctionSpec::new(
        g2,
        1,
        4,
        vec![
            HbcOp::LoadConstUndefined { dst: Reg(0) },
            HbcOp::Ret { value: Reg(0) },
        ],
    ));
    let m_fid = b_metro.add_function(FunctionSpec::new(
        m_fn,
        4,
        4,
        vec![
            HbcOp::LoadConstUndefined { dst: Reg(0) },
            HbcOp::Ret { value: Reg(0) },
        ],
    ));
    b_metro.add_cjs_module(CjsModuleEntry::Static {
        module_id: 42,
        function_id: m_fid,
    });
    let m_static = lift_both_and_verify(&HbcFile::decode(&b_metro.build().unwrap()).unwrap());
    assert!(matches!(
        m_static.module_records[0].kind,
        ModuleRecordKind::Metro { module_id: 42 }
    ));
}

#[test]
fn small_256kib_stack_lifts_deep_1200_block_cfg_without_recursion() {
    let mut b = HbcBuilder::new(HbcVersion::V96);
    let g_name = b.add_identifier("deepCfg");
    let depth = 1_200u32;
    let mut ops = Vec::with_capacity((depth as usize) * 2 + 4);
    ops.push(HbcOp::LoadParam {
        dst: Reg(0),
        param_idx: 1,
    });
    ops.push(HbcOp::LoadConstZero { dst: Reg(1) });
    for i in 0..depth {
        let next_lbl = Label(2 + (i + 1) * 2);
        ops.push(HbcOp::Inc {
            dst: Reg(1),
            src: Reg(1),
        });
        ops.push(HbcOp::JmpTrue {
            target: next_lbl,
            cond: Reg(0),
        });
    }
    ops.push(HbcOp::Ret { value: Reg(1) });
    b.add_function(FunctionSpec::new(g_name, 2, 8, ops));

    let raw = b.build().unwrap();
    let hbc = HbcFile::decode(&raw).unwrap();

    let handle = std::thread::Builder::new()
        .name("hbc-lift-256k".to_string())
        .stack_size(256 * 1024)
        .spawn(move || {
            let m = lift_hbc_with_options(
                &hbc,
                LiftOptions {
                    retain_tail_capacity: false,
                    parallel: false,
                    ..Default::default()
                },
            )
            .expect("deep CFG must lift on 256 KiB stack");
            let rep = verify_module(&m);
            assert!(rep.is_ok(), "deep CFG verify errors: {:?}", rep.errors);
        })
        .expect("spawn 256 KiB thread");
    handle
        .join()
        .expect("256 KiB thread must not overflow stack");
}

#[test]
fn malformed_hbc_inputs_return_typed_lift_errors_without_panicking() {
    let mut b = HbcBuilder::new(HbcVersion::V96);
    let g_name = b.add_identifier("global");
    b.add_function(FunctionSpec::new(
        g_name,
        1,
        10,
        vec![
            HbcOp::LoadConstUndefined { dst: Reg(0) },
            HbcOp::Ret { value: Reg(0) },
        ],
    ));
    let base_hbc = HbcFile::decode(&b.build().unwrap()).unwrap();

    let mut bad = base_hbc.clone();
    bad.header.global_code_index = 99;
    assert!(matches!(
        lift_hbc(&bad),
        Err(LiftError::InvalidGlobalCodeIndex { index: 99, .. })
    ));

    let mut bad = base_hbc.clone();
    bad.functions[0].instructions[0].op = HbcOp::LoadConstString {
        dst: Reg(0),
        str_id: StringId(999),
    };
    assert!(matches!(
        lift_hbc(&bad),
        Err(LiftError::InvalidStringId {
            id: StringId(999),
            ..
        })
    ));

    let mut bad = base_hbc.clone();
    bad.functions[0].instructions[0].op = HbcOp::CreateClosure {
        dst: Reg(0),
        env: Reg(0),
        func_id: FunctionId(77),
    };
    assert!(matches!(
        lift_hbc(&bad),
        Err(LiftError::InvalidFunctionId {
            id: FunctionId(77),
            ..
        })
    ));

    let mut bad = base_hbc.clone();
    bad.functions[0].instructions[0].op = HbcOp::LoadConstBigInt {
        dst: Reg(0),
        bigint_id: BigIntId(5),
    };
    assert!(matches!(
        lift_hbc(&bad),
        Err(LiftError::InvalidBigIntId {
            id: BigIntId(5),
            ..
        })
    ));

    let mut bad = base_hbc.clone();
    bad.functions[0].instructions[0].op = HbcOp::CreateRegExp {
        dst: Reg(0),
        pattern_id: StringId(0),
        flags_id: StringId(0),
        regexp_id: RegExpId(3),
    };
    assert!(matches!(
        lift_hbc(&bad),
        Err(LiftError::InvalidRegExpId {
            id: RegExpId(3),
            ..
        })
    ));

    let mut bad = base_hbc.clone();
    bad.functions[0].instructions[0].op = HbcOp::GetBuiltinClosure {
        dst: Reg(0),
        builtin_idx: 250,
    };
    assert!(matches!(
        lift_hbc(&bad),
        Err(LiftError::InvalidBuiltinIndex {
            builtin_idx: 250,
            ..
        })
    ));

    let mut bad = base_hbc.clone();
    bad.functions[0].instructions[0].op = HbcOp::NewArrayWithBuffer {
        dst: Reg(0),
        size_hint: 2,
        static_elements: 2,
        array_buf_idx: 500,
    };
    assert!(matches!(
        lift_hbc(&bad),
        Err(LiftError::InvalidSldLiteral { .. })
    ));

    let mut bad = base_hbc.clone();
    bad.functions[0].frame_size = 8;
    bad.functions[0].instructions[0].op = HbcOp::Call {
        dst: Reg(0),
        callee: Reg(0),
        argc: 5,
    };
    assert!(matches!(
        lift_hbc(&bad),
        Err(LiftError::InvalidCallFrameSlot { argc: 5, .. })
    ));

    let mut bad = base_hbc.clone();
    bad.functions[0].param_count_incl_this = 70_000;
    assert!(matches!(
        lift_hbc(&bad),
        Err(LiftError::ParamCountOverflow { count: 70_000, .. })
    ));

    let mut bad = base_hbc.clone();
    bad.functions[0].instructions[0].op = HbcOp::Mov {
        dst: Reg(70_000),
        src: Reg(0),
    };
    assert!(matches!(
        lift_hbc(&bad),
        Err(LiftError::RegIndexOverflow { reg: 70_000, .. })
    ));

    let mut bad = base_hbc.clone();
    bad.functions[0]
        .exception_handlers
        .push(ExceptionHandlerInfo {
            start: 1,
            end: 2,
            target: 0,
        });
    assert!(matches!(
        lift_hbc(&bad),
        Err(LiftError::InvalidExceptionHandler { .. })
    ));

    let mut bad = base_hbc.clone();
    bad.functions[0].instructions.clear();
    bad.functions[0].forensic_unlinked = Some(Vec::new());
    assert!(matches!(
        lift_hbc(&bad),
        Err(LiftError::UnlinkedForensicFunction { .. })
    ));

    let mut bad = base_hbc;
    bad.functions[0].instructions[1].op = HbcOp::Jmp { target: Label(99) };
    assert!(matches!(lift_hbc(&bad), Err(LiftError::Cfg { .. })));
}

#[test]
fn sld_materialization_budget_rejects_excess_identically_in_parallel_and_sequential() {
    assert_eq!(DEFAULT_MAX_SLD_ELEMENTS, 4_000_000);
    assert_eq!(
        LiftOptions::default().max_sld_elements,
        DEFAULT_MAX_SLD_ELEMENTS
    );

    let mut b = HbcBuilder::new(HbcVersion::V96);
    let g_name = b.add_identifier("global");
    let f1_name = b.add_identifier("worker1");
    let f2_name = b.add_identifier("worker2");

    let arr_20: Vec<SldValue> = (0..20).map(SldValue::Integer).collect();
    let arr_idx = b.append_array_sld(&arr_20).unwrap();

    let mut obj_keys = Vec::with_capacity(15);
    let mut obj_vals = Vec::with_capacity(15);
    for i in 0..15 {
        let kid = b.add_identifier(&format!("k{i}"));
        obj_keys.push(SldValue::String(kid));
        obj_vals.push(SldValue::Integer(i));
    }
    let (obj_k_idx, obj_v_idx) = b.append_object_sld(&obj_keys, &obj_vals).unwrap();

    // `fn0` charges `20 + 15 * 2 = 50` cumulative SLD elements.
    b.add_function(FunctionSpec::new(
        g_name,
        1,
        8,
        vec![
            HbcOp::NewArrayWithBuffer {
                dst: Reg(0),
                size_hint: 20,
                static_elements: 20,
                array_buf_idx: arr_idx,
            },
            HbcOp::NewObjectWithBuffer {
                dst: Reg(1),
                size_hint: 15,
                static_elements: 15,
                key_buf_idx: obj_k_idx,
                val_buf_idx: obj_v_idx,
            },
            HbcOp::LoadConstUndefined { dst: Reg(2) },
            HbcOp::CreateClosure {
                dst: Reg(3),
                env: Reg(2),
                func_id: FunctionId(1),
            },
            HbcOp::CreateClosure {
                dst: Reg(4),
                env: Reg(2),
                func_id: FunctionId(2),
            },
            HbcOp::Ret { value: Reg(3) },
        ],
    ));

    // `fn1` charges `20` at pc #0 (`70`), `30` at pc #1 (`100`, exact budget boundary),
    // and `20` at pc #2 (`120 > 100` -> deterministic failure site!).
    b.add_function(FunctionSpec::new(
        f1_name,
        1,
        6,
        vec![
            HbcOp::NewArrayWithBuffer {
                dst: Reg(0),
                size_hint: 20,
                static_elements: 20,
                array_buf_idx: arr_idx,
            }, // pc #0 -> total 70
            HbcOp::NewObjectWithBuffer {
                dst: Reg(1),
                size_hint: 15,
                static_elements: 15,
                key_buf_idx: obj_k_idx,
                val_buf_idx: obj_v_idx,
            }, // pc #1 -> total 100
            HbcOp::NewArrayWithBuffer {
                dst: Reg(2),
                size_hint: 20,
                static_elements: 20,
                array_buf_idx: arr_idx,
            }, // pc #2 -> total 120 (> 100)
            HbcOp::Ret { value: Reg(2) },
        ],
    ));

    // `fn2` charges another `30` (`total 150`) so parallel workers would race if
    // budget enforcement happened outside sequential `prescan_module`.
    b.add_function(FunctionSpec::new(
        f2_name,
        1,
        4,
        vec![
            HbcOp::NewObjectWithBuffer {
                dst: Reg(0),
                size_hint: 15,
                static_elements: 15,
                key_buf_idx: obj_k_idx,
                val_buf_idx: obj_v_idx,
            },
            HbcOp::Ret { value: Reg(0) },
        ],
    ));

    let hbc = HbcFile::decode(&b.build().unwrap()).unwrap();

    // Exact 150-element budget succeeds in both modes.
    let ok_par = lift_hbc_with_options(
        &hbc,
        LiftOptions {
            max_sld_elements: 150,
            parallel: true,
            ..Default::default()
        },
    )
    .expect("150 budget must allow exactly 150 cumulative SLD elements");
    assert!(verify_module(&ok_par).is_ok());

    // 100-element budget fails deterministically at `(FunctionId(1), pc = 2)` in both modes.
    let err_par = lift_hbc_with_options(
        &hbc,
        LiftOptions {
            max_sld_elements: 100,
            parallel: true,
            ..Default::default()
        },
    )
    .expect_err("parallel lift must reject SLD budget overflow");
    let err_seq = lift_hbc_with_options(
        &hbc,
        LiftOptions {
            max_sld_elements: 100,
            parallel: false,
            ..Default::default()
        },
    )
    .expect_err("sequential lift must reject SLD budget overflow");

    assert_eq!(err_par, err_seq, "N20 identical error across parallel/seq");
    assert_eq!(
        err_par,
        LiftError::InvalidSldLiteral {
            func_id: FunctionId(1),
            pc: 2,
            detail: "cumulative SLD elements 120 exceed max_sld_elements budget 100".to_string(),
        }
    );
}

#[test]
fn huge_frame_size_and_argc_rejected_immediately() {
    let mut b = HbcBuilder::new(HbcVersion::V96);
    let g_name = b.add_identifier("global");
    b.add_function(FunctionSpec::new(
        g_name,
        1,
        4,
        vec![
            HbcOp::LoadConstUndefined { dst: Reg(0) },
            HbcOp::Ret { value: Reg(0) },
        ],
    ));
    let mut file = HbcFile::decode(&b.build().unwrap()).unwrap();
    file.functions[0].frame_size = 0xFFFF_FFFF;
    file.functions[0].instructions[0].op = HbcOp::CallBuiltin {
        dst: Reg(0),
        builtin_idx: 0,
        argc: 0xFFFF_FFF0,
    };
    assert!(matches!(
        lift_hbc(&file),
        Err(LiftError::RegIndexOverflow {
            func_id: FunctionId(0),
            reg: 0xFFFF_FFFF,
        })
    ));
}

#[test]
fn generator_set_delegated_emits_set_generator_state_marker() {
    let (ver, set_del_idx) = [
        HbcVersion::V99,
        HbcVersion::V98,
        HbcVersion::V96,
        HbcVersion::V89,
        HbcVersion::V84,
    ]
    .into_iter()
    .find_map(|v| {
        HbcBuiltin::HermesBuiltinGeneratorSetDelegated
            .to_index(v)
            .map(|idx| (v, idx))
    })
    .expect("HermesBuiltinGeneratorSetDelegated present in supported version");
    let mut b = HbcBuilder::new(ver);
    let g_name = b.add_identifier("global");
    let gen_name = b.add_identifier("?anon_0_gen");
    b.add_function(FunctionSpec::new(
        g_name,
        1,
        6,
        vec![
            HbcOp::LoadConstUndefined { dst: Reg(0) },
            HbcOp::CreateGenerator {
                dst: Reg(1),
                env: Reg(0),
                func_id: FunctionId(1),
            },
            HbcOp::Ret { value: Reg(1) },
        ],
    ));
    b.add_function(FunctionSpec::new(
        gen_name,
        1,
        8,
        vec![
            HbcOp::StartGenerator,
            HbcOp::ResumeGenerator {
                dst: Reg(0),
                is_return: Reg(1),
            },
            HbcOp::CallBuiltin {
                dst: Reg(2),
                builtin_idx: set_del_idx,
                argc: 1,
            },
            HbcOp::SaveGenerator { target: Label(5) },
            HbcOp::Ret { value: Reg(0) },
            HbcOp::ResumeGenerator {
                dst: Reg(3),
                is_return: Reg(1),
            },
            HbcOp::CompleteGenerator,
            HbcOp::Ret { value: Reg(3) },
        ],
    ));
    let hbc = HbcFile::decode(&b.build().unwrap()).unwrap();
    let m = lift_hbc(&hbc).expect("lift delegated generator");
    assert!(verify_module(&m).is_ok());
    let ops: Vec<&Op> = m
        .func(FuncId::new(1))
        .unwrap()
        .blocks
        .iter()
        .flat_map(|&bb| &m.block(bb).unwrap().insts)
        .map(|&iid| &m.inst(iid).unwrap().op)
        .collect();
    let set_pos = ops
        .iter()
        .position(|op| matches!(op, Op::SetGeneratorState { state: 1, .. }))
        .expect("expected Op::SetGeneratorState { state: 1, .. }");
    let suspend_pos = ops
        .iter()
        .position(|op| matches!(op, Op::SuspendGenerator { .. }))
        .expect("expected Op::SuspendGenerator");
    assert!(set_pos < suspend_pos);
}
