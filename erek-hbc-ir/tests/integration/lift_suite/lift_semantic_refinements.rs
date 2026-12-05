//! Semantic refinement tests for `erek_hbc_ir::lift` (`ADR-26` §2, `#110`):
//! 1. `func.flags.strict_mode` propagation to [`Modifiers::STRICT`];
//! 2. Declared `DeclareGlobalVar` (`TryStoreGlobal`) vs undeclared global stores
//!    (`StoreProp` on `PutById`, `StoreGlobal` on `TryPutById`);
//! 3. `LoadParam` beyond `func.param_count_incl_this` (`GetUnmappedArgs` + `LoadPropDyn`)
//!    for default-valued parameters without altering `Function.length`;
//! 4. Coroutine `ResumeGenerator::is_return` handling: `spawnAsync` `async` functions fold
//!    unreachable `.return()` arms, while `function*` generators emit `GetResumeMode` +
//!    `StrictEq(0)` (`ResumeMode::Return`) and preserve `.return()` / `finally` cleanup paths (`M2`).

use erek_hbc::isa::{FunctionId, HbcBuiltin, HbcOp, HbcVersion, Label, Reg, StringId};
use erek_hbc::{FunctionSpec, HbcBuilder, HbcFile, LabelExceptionHandler};
use erek_hbc_ir::lift::{LiftError, LiftOptions, lift_hbc, lift_hbc_with_options};
use erek_ir::{
    CmpOp, Const, FuncId, FunctionKind, Modifiers, Module, Op, ResumeMode, ValueDef,
    modules_structurally_eq, verify_module,
};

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
fn strict_mode_flag_propagates_to_modifiers_strict() {
    let mut b = HbcBuilder::new(HbcVersion::V96);
    let sloppy_name = b.add_identifier("sloppyGlobal");
    let strict_name = b.add_identifier("strictHelper");

    b.add_function(FunctionSpec::new(
        sloppy_name,
        1,
        4,
        vec![
            HbcOp::LoadConstUndefined { dst: Reg(0) },
            HbcOp::CreateClosure {
                dst: Reg(1),
                env: Reg(0),
                func_id: FunctionId(1),
            },
            HbcOp::Ret { value: Reg(1) },
        ],
    ));

    let mut strict_spec = FunctionSpec::new(
        strict_name,
        1,
        4,
        vec![
            HbcOp::LoadConstUndefined { dst: Reg(0) },
            HbcOp::Ret { value: Reg(0) },
        ],
    );
    strict_spec.strict_mode = true;
    b.add_function(strict_spec);

    let m = build_and_verify(&b);
    assert!(
        !m.func(FuncId::new(0))
            .unwrap()
            .modifiers
            .contains(Modifiers::STRICT)
    );
    assert!(
        m.func(FuncId::new(1))
            .unwrap()
            .modifiers
            .contains(Modifiers::STRICT)
    );
}

#[test]
fn declared_global_vars_distinguish_put_by_id_and_try_put_by_id() {
    let mut b = HbcBuilder::new(HbcVersion::V96);
    let g_name = b.add_identifier("global");
    let helper_name = b.add_identifier("strictWriter");
    let decl_sid = b.add_identifier("declVar");
    let undecl_sloppy_sid = b.add_identifier("undeclSloppy");
    let undecl_strict_sid = b.add_identifier("undeclStrict");

    b.add_function(FunctionSpec::new(
        g_name,
        1,
        6,
        vec![
            HbcOp::DeclareGlobalVar { name_id: decl_sid },
            HbcOp::GetGlobalObject { dst: Reg(0) },
            HbcOp::LoadConstInt {
                dst: Reg(1),
                value: 10,
            },
            HbcOp::PutById {
                obj: Reg(0),
                value: Reg(1),
                cache_idx: 0,
                name_id: decl_sid,
            },
            HbcOp::PutById {
                obj: Reg(0),
                value: Reg(1),
                cache_idx: 0,
                name_id: undecl_sloppy_sid,
            },
            HbcOp::LoadConstUndefined { dst: Reg(2) },
            HbcOp::CreateClosure {
                dst: Reg(3),
                env: Reg(2),
                func_id: FunctionId(1),
            },
            HbcOp::Ret { value: Reg(3) },
        ],
    ));

    let mut strict_spec = FunctionSpec::new(
        helper_name,
        1,
        6,
        vec![
            HbcOp::GetGlobalObject { dst: Reg(0) },
            HbcOp::LoadConstInt {
                dst: Reg(1),
                value: 20,
            },
            HbcOp::TryPutById {
                obj: Reg(0),
                value: Reg(1),
                cache_idx: 0,
                name_id: decl_sid,
            },
            HbcOp::TryPutById {
                obj: Reg(0),
                value: Reg(1),
                cache_idx: 0,
                name_id: undecl_strict_sid,
            },
            HbcOp::Ret { value: Reg(1) },
        ],
    );
    strict_spec.strict_mode = true;
    b.add_function(strict_spec);

    let m = build_and_verify(&b);

    let ops0 = func_ops(&m, FuncId::new(0));
    assert!(ops0.iter().any(
        |op| matches!(op, Op::TryStoreGlobal { name, .. } if m.sym.resolve(*name) == Some("declVar"))
    ));
    assert!(ops0.iter().any(
        |op| matches!(op, Op::StoreProp { name, .. } if m.sym.resolve(*name) == Some("undeclSloppy"))
    ));
    assert!(!ops0.iter().any(
        |op| matches!(op, Op::TryStoreGlobal { name, .. } if m.sym.resolve(*name) == Some("undeclSloppy"))
    ));

    let ops1 = func_ops(&m, FuncId::new(1));
    assert!(ops1.iter().any(
        |op| matches!(op, Op::TryStoreGlobal { name, .. } if m.sym.resolve(*name) == Some("declVar"))
    ));
    assert!(ops1.iter().any(
        |op| matches!(op, Op::StoreGlobal { name, .. } if m.sym.resolve(*name) == Some("undeclStrict"))
    ));

    // Out-of-bounds `DeclareGlobalVar` string ID fails honestly during pre-scan.
    let mut hbc = HbcFile::decode(&b.build().unwrap()).unwrap();
    hbc.functions[0].instructions[0].op = HbcOp::DeclareGlobalVar {
        name_id: StringId(9999),
    };
    assert!(matches!(
        lift_hbc(&hbc),
        Err(LiftError::InvalidStringId {
            id: StringId(9999),
            ..
        })
    ));
}

#[test]
fn load_param_beyond_param_count_incl_this_reads_unmapped_args() {
    let mut b = HbcBuilder::new(HbcVersion::V96);
    let g_name = b.add_identifier("global");
    let fn_name = b.add_identifier("withDefaults");

    b.add_function(FunctionSpec::new(
        g_name,
        1,
        4,
        vec![
            HbcOp::LoadConstUndefined { dst: Reg(0) },
            HbcOp::CreateClosure {
                dst: Reg(1),
                env: Reg(0),
                func_id: FunctionId(1),
            },
            HbcOp::Ret { value: Reg(1) },
        ],
    ));

    // `param_count_incl_this = 2` (`Function.length == 1`: `this` + `a`), while `b` (`param_idx = 2`)
    // and `c` (`param_idx = 3`, inside a `try` block with handler-live `Reg(2)`) have defaults.
    let mut spec = FunctionSpec::new(
        fn_name,
        2,
        8,
        vec![
            HbcOp::LoadParam {
                dst: Reg(0),
                param_idx: 1,
            }, // 0: formal `params[1]`
            HbcOp::LoadParam {
                dst: Reg(1),
                param_idx: 2,
            }, // 1: `arguments[1]`
            HbcOp::LoadConstZero { dst: Reg(2) }, // 2: handler-live seed
            HbcOp::LoadParam {
                dst: Reg(2),
                param_idx: 3,
            }, // 3 (in try [3..5)): `arguments[2]` (`LoadPropDyn` may_throw)
            HbcOp::Add {
                dst: Reg(3),
                lhs: Reg(0),
                rhs: Reg(1),
            }, // 4
            HbcOp::Add {
                dst: Reg(4),
                lhs: Reg(3),
                rhs: Reg(2),
            }, // 5
            HbcOp::Ret { value: Reg(4) },         // 6
            HbcOp::Catch { dst: Reg(5) },         // 7
            HbcOp::Ret { value: Reg(2) },         // 8: reads handler-live `Reg(2)`
        ],
    );
    spec.label_exception_handlers.push(LabelExceptionHandler {
        start: Label(3),
        end: Label(5),
        target: Label(7),
    });
    b.add_function(spec);

    let m = build_and_verify(&b);
    let fd = m.func(FuncId::new(1)).unwrap();
    assert_eq!(fd.params.len(), 2, "Function.length must remain 1");

    let ops = func_ops(&m, FuncId::new(1));
    assert_eq!(
        ops.iter()
            .filter(|op| matches!(op, Op::GetUnmappedArgs))
            .count(),
        2
    );
    let dyn_indices: Vec<u32> = ops
        .iter()
        .filter_map(|op| match op {
            Op::LoadPropDyn { key, .. } => match m.value(*key)?.def {
                ValueDef::Inst(iid) => match m.inst(iid)?.op {
                    Op::LoadConst(cid) => match m.consts.get(cid)? {
                        Const::Int32(idx) => Some(*idx),
                        _ => None,
                    },
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        })
        .collect();
    assert_eq!(dyn_indices, vec![1, 2]);
}

#[test]
fn async_spawn_folds_unreachable_is_return_while_generators_preserve_return_cleanup() {
    let mut b = HbcBuilder::new(HbcVersion::V96);
    let g_name = b.add_identifier("global");
    let async_fn_name = b.add_identifier("myAsync");
    let async_outer_name = b.add_identifier("?anon_0_myAsync");
    let async_inner_name = b.add_identifier("?anon_1_myAsync");
    let gen_outer_true_name = b.add_identifier("genOuterTrue");
    let gen_inner_true_name = b.add_identifier("?anon_0_genTrue");
    let gen_outer_false_name = b.add_identifier("genOuterFalse");
    let gen_inner_false_name = b.add_identifier("?anon_0_genFalse");
    let on_next_sid = b.add_identifier("onNext");
    let on_finally_ret_sid = b.add_identifier("onFinallyReturn");
    let on_false_ret_sid = b.add_identifier("onFalseFallthroughReturn");

    let spawn_idx = HbcBuiltin::HermesBuiltinSpawnAsync
        .to_index(HbcVersion::V96)
        .unwrap();

    // fn0: global referencing `myAsync` (fn1), `genOuterTrue` (fn4), and `genOuterFalse` (fn6).
    b.add_function(FunctionSpec::new(
        g_name,
        1,
        6,
        vec![
            HbcOp::LoadConstUndefined { dst: Reg(0) },
            HbcOp::CreateAsyncClosure {
                dst: Reg(1),
                env: Reg(0),
                func_id: FunctionId(1),
            },
            HbcOp::CreateGeneratorClosure {
                dst: Reg(2),
                env: Reg(0),
                func_id: FunctionId(4),
            },
            HbcOp::CreateGeneratorClosure {
                dst: Reg(3),
                env: Reg(0),
                func_id: FunctionId(6),
            },
            HbcOp::Ret { value: Reg(1) },
        ],
    ));

    // fn1..=fn3: `spawnAsync` `async` function (`FunctionKind::Async`) whose dead `.return()`
    // `JmpTrue` and `JmpFalse` arms continue to fold to unconditional `Op::Branch`.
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
                func_id: FunctionId(2),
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
                func_id: FunctionId(3),
            },
            HbcOp::Ret { value: Reg(1) },
        ],
    ));
    let mut async_inner = FunctionSpec::new(
        async_inner_name,
        2,
        8,
        vec![
            HbcOp::StartGenerator, // 0
            HbcOp::ResumeGenerator {
                dst: Reg(0),
                is_return: Reg(1),
            }, // 1
            HbcOp::JmpTrue {
                target: Label(4),
                cond: Reg(1),
            }, // 2 -> folds to fallthrough `Label(3)`
            HbcOp::Jmp { target: Label(6) }, // 3: normal resume path -> 6
            HbcOp::CompleteGenerator, // 4: DEAD `is_return` block
            HbcOp::Ret { value: Reg(0) }, // 5: DEAD `is_return` return
            HbcOp::LoadParam {
                dst: Reg(2),
                param_idx: 1,
            }, // 6
            HbcOp::ToNumber {
                dst: Reg(2),
                src: Reg(2),
            }, // 7 (try slice 1: [6..10))
            HbcOp::SaveGenerator { target: Label(10) }, // 8: await `Reg(2)`
            HbcOp::Ret { value: Reg(2) }, // 9
            HbcOp::ResumeGenerator {
                dst: Reg(3),
                is_return: Reg(1),
            }, // 10
            HbcOp::JmpFalse {
                target: Label(14),
                cond: Reg(1),
            }, // 11 -> folds directly to `Label(14)`
            HbcOp::CompleteGenerator, // 12: DEAD `is_return` block
            HbcOp::Ret { value: Reg(3) }, // 13: DEAD `is_return` return
            HbcOp::ToNumber {
                dst: Reg(3),
                src: Reg(3),
            }, // 14 (try slice 2: [14..17))
            HbcOp::CompleteGenerator, // 15
            HbcOp::Ret { value: Reg(3) }, // 16
            HbcOp::Catch { dst: Reg(4) }, // 17
            HbcOp::CompleteGenerator, // 18
            HbcOp::Ret { value: Reg(4) }, // 19
        ],
    );
    async_inner
        .label_exception_handlers
        .push(LabelExceptionHandler {
            start: Label(6),
            end: Label(10),
            target: Label(17),
        });
    async_inner
        .label_exception_handlers
        .push(LabelExceptionHandler {
            start: Label(14),
            end: Label(17),
            target: Label(17),
        });
    b.add_function(async_inner);

    // fn4..=fn5: `function*` generator (`FunctionKind::Generator`) using `JmpTrue(is_return)`
    // into a `.return()` / `finally` cleanup block (`Label(15)`).
    b.add_function(FunctionSpec::new(
        gen_outer_true_name,
        1,
        6,
        vec![
            HbcOp::LoadConstUndefined { dst: Reg(0) },
            HbcOp::CreateGenerator {
                dst: Reg(1),
                env: Reg(0),
                func_id: FunctionId(5),
            },
            HbcOp::Ret { value: Reg(1) },
        ],
    ));
    let mut gen_inner_true = FunctionSpec::new(
        gen_inner_true_name,
        3,
        10,
        vec![
            HbcOp::StartGenerator, // 0
            HbcOp::ResumeGenerator {
                dst: Reg(0),
                is_return: Reg(1),
            }, // 1
            HbcOp::JmpTrue {
                target: Label(4),
                cond: Reg(1),
            }, // 2: live early `.return()` check
            HbcOp::Jmp { target: Label(6) }, // 3
            HbcOp::CompleteGenerator, // 4
            HbcOp::Ret { value: Reg(0) }, // 5
            HbcOp::LoadParam {
                dst: Reg(2),
                param_idx: 1,
            }, // 6 (`val`, try slice 1: [6..10))
            HbcOp::LoadParam {
                dst: Reg(3),
                param_idx: 2,
            }, // 7 (`sink`)
            HbcOp::SaveGenerator { target: Label(10) }, // 8: yield `Reg(2)`
            HbcOp::Ret { value: Reg(2) }, // 9
            HbcOp::ResumeGenerator {
                dst: Reg(4),
                is_return: Reg(1),
            }, // 10
            HbcOp::JmpTrue {
                target: Label(15),
                cond: Reg(1),
            }, // 11: live `.return()` -> `finally` cleanup `Label(15)`
            HbcOp::PutById {
                obj: Reg(3),
                value: Reg(4),
                cache_idx: 0,
                name_id: on_next_sid,
            }, // 12: `.next()` branch (try slice 2: [12..15))
            HbcOp::CompleteGenerator, // 13
            HbcOp::Ret { value: Reg(4) }, // 14
            HbcOp::LoadConstTrue { dst: Reg(5) }, // 15: `.return()` / `finally` cleanup branch
            HbcOp::PutById {
                obj: Reg(3),
                value: Reg(5),
                cache_idx: 0,
                name_id: on_finally_ret_sid,
            }, // 16
            HbcOp::CompleteGenerator, // 17
            HbcOp::Ret { value: Reg(4) }, // 18
            HbcOp::Catch { dst: Reg(6) }, // 19
            HbcOp::Throw { value: Reg(6) }, // 20
        ],
    );
    gen_inner_true
        .label_exception_handlers
        .push(LabelExceptionHandler {
            start: Label(6),
            end: Label(10),
            target: Label(19),
        });
    gen_inner_true
        .label_exception_handlers
        .push(LabelExceptionHandler {
            start: Label(12),
            end: Label(15),
            target: Label(19),
        });
    b.add_function(gen_inner_true);

    // fn6..=fn7: `function*` generator using `JmpFalse(is_return)` where fallthrough is `ret_bb`.
    b.add_function(FunctionSpec::new(
        gen_outer_false_name,
        1,
        6,
        vec![
            HbcOp::LoadConstUndefined { dst: Reg(0) },
            HbcOp::CreateGenerator {
                dst: Reg(1),
                env: Reg(0),
                func_id: FunctionId(7),
            },
            HbcOp::Ret { value: Reg(1) },
        ],
    ));
    b.add_function(FunctionSpec::new(
        gen_inner_false_name,
        2,
        8,
        vec![
            HbcOp::StartGenerator, // 0
            HbcOp::LoadParam {
                dst: Reg(2),
                param_idx: 1,
            }, // 1 (`sink`)
            HbcOp::SaveGenerator { target: Label(4) }, // 2
            HbcOp::Ret { value: Reg(2) }, // 3
            HbcOp::ResumeGenerator {
                dst: Reg(3),
                is_return: Reg(1),
            }, // 4
            HbcOp::JmpFalse {
                target: Label(10),
                cond: Reg(1),
            }, // 5: `.next()` -> 10, `.return()` -> fallthrough 6
            HbcOp::LoadConstTrue { dst: Reg(4) }, // 6
            HbcOp::PutById {
                obj: Reg(2),
                value: Reg(4),
                cache_idx: 0,
                name_id: on_false_ret_sid,
            }, // 7
            HbcOp::CompleteGenerator, // 8
            HbcOp::Ret { value: Reg(3) }, // 9
            HbcOp::PutById {
                obj: Reg(2),
                value: Reg(3),
                cache_idx: 0,
                name_id: on_next_sid,
            }, // 10
            HbcOp::CompleteGenerator, // 11
            HbcOp::Ret { value: Reg(3) }, // 12
        ],
    ));

    let m = build_and_verify(&b);

    // 1. `async` inner body (`FuncId(3)`): `folded_resume_jmp` folds both `is_return` jumps.
    let async_fd = m.func(FuncId::new(3)).unwrap();
    assert_eq!(async_fd.kind, FunctionKind::Async);
    let async_ops = func_ops(&m, FuncId::new(3));
    assert!(
        !async_ops
            .iter()
            .any(|op| matches!(op, Op::CondBranch { .. })),
        "async spawnAsync ResumeGenerator is_return branches must fold: {async_ops:?}"
    );
    assert!(
        !async_ops
            .iter()
            .any(|op| matches!(op, Op::GetResumeMode { .. })),
        "async spawnAsync must not emit GetResumeMode"
    );
    assert_eq!(async_fd.try_regions.len(), 1);

    // 2. `function*` generator (`FuncId(5)`): emits `GetResumeMode === 0` (`ResumeMode::Return`)
    //    and keeps BOTH `.next()` (`onNext`) and `.return()` (`onFinallyReturn`) live!
    assert_eq!(ResumeMode::Return.code(), 0);
    let gen_true_fd = m.func(FuncId::new(5)).unwrap();
    assert_eq!(gen_true_fd.kind, FunctionKind::Generator);
    let gen_true_ops = func_ops(&m, FuncId::new(5));
    assert_eq!(
        gen_true_ops
            .iter()
            .filter(|op| matches!(op, Op::GetResumeMode { .. }))
            .count(),
        2
    );
    let strict_zero_cmps = gen_true_ops
        .iter()
        .filter(|op| match op {
            Op::Compare {
                op: CmpOp::StrictEq,
                rhs,
                ..
            } => matches!(
                m.value(*rhs).and_then(|v| match v.def {
                    ValueDef::Inst(iid) => match m.inst(iid)?.op {
                        Op::LoadConst(cid) => m.consts.get(cid),
                        _ => None,
                    },
                    _ => None,
                }),
                Some(Const::Int32(0))
            ),
            _ => false,
        })
        .count();
    assert_eq!(strict_zero_cmps, 2);
    assert_eq!(
        gen_true_ops
            .iter()
            .filter(|op| matches!(op, Op::CondBranch { .. }))
            .count(),
        2
    );
    assert!(gen_true_ops.iter().any(
        |op| matches!(op, Op::StoreProp { name, .. } if m.sym.resolve(*name) == Some("onNext"))
    ));
    assert!(gen_true_ops.iter().any(
        |op| matches!(op, Op::StoreProp { name, .. } if m.sym.resolve(*name) == Some("onFinallyReturn"))
    ));
    assert_eq!(gen_true_fd.try_regions.len(), 1);

    // 3. `function*` generator (`FuncId(7)`): `JmpFalse(is_return)` preserves both arms too.
    let gen_false_fd = m.func(FuncId::new(7)).unwrap();
    assert_eq!(gen_false_fd.kind, FunctionKind::Generator);
    let gen_false_ops = func_ops(&m, FuncId::new(7));
    assert_eq!(
        gen_false_ops
            .iter()
            .filter(|op| matches!(op, Op::GetResumeMode { .. }))
            .count(),
        1
    );
    assert!(gen_false_ops.iter().any(
        |op| matches!(op, Op::StoreProp { name, .. } if m.sym.resolve(*name) == Some("onNext"))
    ));
    assert!(gen_false_ops.iter().any(
        |op| matches!(op, Op::StoreProp { name, .. } if m.sym.resolve(*name) == Some("onFalseFallthroughReturn"))
    ));
}
