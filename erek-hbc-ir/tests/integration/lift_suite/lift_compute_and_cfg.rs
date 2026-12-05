//! Pure-Rust L1 tests for `erek_hbc_ir::lift`: arithmetic, bitwise, coercions,
//! `NaN`-aware `JNotLess*` branches, `SwitchImm`, `try/catch` (`R2-C1` + `R2-D1`),
//! `DirectEval` (`v84` vs `v96`), `BigInt`, `RegExp`, `SLD` literals, unpaired
//! UTF-16 surrogates (`ADR-09`), and `arguments` accessors.

use erek_hbc::isa::{HbcOp, HbcRegexOpcode, HbcVersion, Label, Reg};
use erek_hbc::{
    FunctionSpec, HbcBuilder, HbcFile, LabelExceptionHandler, RegexBytecodeHeader, SldValue,
};
use erek_hbc_ir::lift::{LiftOptions, lift_hbc, lift_hbc_with_options};
use erek_ir::{
    BinOp, CmpOp, Const, Dialect, FuncId, FuncRole, Module, Op, UnOp, modules_structurally_eq,
    verify_module,
};

fn build_and_lift_verified(builder: &HbcBuilder) -> Module {
    let bytes = builder.build().expect("HbcBuilder::build");
    let hbc = HbcFile::decode(&bytes).expect("HbcFile::decode");
    let mod_par = lift_hbc_with_options(
        &hbc,
        LiftOptions {
            retain_tail_capacity: false,
            parallel: true,
            ..Default::default()
        },
    )
    .expect("lift_hbc parallel");
    let rep_par = verify_module(&mod_par);
    assert!(
        rep_par.is_ok(),
        "verify_module failed (parallel): {:?}",
        rep_par.errors
    );

    let mod_seq = lift_hbc_with_options(
        &hbc,
        LiftOptions {
            retain_tail_capacity: false,
            parallel: false,
            ..Default::default()
        },
    )
    .expect("lift_hbc sequential");
    let rep_seq = verify_module(&mod_seq);
    assert!(
        rep_seq.is_ok(),
        "verify_module failed (sequential): {:?}",
        rep_seq.errors
    );
    modules_structurally_eq(&mod_par, &mod_seq)
        .expect("parallel and sequential lifted Modules must be structurally identical");
    mod_par
}

#[test]
fn arithmetic_bitwise_coercions_and_comparisons_lift_and_verify() {
    let mut b = HbcBuilder::new(HbcVersion::V96);
    let global_name = b.add_identifier("global");
    let fn_name = b.add_identifier("computeAll");

    b.add_function(FunctionSpec::new(
        global_name,
        1,
        4,
        vec![
            HbcOp::LoadConstUndefined { dst: Reg(0) },
            HbcOp::Ret { value: Reg(0) },
        ],
    ));

    let ops = vec![
        HbcOp::LoadParam {
            dst: Reg(0),
            param_idx: 1,
        },
        HbcOp::LoadParam {
            dst: Reg(1),
            param_idx: 2,
        },
        HbcOp::LoadParam {
            dst: Reg(2),
            param_idx: 99,
        }, // default/excess param -> GetUnmappedArgs[98]
        HbcOp::Add {
            dst: Reg(3),
            lhs: Reg(0),
            rhs: Reg(1),
        },
        HbcOp::AddN {
            dst: Reg(3),
            lhs: Reg(3),
            rhs: Reg(1),
        },
        HbcOp::Sub {
            dst: Reg(3),
            lhs: Reg(3),
            rhs: Reg(1),
        },
        HbcOp::SubN {
            dst: Reg(3),
            lhs: Reg(3),
            rhs: Reg(0),
        },
        HbcOp::Mul {
            dst: Reg(3),
            lhs: Reg(3),
            rhs: Reg(1),
        },
        HbcOp::MulN {
            dst: Reg(3),
            lhs: Reg(3),
            rhs: Reg(0),
        },
        HbcOp::Div {
            dst: Reg(3),
            lhs: Reg(3),
            rhs: Reg(1),
        },
        HbcOp::DivN {
            dst: Reg(3),
            lhs: Reg(3),
            rhs: Reg(0),
        },
        HbcOp::Mod {
            dst: Reg(3),
            lhs: Reg(3),
            rhs: Reg(1),
        },
        HbcOp::LShift {
            dst: Reg(3),
            lhs: Reg(3),
            rhs: Reg(1),
        },
        HbcOp::RShift {
            dst: Reg(3),
            lhs: Reg(3),
            rhs: Reg(1),
        },
        HbcOp::URshift {
            dst: Reg(3),
            lhs: Reg(3),
            rhs: Reg(1),
        },
        HbcOp::BitAnd {
            dst: Reg(3),
            lhs: Reg(3),
            rhs: Reg(1),
        },
        HbcOp::BitXor {
            dst: Reg(3),
            lhs: Reg(3),
            rhs: Reg(1),
        },
        HbcOp::BitOr {
            dst: Reg(3),
            lhs: Reg(3),
            rhs: Reg(1),
        },
        HbcOp::Negate {
            dst: Reg(4),
            src: Reg(3),
        },
        HbcOp::Not {
            dst: Reg(4),
            src: Reg(4),
        },
        HbcOp::BitNot {
            dst: Reg(4),
            src: Reg(3),
        },
        HbcOp::TypeOf {
            dst: Reg(4),
            src: Reg(3),
        },
        HbcOp::Inc {
            dst: Reg(4),
            src: Reg(3),
        },
        HbcOp::Dec {
            dst: Reg(4),
            src: Reg(4),
        },
        HbcOp::ToNumber {
            dst: Reg(4),
            src: Reg(4),
        },
        HbcOp::ToNumeric {
            dst: Reg(4),
            src: Reg(4),
        },
        HbcOp::ToInt32 {
            dst: Reg(4),
            src: Reg(4),
        },
        HbcOp::AddEmptyString {
            dst: Reg(4),
            src: Reg(4),
        },
        HbcOp::Eq {
            dst: Reg(5),
            lhs: Reg(0),
            rhs: Reg(1),
        },
        HbcOp::StrictEq {
            dst: Reg(5),
            lhs: Reg(0),
            rhs: Reg(1),
        },
        HbcOp::Neq {
            dst: Reg(5),
            lhs: Reg(0),
            rhs: Reg(1),
        },
        HbcOp::StrictNeq {
            dst: Reg(5),
            lhs: Reg(0),
            rhs: Reg(1),
        },
        HbcOp::Less {
            dst: Reg(5),
            lhs: Reg(0),
            rhs: Reg(1),
        },
        HbcOp::LessEq {
            dst: Reg(5),
            lhs: Reg(0),
            rhs: Reg(1),
        },
        HbcOp::Greater {
            dst: Reg(5),
            lhs: Reg(0),
            rhs: Reg(1),
        },
        HbcOp::GreaterEq {
            dst: Reg(5),
            lhs: Reg(0),
            rhs: Reg(1),
        },
        HbcOp::InstanceOf {
            dst: Reg(5),
            lhs: Reg(0),
            rhs: Reg(1),
        },
        HbcOp::IsIn {
            dst: Reg(5),
            lhs: Reg(0),
            rhs: Reg(1),
        },
        HbcOp::Debugger,
        HbcOp::AsyncBreakCheck,
        HbcOp::ProfilePoint { point_idx: 7 },
        HbcOp::Add {
            dst: Reg(5),
            lhs: Reg(4),
            rhs: Reg(5),
        },
        HbcOp::Add {
            dst: Reg(5),
            lhs: Reg(5),
            rhs: Reg(2),
        },
        HbcOp::Ret { value: Reg(5) },
    ];
    b.add_function(FunctionSpec::new(fn_name, 3, 12, ops));

    let m = build_and_lift_verified(&b);
    assert_eq!(m.dialect, Dialect::DynamicEcma);
    assert_eq!(m.func(FuncId::new(0)).unwrap().role, FuncRole::ModuleInit);
    assert_eq!(m.func(FuncId::new(1)).unwrap().params.len(), 3);

    let f1_ops: Vec<&Op> = m
        .func(FuncId::new(1))
        .unwrap()
        .blocks
        .iter()
        .flat_map(|&bb| &m.block(bb).unwrap().insts)
        .map(|&iid| &m.inst(iid).unwrap().op)
        .collect();
    assert!(
        f1_ops
            .iter()
            .any(|op| matches!(op, Op::BinaryOp { op: BinOp::Shr, .. }))
    );
    assert!(f1_ops.iter().any(|op| matches!(
        op,
        Op::BinaryOp {
            op: BinOp::Ashr,
            ..
        }
    )));
    assert!(f1_ops.iter().any(|op| matches!(
        op,
        Op::UnaryOp {
            op: UnOp::TypeOf,
            ..
        }
    )));
    assert!(
        f1_ops
            .iter()
            .any(|op| matches!(op, Op::Compare { op: CmpOp::In, .. }))
    );
    assert!(f1_ops.iter().any(|op| matches!(op, Op::Debugger)));
}

#[test]
fn nan_aware_jnotless_branches_preserve_false_dest_semantics() {
    let mut b = HbcBuilder::new(HbcVersion::V96);
    let g_name = b.add_identifier("global");
    // L0: LoadParam r0, 1
    // L1: LoadParam r1, 2
    // L2: JNotLess L5, r0, r1        -> Compare(Less) + CondBranch(true: L3, false: L5)!
    // L3: JNotGreaterEqualN L5, r0, r1 -> Compare(GreaterEq) + CondBranch(true: L4, false: L5)!
    // L4: LoadConstInt r2, 10; Ret r2
    // L5: LoadConstInt r2, 20; Ret r2
    let ops = vec![
        HbcOp::LoadParam {
            dst: Reg(0),
            param_idx: 1,
        },
        HbcOp::LoadParam {
            dst: Reg(1),
            param_idx: 2,
        },
        HbcOp::JNotLess {
            target: Label(6),
            lhs: Reg(0),
            rhs: Reg(1),
        },
        HbcOp::JNotGreaterEqualN {
            target: Label(6),
            lhs: Reg(0),
            rhs: Reg(1),
        },
        HbcOp::LoadConstInt {
            dst: Reg(2),
            value: 10,
        },
        HbcOp::Ret { value: Reg(2) },
        HbcOp::LoadConstInt {
            dst: Reg(2),
            value: 20,
        },
        HbcOp::Ret { value: Reg(2) },
    ];
    b.add_function(FunctionSpec::new(g_name, 3, 8, ops));

    let m = build_and_lift_verified(&b);
    let fd = m.func(FuncId::new(0)).unwrap();
    // Entry block ends with `Compare(Less)` + `CondBranch { true_dest: fallthrough, false_dest: target }`,
    // NEVER `Compare(GreaterEq)`!
    let b0 = m.block(fd.blocks[0]).unwrap();
    let cmp_op = &m.inst(b0.insts[b0.insts.len() - 2]).unwrap().op;
    let term_op = &m.inst(*b0.insts.last().unwrap()).unwrap().op;
    assert!(
        matches!(
            cmp_op,
            Op::Compare {
                op: CmpOp::Less,
                ..
            }
        ),
        "expected CmpOp::Less for NaN-exact JNotLess, got {cmp_op:?}"
    );
    let Op::CondBranch {
        true_dest,
        false_dest,
        ..
    } = term_op
    else {
        panic!("expected CondBranch, got {term_op:?}");
    };
    assert_eq!(*true_dest, fd.blocks[1], "true_dest must be fallthrough");
    assert_eq!(
        *false_dest, fd.blocks[3],
        "false_dest must be JNotLess target (taken on NaN!)"
    );
}

#[test]
fn switch_imm_and_all_conditional_branches_lift_cleanly() {
    let mut b = HbcBuilder::new(HbcVersion::V96);
    let g_name = b.add_identifier("global");
    let ops = vec![
        HbcOp::LoadParam {
            dst: Reg(0),
            param_idx: 1,
        }, // 0
        HbcOp::JmpUndefined {
            target: Label(9),
            cond: Reg(0),
        }, // 1
        HbcOp::SwitchImm {
            val: Reg(0),
            table_offset: 0,
            default_target: Label(9),
            min: 0xFFFF_FFFE,
            max: 0xFFFF_FFFF,
            cases: vec![(0xFFFF_FFFE, Label(3)), (0xFFFF_FFFF, Label(6))],
        }, // 2
        HbcOp::LoadConstInt {
            dst: Reg(1),
            value: 100,
        }, // 3
        HbcOp::JmpTrue {
            target: Label(8),
            cond: Reg(0),
        }, // 4
        HbcOp::Jmp { target: Label(9) }, // 5
        HbcOp::LoadConstInt {
            dst: Reg(1),
            value: 200,
        }, // 6
        HbcOp::JmpFalse {
            target: Label(9),
            cond: Reg(0),
        }, // 7
        HbcOp::Ret { value: Reg(1) },    // 8
        HbcOp::LoadConstZero { dst: Reg(1) }, // 9
        HbcOp::Ret { value: Reg(1) },    // 10
    ];
    b.add_function(FunctionSpec::new(g_name, 2, 8, ops));

    let m = build_and_lift_verified(&b);
    let has_switch = m.insts.iter().any(|i| match &i.op {
        Op::Switch(sw) => sw.cases.len() == 2,
        _ => false,
    });
    assert!(has_switch, "expected lifted Op::Switch with 2 cases");
}

#[test]
fn try_catch_pre_write_and_post_throw_commit_isolation_verify() {
    let mut b = HbcBuilder::new(HbcVersion::V96);
    let g_name = b.add_identifier("global");
    let prop_foo = b.add_identifier("foo");
    let prop_bar = b.add_identifier("bar");

    // Tests BOTH `R2-C1` (handler-live register `r0` overwritten after a throwing op)
    // AND `R2-D1` (throwing `GetById` writing directly to `r0` inside `try`!).
    let ops = vec![
        HbcOp::LoadConstInt {
            dst: Reg(0),
            value: 1,
        }, // 0: r0 = 1 before try
        HbcOp::LoadParam {
            dst: Reg(1),
            param_idx: 1,
        }, // 1 (try start)
        HbcOp::GetById {
            dst: Reg(0),
            obj: Reg(1),
            cache_idx: 0,
            name_id: prop_foo,
        }, // 2: throws AND writes handler-live r0!
        HbcOp::LoadConstInt {
            dst: Reg(0),
            value: 2,
        }, // 3: non-throwing write to handler-live r0 before next throw (`R2-C1`)
        HbcOp::GetById {
            dst: Reg(2),
            obj: Reg(1),
            cache_idx: 0,
            name_id: prop_bar,
        }, // 4: second throw in try
        HbcOp::Add {
            dst: Reg(3),
            lhs: Reg(0),
            rhs: Reg(2),
        }, // 5 (try end = 6)
        HbcOp::Ret { value: Reg(3) }, // 6
        HbcOp::Catch { dst: Reg(4) }, // 7: handler reads BOTH r0 and caught r4!
        HbcOp::Add {
            dst: Reg(5),
            lhs: Reg(0),
            rhs: Reg(4),
        }, // 8
        HbcOp::Ret { value: Reg(5) }, // 9
    ];
    let mut spec = FunctionSpec::new(g_name, 2, 12, ops);
    spec.label_exception_handlers.push(LabelExceptionHandler {
        start: Label(1),
        end: Label(6),
        target: Label(7),
    });
    b.add_function(spec);

    let m = build_and_lift_verified(&b);
    let fd = m.func(FuncId::new(0)).unwrap();
    assert_eq!(fd.try_regions.len(), 1);
    // Handler block must receive distinct `r0` values across exceptional edges via `Op::Phi`.
    let handler_bb = fd.try_regions[0].catches[0].handler;
    let first_inst = &m.inst(m.block(handler_bb).unwrap().insts[0]).unwrap().op;
    assert!(
        matches!(first_inst, Op::Phi { entries } if entries.len() >= 2),
        "expected handler Phi joining pre-foo and post-foo r0 values, got {first_inst:?}"
    );
}

#[test]
fn zero_pred_catch_handler_and_mixed_normal_catch_entry_verify() {
    let mut b = HbcBuilder::new(HbcVersion::V96);
    let g_name = b.add_identifier("global");
    // Region 1 covers ONLY non-throwing `LoadConstInt` -> 0-predecessor handler after pruning!
    // Region 2's handler is ALSO jumped to via a normal `JmpTrue`!
    let ops = vec![
        HbcOp::LoadParam {
            dst: Reg(0),
            param_idx: 1,
        }, // 0
        HbcOp::LoadConstInt {
            dst: Reg(1),
            value: 42,
        }, // 1 (non-throwing try 0: [1..2) -> 4)
        HbcOp::JmpTrue {
            target: Label(7),
            cond: Reg(0),
        }, // 2: normal edge into handler 7!
        HbcOp::Negate {
            dst: Reg(2),
            src: Reg(0),
        }, // 3 (throwing try 1: [3..4) -> 7)
        HbcOp::Ret { value: Reg(2) }, // 4
        HbcOp::Catch { dst: Reg(3) }, // 5 (0-pred handler for try 0)
        HbcOp::Ret { value: Reg(1) }, // 6
        HbcOp::Catch { dst: Reg(4) }, // 7 (mixed Normal + Exceptional handler!)
        HbcOp::Ret { value: Reg(4) }, // 8
    ];
    let mut spec = FunctionSpec::new(g_name, 2, 10, ops);
    spec.label_exception_handlers.push(LabelExceptionHandler {
        start: Label(1),
        end: Label(2),
        target: Label(5),
    });
    spec.label_exception_handlers.push(LabelExceptionHandler {
        start: Label(3),
        end: Label(4),
        target: Label(7),
    });
    b.add_function(spec);

    let _ = build_and_lift_verified(&b);
}

#[test]
fn direct_eval_v84_vs_v96_bigint_regexp_sld_surrogates_and_arguments_verify() {
    // 1. v84 `DirectEval` (`is_strict: None`)
    {
        let mut b84 = HbcBuilder::new(HbcVersion::V84);
        let g = b84.add_identifier("global");
        let code_sid = b84.add_string("1 + 2");
        b84.add_function(FunctionSpec::new(
            g,
            1,
            8,
            vec![
                HbcOp::LoadConstString {
                    dst: Reg(0),
                    str_id: code_sid,
                },
                HbcOp::DirectEval {
                    dst: Reg(1),
                    eval_text: Reg(0),
                    is_strict: None,
                },
                HbcOp::Ret { value: Reg(1) },
            ],
        ));
        let _ = build_and_lift_verified(&b84);
    }

    // 2. v96 `DirectEval`, `BigInt`, `RegExp` (`gimsuydv`), `SLD`, unpaired UTF-16 surrogates,
    //    `ThrowIfEmpty`, `CoerceThisNS`, and `arguments` ops.
    let mut b = HbcBuilder::new(HbcVersion::V96);
    let g_name = b.add_identifier("global");
    let lone_surrogate_sid = b.add_utf16_string(&[0xD800, 0x0061, 0xDC00], false);
    let pat_sid = b.add_string("^(?<id>[a-z]+)$");
    let flags_sid = b.add_string("gimsuydv");
    let k_a = b.add_identifier("a");
    let k_b = b.add_identifier("b");
    let s_hello = b.add_string("hello");

    let bi_id = b
        .add_bigint(-123_456_789_012_345_678_901_234_567_890i128)
        .unwrap();

    let mut re_bytes = RegexBytecodeHeader {
        marked_count: 1,
        loop_count: 0,
        syntax_flags: 0,
        constraints: 0,
    }
    .to_bytes()
    .to_vec();
    re_bytes.push(HbcRegexOpcode::Goal as u8);
    let re_id = b.add_regexp(re_bytes);

    let arr_idx = b
        .append_array_sld(&[
            SldValue::Integer(7),
            SldValue::Bool(true),
            SldValue::Null,
            SldValue::from_f64(-0.0),
            SldValue::String(s_hello),
        ])
        .unwrap();
    let (obj_k_idx, obj_v_idx) = b
        .append_object_sld(
            &[SldValue::String(k_a), SldValue::String(k_b)],
            &[SldValue::Integer(10), SldValue::Bool(false)],
        )
        .unwrap();

    let ops = vec![
        HbcOp::LoadThisNS { dst: Reg(0) },
        HbcOp::CoerceThisNS {
            dst: Reg(0),
            src: Reg(0),
        },
        HbcOp::LoadConstString {
            dst: Reg(1),
            str_id: lone_surrogate_sid,
        },
        HbcOp::DirectEval {
            dst: Reg(1),
            eval_text: Reg(1),
            is_strict: Some(true),
        },
        HbcOp::LoadConstBigInt {
            dst: Reg(2),
            bigint_id: bi_id,
        },
        HbcOp::CreateRegExp {
            dst: Reg(3),
            pattern_id: pat_sid,
            flags_id: flags_sid,
            regexp_id: re_id,
        },
        HbcOp::NewArrayWithBuffer {
            dst: Reg(4),
            size_hint: 8, // > static_elements (5): exercises trailing hole `.length = 8`
            static_elements: 5,
            array_buf_idx: arr_idx,
        },
        HbcOp::NewObjectWithBuffer {
            dst: Reg(5),
            size_hint: 2,
            static_elements: 2,
            key_buf_idx: obj_k_idx,
            val_buf_idx: obj_v_idx,
        },
        HbcOp::NewArray {
            dst: Reg(6),
            size: 4, // sparse `new Array(4)`
        },
        HbcOp::LoadConstUndefined { dst: Reg(7) },
        HbcOp::ReifyArguments { lazy_reg: Reg(7) },
        HbcOp::GetArgumentsLength {
            dst: Reg(8),
            lazy_reg: Reg(7),
        },
        HbcOp::GetArgumentsPropByVal {
            dst: Reg(9),
            index: Reg(8),
            lazy_reg: Reg(7),
        },
        HbcOp::LoadConstEmpty { dst: Reg(10) },
        HbcOp::LoadConstDouble {
            dst: Reg(10),
            raw_bits: 3.5f64.to_bits(),
        },
        HbcOp::ThrowIfEmpty {
            dst: Reg(10),
            src: Reg(10),
        },
        HbcOp::PutOwnByIndex {
            obj: Reg(5),
            value: Reg(2),
            index: 0,
        },
        HbcOp::PutOwnByIndex {
            obj: Reg(5),
            value: Reg(3),
            index: 1,
        },
        HbcOp::PutOwnByIndex {
            obj: Reg(5),
            value: Reg(4),
            index: 2,
        },
        HbcOp::PutOwnByIndex {
            obj: Reg(5),
            value: Reg(9),
            index: 3,
        },
        HbcOp::Ret { value: Reg(5) },
    ];
    b.add_function(FunctionSpec::new(g_name, 1, 20, ops));

    let m = build_and_lift_verified(&b);
    // Verify `ADR-09` unpaired UTF-16 surrogate lossless preservation in `SymbolTable`.
    assert!(
        m.sym.lossy_count() >= 1,
        "expected lone-surrogate string in SymbolTable::lossy_syms"
    );
    // Verify `BigInt` decimal string constant and `AllocRegExp` 8-flag bitmask (`0xFF`).
    let has_bigint = (0..m.consts.len()).any(|i| {
        matches!(
            m.consts.get(erek_ir::ConstId::new(i as u32)),
            Some(Const::BigInt(sym))
                if m.sym.as_str(*sym) == Some("-123456789012345678901234567890")
        )
    });
    assert!(has_bigint, "expected exact BigInt decimal constant");
    let has_re_ff = m
        .insts
        .iter()
        .any(|i| matches!(i.op, Op::AllocRegExp { flags: 0xFF, .. }));
    assert!(has_re_ff, "expected AllocRegExp with all 8 flags (0xFF)");

    // Also verify default `lift_hbc` entry point.
    let raw = b.build().unwrap();
    let decoded = HbcFile::decode(&raw).unwrap();
    let m2 = lift_hbc(&decoded).unwrap();
    assert!(verify_module(&m2).is_ok());
}

#[test]
fn chained_sequential_try_catch_preserves_commit_bb_coverage_and_handler_boundaries() {
    let mut b = HbcBuilder::new(HbcVersion::V96);
    let g_name = b.add_identifier("global");
    let step_one = b.add_identifier("stepOne");
    let step_two = b.add_identifier("stepTwo");

    // Reproduces the `test262` `S15.7.4.2_A3_T01.js` chained `try/catch` pattern:
    // - `try #0` (`[1..4) -> 4`) has a throwing register-writing op (`TryGetById`)
    //   followed by `Throw`, generating a non-throwing `commit_bb` inside `TR#0`.
    // - Handler `#0` (`4: Catch`, `5: StoreToEnvironment`) contains only non-throwing
    //   ops and falls directly into `try #1` (`[6..9) -> 9`) without an explicit `Jmp`.
    let ops = vec![
        HbcOp::CreateEnvironment { dst: Reg(0) }, // 0
        HbcOp::GetGlobalObject { dst: Reg(1) },   // 1: try #0 start
        HbcOp::TryGetById {
            dst: Reg(2),
            obj: Reg(1),
            cache_idx: 0,
            name_id: step_one,
        }, // 2: throws + writes r2 -> allocates commit_bb #0
        HbcOp::Throw { value: Reg(2) },           // 3: try #0 end = 4
        HbcOp::Catch { dst: Reg(3) },             // 4: handler #0 (non-throwing)
        HbcOp::StoreToEnvironment {
            env: Reg(0),
            slot: 0,
            value: Reg(3),
        }, // 5: falls directly into try #1 at 6!
        HbcOp::GetGlobalObject { dst: Reg(4) },   // 6: try #1 start
        HbcOp::TryGetById {
            dst: Reg(5),
            obj: Reg(4),
            cache_idx: 0,
            name_id: step_two,
        }, // 7: throws + writes r5 -> allocates commit_bb #1
        HbcOp::Throw { value: Reg(5) },           // 8: try #1 end = 9
        HbcOp::Catch { dst: Reg(6) },             // 9: handler #1
        HbcOp::StoreToEnvironment {
            env: Reg(0),
            slot: 1,
            value: Reg(6),
        }, // 10
        HbcOp::LoadFromEnvironment {
            dst: Reg(7),
            env: Reg(0),
            slot: 0,
        }, // 11
        HbcOp::Add {
            dst: Reg(8),
            lhs: Reg(7),
            rhs: Reg(6),
        }, // 12
        HbcOp::Ret { value: Reg(8) },             // 13
    ];

    let mut spec = FunctionSpec::new(g_name, 1, 12, ops);
    spec.environment_size = 2;
    spec.label_exception_handlers.push(LabelExceptionHandler {
        start: Label(1),
        end: Label(4),
        target: Label(4),
    });
    spec.label_exception_handlers.push(LabelExceptionHandler {
        start: Label(6),
        end: Label(9),
        target: Label(9),
    });
    b.add_function(spec);

    let m = build_and_lift_verified(&b);
    let fd = m.func(FuncId::new(0)).unwrap();
    assert_eq!(fd.try_regions.len(), 2);

    let tr0 = &fd.try_regions[0];
    let tr1 = &fd.try_regions[1];
    let h0 = tr0.catches[0].handler;
    let h1 = tr1.catches[0].handler;

    // 1. Handler #0 must NOT leak into TR#1.protected across the fallthrough boundary!
    assert!(
        !tr1.protected.contains(&h0),
        "TR#0 catch handler {h0:?} must not be absorbed into TR#1.protected {:?}",
        tr1.protected
    );
    assert!(!tr0.protected.contains(&h0));
    assert!(!tr1.protected.contains(&h1));

    // 2. Every `commit_bb` (single `Op::Branch` block) inside TR#0 and TR#1 must be
    //    included in its enclosing `TryRegion::protected` while having zero outgoing
    //    `EdgeKind::Exceptional` edges (`R2-D1` preserved).
    for (idx, tr) in [tr0, tr1].into_iter().enumerate() {
        let handler_bb = tr.catches[0].handler;
        let handler_preds = &m.block(handler_bb).unwrap().preds;
        let commit_bbs: Vec<_> = tr
            .protected
            .iter()
            .copied()
            .filter(|&bb| {
                let insts = &m.block(bb).unwrap().insts;
                insts.len() == 1 && matches!(m.inst(insts[0]).unwrap().op, Op::Branch { .. })
            })
            .collect();
        assert!(
            !commit_bbs.is_empty(),
            "TR#{idx} must include its post-throw commit_bb in protected: {:?}",
            tr.protected
        );
        for cbb in commit_bbs {
            assert!(
                !handler_preds.iter().any(|e| e.from == cbb),
                "commit_bb {cbb:?} in TR#{idx} must have zero Exceptional edges to handler"
            );
        }
    }
}
