//! `#107` left-to-right operand-order regression (`design/ir.md`):
//! constant folding in BOTH engines (`Peephole` and `Sccp`) evaluates
//! `Op::BinaryOp { op, lhs, rhs }` and `Op::Compare { op, lhs, rhs }`
//! directly as `lhs OP rhs` across all frontends, including ECMA-262
//! logical (`Shr`, `>>>`) vs arithmetic (`Ashr`, `>>`) shifts.

use crate::common;
use erek_ir::{BinOp, CmpOp, Const, FuncId, FunctionKind, InstId, Module, Op};
use erek_ir::{VerifyReport, verify_func};
use erek_opt::FuncPass;
use erek_opt::peephole::Peephole;
use erek_opt::sccp::Sccp;

use common::V2Builder;

/// Build `f() { return <lhs_lit> OP <rhs_lit> }`.
fn build_binop_module(op: BinOp, lhs_lit: f64, rhs_lit: f64) -> (Module, FuncId, InstId) {
    let mut module = Module::new();
    let func = V2Builder::create_function(&mut module, "f", FunctionKind::Function);
    let inst;
    {
        let mut b = V2Builder::new(&mut module, func);
        let lhs = b.emit_number(lhs_lit);
        let rhs = b.emit_number(rhs_lit);
        let (binop_inst, result) = b.emit(Op::BinaryOp { op, lhs, rhs });
        inst = binop_inst;
        b.emit_void(Op::Return {
            value: Some(result.unwrap()),
        });
    }
    (module, func, inst)
}

/// Build `f() { return <lhs_lit> CMP <rhs_lit> }`.
fn build_compare_module(op: CmpOp, lhs_lit: f64, rhs_lit: f64) -> (Module, FuncId, InstId) {
    let mut module = Module::new();
    let func = V2Builder::create_function(&mut module, "f", FunctionKind::Function);
    let inst;
    {
        let mut b = V2Builder::new(&mut module, func);
        let lhs = b.emit_number(lhs_lit);
        let rhs = b.emit_number(rhs_lit);
        let (cmp_inst, result) = b.emit(Op::Compare { op, lhs, rhs });
        inst = cmp_inst;
        b.emit_void(Op::Return { value: result });
    }
    (module, func, inst)
}

/// Extract the pooled constant an instruction loads, post-fold.
fn folded_const(module: &Module, inst: InstId, ctx: &str) -> Const {
    match &module.insts[inst.index()].op {
        Op::LoadConst(cid) => module
            .consts
            .get(*cid)
            .unwrap_or_else(|| panic!("{ctx}: folded const id must resolve"))
            .clone(),
        other => panic!("{ctx}: expected LoadConst fold, got {other:?}"),
    }
}

/// Extract a folded number, panicking with context otherwise.
fn folded_number(module: &Module, inst: InstId, ctx: &str) -> f64 {
    match folded_const(module, inst, ctx) {
        Const::Number(bits) => f64::from_bits(bits),
        other => panic!("{ctx}: expected Number fold, got {other:?}"),
    }
}

/// Extract a folded bool, panicking with context otherwise.
fn folded_bool(module: &Module, inst: InstId, ctx: &str) -> bool {
    match folded_const(module, inst, ctx) {
        Const::Bool(b) => b,
        other => panic!("{ctx}: expected Bool fold, got {other:?}"),
    }
}

/// Canonical left-to-right semantics for arithmetic/shift ops (`lhs OP rhs`),
/// including JS `>>>` (logical) vs `>>` (arithmetic) for `Shr`/`Ashr`.
fn expected_arith(op: BinOp, lhs_lit: f64, rhs_lit: f64) -> f64 {
    let a = lhs_lit;
    let b = rhs_lit;
    match op {
        BinOp::Add => a + b,
        BinOp::Sub => a - b,
        BinOp::Mul => a * b,
        BinOp::Div => a / b,
        BinOp::Mod => a % b,
        BinOp::Exp => a.powf(b),
        BinOp::Shl => ((a as i32) << (b as u32 & 0x1f)) as f64,
        // JS `>>>` — logical (unsigned) shift through the i32 reinterpret.
        BinOp::Shr => (((a as i32) as u32) >> (b as u32 & 0x1f)) as f64,
        // JS `>>` — arithmetic (signed) shift.
        BinOp::Ashr => ((a as i32) >> (b as u32 & 0x1f)) as f64,
        BinOp::BitAnd => ((a as i32) & (b as i32)) as f64,
        BinOp::BitOr => ((a as i32) | (b as i32)) as f64,
        BinOp::BitXor => ((a as i32) ^ (b as i32)) as f64,
    }
}

/// Canonical left-to-right semantics for comparisons (`lhs CMP rhs`).
fn expected_cmp(op: CmpOp, lhs_lit: f64, rhs_lit: f64) -> bool {
    let a = lhs_lit;
    let b = rhs_lit;
    match op {
        CmpOp::Eq => a == b,
        CmpOp::NotEq => a != b,
        CmpOp::Less => a < b,
        CmpOp::LessEq => a <= b,
        CmpOp::Greater => a > b,
        CmpOp::GreaterEq => a >= b,
        other => panic!("not a comparison op: {other:?}"),
    }
}

const ARITH_OPS: [BinOp; 11] = [
    BinOp::Add,
    BinOp::Sub,
    BinOp::Mul,
    BinOp::Div,
    BinOp::Mod,
    BinOp::Exp,
    BinOp::Shl,
    BinOp::Shr,
    BinOp::Ashr,
    BinOp::BitOr,
    BinOp::BitXor,
];

const CMP_OPS: [CmpOp; 6] = [
    CmpOp::Eq,
    CmpOp::NotEq,
    CmpOp::Less,
    CmpOp::LessEq,
    CmpOp::Greater,
    CmpOp::GreaterEq,
];

/// Fold one binop through the given pass and return the pooled constant.
fn fold<P: FuncPass>(pass: P, op: BinOp, lhs_lit: f64, rhs_lit: f64) -> (Module, FuncId, InstId) {
    let (mut module, func, inst) = build_binop_module(op, lhs_lit, rhs_lit);
    pass.run(&mut module, func);
    (module, func, inst)
}

/// Fold one comparison through the given pass.
fn fold_cmp<P: FuncPass>(
    pass: P,
    op: CmpOp,
    lhs_lit: f64,
    rhs_lit: f64,
) -> (Module, FuncId, InstId) {
    let (mut module, func, inst) = build_compare_module(op, lhs_lit, rhs_lit);
    pass.run(&mut module, func);
    (module, func, inst)
}

/// Peephole: every op folds `lhs OP rhs`, never swapped.
#[test]
fn peephole_folds_vendored_operand_order() {
    for op in ARITH_OPS {
        for (lhs_lit, rhs_lit) in [(8.0, 2.0), (3.0, 1.0), (4.0, 0.5)] {
            let (module, _func, inst) = fold(Peephole, op, lhs_lit, rhs_lit);
            let got = folded_number(&module, inst, "peephole");
            let want = expected_arith(op, lhs_lit, rhs_lit);
            assert_eq!(
                got.to_bits(),
                want.to_bits(),
                "peephole {op:?} must fold lhs({lhs_lit}) OP rhs({rhs_lit}) = {want}, got {got}"
            );
        }
    }
    for op in CMP_OPS {
        for (lhs_lit, rhs_lit) in [(1.0, 0.0), (1.0, 2.0)] {
            let (module, _func, inst) = fold_cmp(Peephole, op, lhs_lit, rhs_lit);
            let got = folded_bool(&module, inst, "peephole");
            let want = expected_cmp(op, lhs_lit, rhs_lit);
            assert_eq!(
                got, want,
                "peephole {op:?} must fold lhs({lhs_lit}) CMP rhs({rhs_lit}) = {want}, got {got}"
            );
        }
    }
}

/// SCCP: same left-to-right operand order.
#[test]
fn sccp_folds_vendored_operand_order() {
    for op in ARITH_OPS {
        for (lhs_lit, rhs_lit) in [(8.0, 2.0), (3.0, 1.0), (4.0, 0.5)] {
            let (module, _func, inst) = fold(Sccp, op, lhs_lit, rhs_lit);
            let got = folded_number(&module, inst, "sccp");
            let want = expected_arith(op, lhs_lit, rhs_lit);
            assert_eq!(
                got.to_bits(),
                want.to_bits(),
                "sccp {op:?} must fold lhs({lhs_lit}) OP rhs({rhs_lit}) = {want}, got {got}"
            );
        }
    }
    for op in CMP_OPS {
        for (lhs_lit, rhs_lit) in [(1.0, 0.0), (1.0, 2.0)] {
            let (module, _func, inst) = fold_cmp(Sccp, op, lhs_lit, rhs_lit);
            let got = folded_bool(&module, inst, "sccp");
            let want = expected_cmp(op, lhs_lit, rhs_lit);
            assert_eq!(
                got, want,
                "sccp {op:?} must fold lhs({lhs_lit}) CMP rhs({rhs_lit}) = {want}, got {got}"
            );
        }
    }
}

/// Canonical non-commutative probes:
/// - `BinaryOp { Div, lhs: Lit(8), rhs: Lit(2) }` folds to `4.0`.
/// - `BinaryOp { Sub, lhs: Lit(10), rhs: Lit(3) }` folds to `7.0`.
/// - `Compare { Less, lhs: Lit(1), rhs: Lit(0) }` folds to `false`.
#[test]
fn dispatch_red_pins() {
    let (module, _f, inst) = fold(Peephole, BinOp::Div, 8.0, 2.0);
    assert_eq!(folded_number(&module, inst, "peephole div pin"), 4.0);
    let (module, _f, inst) = fold(Sccp, BinOp::Div, 8.0, 2.0);
    assert_eq!(folded_number(&module, inst, "sccp div pin"), 4.0);

    let (module, _f, inst) = fold(Peephole, BinOp::Sub, 10.0, 3.0);
    assert_eq!(folded_number(&module, inst, "peephole sub pin"), 7.0);
    let (module, _f, inst) = fold(Sccp, BinOp::Sub, 10.0, 3.0);
    assert_eq!(folded_number(&module, inst, "sccp sub pin"), 7.0);

    let (module, _f, inst) = fold_cmp(Peephole, CmpOp::Less, 1.0, 0.0);
    assert!(!folded_bool(&module, inst, "peephole less pin"));
    let (module, _f, inst) = fold_cmp(Sccp, CmpOp::Less, 1.0, 0.0);
    assert!(!folded_bool(&module, inst, "sccp less pin"));
}

/// Shr (`>>>`, logical) vs Ashr (`>>`, arithmetic) signedness:
/// `-8 >>> 1 = 2147483644` whereas `-8 >> 1 = -4`.
#[test]
fn shift_signedness_matches_vendored() {
    for (op, want) in [
        (BinOp::Shr, 2147483644.0), // (-8 as u32) >> 1
        (BinOp::Ashr, -4.0),        // (-8 as i32) >> 1
    ] {
        let (module, _f, inst) = fold(Peephole, op, -8.0, 1.0);
        assert_eq!(
            folded_number(&module, inst, "peephole shift"),
            want,
            "peephole {op:?} signedness"
        );
        let (module, _f, inst) = fold(Sccp, op, -8.0, 1.0);
        assert_eq!(
            folded_number(&module, inst, "sccp shift"),
            want,
            "sccp {op:?} signedness"
        );
    }
}

/// Folded modules stay verifier-clean (the N27/N28 hygiene rule applies
/// to every pass, peephole included).
#[test]
fn folds_keep_module_verifier_clean() {
    let (module, func, _inst) = fold(Peephole, BinOp::Div, 8.0, 2.0);
    let report: VerifyReport = verify_func(&module, func);
    assert!(report.is_ok(), "post-peephole verify: {:?}", report.errors);
    let (module, func, _inst) = fold(Sccp, BinOp::Div, 8.0, 2.0);
    let report = verify_func(&module, func);
    assert!(report.is_ok(), "post-sccp verify: {:?}", report.errors);
}
