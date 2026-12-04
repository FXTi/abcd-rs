//! Memory-layout bounds, context-sensitive effect refinement, and symbol MUTF-8 invariants.

use std::borrow::Cow;

use erek_ir::{BinOp, CmpOp, Const, DynPrim, Inst, Op, StaticTy, SymbolTable, Ty, UnOp};

use crate::common::{add_func, add_param, emit, mk_module};

#[test]
fn op_and_ty_memory_layouts_are_compact() {
    assert!(
        std::mem::size_of::<Op>() <= 40,
        "Op size {} exceeded 40B",
        std::mem::size_of::<Op>()
    );
    // Boxing `DefineClassData` shrinks `Op` from 48B -> 40B and `Inst` from
    // 72B -> 64B (`40B Op + 8B Option<ValueId> + 4B BlockId + 12B Option<Loc>`).
    assert!(
        std::mem::size_of::<Inst>() <= 64,
        "Inst size {} exceeded 64B",
        std::mem::size_of::<Inst>()
    );
    assert_eq!(
        std::mem::size_of::<Box<[Ty]>>(),
        2 * std::mem::size_of::<usize>()
    );
    assert!(std::mem::size_of::<Box<[Ty]>>() < std::mem::size_of::<Vec<Ty>>());
}

#[test]
fn r2_d2_effects_in_refinement_and_symbol_m9() {
    let mut m = mk_module();
    let f = add_func(&mut m);
    let b = m.func(f).unwrap().blocks[0];
    let v_any = add_param(&mut m, f, 0, Ty::Any);
    let v_num = add_param(&mut m, f, 1, Ty::DynPrim(DynPrim::Number));
    let v_str = add_param(&mut m, f, 2, Ty::DynPrim(DynPrim::String));
    let v_big = add_param(&mut m, f, 3, Ty::DynPrim(DynPrim::BigInt));
    let v_i32 = add_param(&mut m, f, 4, Ty::Static(StaticTy::I32));
    let c_nz = m.consts.intern(Const::Int64(5));
    let v_nz = emit(&mut m, b, Op::LoadConst(c_nz), Ty::Static(StaticTy::I32));

    // Untyped Add is effectful; Number+String Add is PURE; Number+BigInt Add stays may_throw.
    assert!(
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: v_any,
            rhs: v_num
        }
        .effects_in(&m)
        .may_throw
    );
    assert!(
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: v_num,
            rhs: v_str
        }
        .effects_in(&m)
        .is_pure()
    );
    assert!(
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: v_num,
            rhs: v_big
        }
        .effects_in(&m)
        .may_throw
    );
    // Relational Compare on BigInt vs Number is PURE in ECMA-262!
    assert!(
        Op::Compare {
            op: CmpOp::Less,
            lhs: v_big,
            rhs: v_num
        }
        .effects_in(&m)
        .is_pure()
    );
    // Static integer Div (`lhs OP rhs`: `lhs` = dividend, `rhs` = divisor):
    // unknown divisor `may_throw`, proven non-zero non-(-1) const divisor is PURE.
    assert!(
        Op::BinaryOp {
            op: BinOp::Div,
            lhs: v_nz,
            rhs: v_i32
        }
        .effects_in(&m)
        .may_throw
    );
    assert!(
        Op::BinaryOp {
            op: BinOp::Div,
            lhs: v_i32,
            rhs: v_nz
        }
        .effects_in(&m)
        .is_pure()
    );
    // Unary ToNumber on String is PURE.
    assert!(
        Op::UnaryOp {
            op: UnOp::ToNumber,
            operand: v_str
        }
        .effects_in(&m)
        .is_pure()
    );

    // R2-M9: intern_lossy_raw routes valid MUTF-8/UTF-8 to lossless bucket;
    // to_mutf8_bytes borrows ASCII/BMP slices without allocating.
    let mut sym = SymbolTable::new();
    let s1 = sym.intern("hello");
    let s2 = sym.intern_lossy_raw("hello", b"hello");
    assert_eq!(s1, s2);
    assert_eq!(sym.lossy_count(), 0);
    assert!(matches!(
        sym.to_mutf8_bytes(s1),
        Some(Cow::Borrowed(b"hello"))
    ));
    let nul = sym.intern("a\0b");
    assert!(matches!(sym.to_mutf8_bytes(nul), Some(Cow::Owned(_))));

    // R3-D1: UnOp::ToPropertyKey refines to PURE on String/Symbol/Number/Bool, stays effectful on Any.
    let v_sym = add_param(&mut m, f, 5, Ty::DynPrim(DynPrim::Symbol));
    assert!(
        Op::UnaryOp {
            op: UnOp::ToPropertyKey,
            operand: v_sym,
        }
        .effects_in(&m)
        .is_pure()
    );
    assert!(
        Op::UnaryOp {
            op: UnOp::ToPropertyKey,
            operand: v_any,
        }
        .effects_in(&m)
        .may_throw
    );

    // #61 R3-X1: raw jeqz/jnez unary predicates are boolean-valued and unconditionally PURE.
    for op in [UnOp::JumpEqz, UnOp::JumpNez] {
        assert!(op.is_boolean_result());
        let u = Op::UnaryOp { op, operand: v_any };
        assert_eq!(u.effects(), erek_ir::Effects::PURE);
        assert_eq!(u.effects_in(&m), erek_ir::Effects::PURE);
    }
    assert!(UnOp::LogicalNot.is_boolean_result());
    assert!(UnOp::IsTrue.is_boolean_result());
    assert!(UnOp::IsFalse.is_boolean_result());
    assert!(!UnOp::Minus.is_boolean_result());
    assert!(!UnOp::ToPropertyKey.is_boolean_result());
}
