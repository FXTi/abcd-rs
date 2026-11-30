//! Shared pure-IR callable, dynamic property-key, receiver, parameter-binding,
//! and dense `FuncId` bitset helpers (`#97`).
//!
//! Provides a single canonical implementation shared by `abcd-analysis`
//! (`callgraph::closed_dispatch`, `callgraph::arkui_state`, `dataflow::pta`)
//! and downstream `abcd-taint`.

use std::collections::HashSet;

use abcd_ir::ty::{DynPrim, StaticTy, Ty};
use abcd_ir::{BinOp, Const, ConstId, FuncId, Inst, Module, Op, Sym, UnOp, ValueDef, ValueId};

use super::heap::{FieldKey, peel_movs};
use crate::frame::frame_slots_of;

/// Whether `value` is provably NOT callable: every leaf of its `Mov` / `Phi`
/// def chain is a non-function scalar constant (`String`, numeric, `Bool`,
/// `Null`, `LitNull`, `Undefined`, `Hole`, `BigInt`).
///
/// Anything not proven to be a non-callable constant (global loads, parameters,
/// call results, allocations, and `Const::MethodRef` constants) returns `false`.
#[must_use]
pub fn definitely_not_callable(module: &Module, value: ValueId) -> bool {
    fn const_not_callable(module: &Module, c: ConstId) -> bool {
        matches!(
            module.consts.get(c),
            Some(
                Const::String(_)
                    | Const::Int8(_)
                    | Const::Int32(_)
                    | Const::Float32(_)
                    | Const::Number(_)
                    | Const::Int64(_)
                    | Const::UInt64(_)
                    | Const::Bool(_)
                    | Const::Null
                    | Const::LitNull(_)
                    | Const::Undefined
                    | Const::Hole
                    | Const::BigInt(_)
            )
        )
    }
    let mut visiting = HashSet::new();
    let mut stack = vec![value];
    while let Some(cur) = stack.pop() {
        if !visiting.insert(cur) {
            continue;
        }
        let Some(v) = module.value(cur) else {
            return false;
        };
        match v.def {
            ValueDef::Const(c) => {
                if !const_not_callable(module, c) {
                    return false;
                }
            }
            ValueDef::Param(_) | ValueDef::ExceptionParam(_) => return false,
            ValueDef::Inst(iid) => match module.inst(iid).map(|i| &i.op) {
                Some(Op::Mov { src }) => stack.push(*src),
                Some(Op::Phi { entries }) => {
                    for (_, incoming) in entries.iter().rev() {
                        stack.push(*incoming);
                    }
                }
                Some(Op::LoadConst(c)) => {
                    if !const_not_callable(module, *c) {
                        return false;
                    }
                }
                _ => return false,
            },
        }
    }
    true
}

/// Resolve `value` (peeled across `Op::Mov` chains) to an interned [`Sym`] when
/// defined by `Const::String(sym)`.
#[must_use]
pub fn const_string_sym(module: &Module, value: ValueId) -> Option<Sym> {
    let root = peel_movs(module, value);
    let cid = match module.value(root)?.def {
        ValueDef::Const(c) => c,
        ValueDef::Inst(iid) => match &module.inst(iid)?.op {
            Op::LoadConst(c) => *c,
            _ => return None,
        },
        ValueDef::Param(_) | ValueDef::ExceptionParam(_) => return None,
    };
    match module.consts.get(cid) {
        Some(Const::String(s)) => Some(*s),
        _ => None,
    }
}

/// Whether property string `s` may alias a numeric/index property key (`AnyIndex`).
#[must_use]
#[inline]
pub fn is_any_index_compatible_prop_str(s: &str) -> bool {
    let bytes = s.as_bytes();
    bytes.is_empty()
        || bytes[0].is_ascii_digit()
        || (bytes.len() >= 2 && bytes[0] == b'-' && bytes[1].is_ascii_digit())
        || matches!(s, "NaN" | "Infinity" | "-Infinity")
}

/// Classify a dynamic property key (`LoadPropDyn` / `StorePropDyn` /
/// `DefineGetterSetterByValue`) into [`FieldKey::Named`], [`FieldKey::AnyIndex`],
/// or [`FieldKey::AnyDynamic`].
#[must_use]
pub fn classify_dyn_prop_key(module: &Module, key: ValueId) -> FieldKey {
    if let Some(sym) = const_string_sym(module, key) {
        return FieldKey::Named(sym);
    }
    let mut stack = vec![key];
    let mut visited: Vec<ValueId> = Vec::new();
    let is_num_const = |cid: ConstId| -> bool {
        matches!(
            module.consts.get(cid),
            Some(
                Const::Int8(_)
                    | Const::Int32(_)
                    | Const::Float32(_)
                    | Const::Number(_)
                    | Const::Int64(_)
                    | Const::UInt64(_)
                    | Const::BigInt(_)
            )
        )
    };
    let is_num_ty = |ty: &Ty| -> bool {
        matches!(
            ty,
            Ty::DynPrim(DynPrim::Number | DynPrim::BigInt)
                | Ty::Static(
                    StaticTy::I8
                        | StaticTy::U8
                        | StaticTy::I16
                        | StaticTy::U16
                        | StaticTy::I32
                        | StaticTy::U32
                        | StaticTy::I64
                        | StaticTy::U64
                        | StaticTy::F32
                        | StaticTy::F64
                )
        )
    };
    let mut all_numeric = true;
    while let Some(raw_v) = stack.pop() {
        let v = peel_movs(module, raw_v);
        if visited.contains(&v) {
            continue;
        }
        if visited.len() >= 16 {
            all_numeric = false;
            break;
        }
        visited.push(v);
        let Some(val) = module.value(v) else {
            all_numeric = false;
            break;
        };
        if is_num_ty(&val.ty) {
            continue;
        }
        match val.def {
            ValueDef::Const(cid) => {
                if !is_num_const(cid) {
                    all_numeric = false;
                    break;
                }
            }
            ValueDef::Inst(iid) => {
                let Some(inst) = module.inst(iid) else {
                    all_numeric = false;
                    break;
                };
                match &inst.op {
                    Op::LoadConst(cid) => {
                        if !is_num_const(*cid) {
                            all_numeric = false;
                            break;
                        }
                    }
                    Op::UnaryOp {
                        op:
                            UnOp::Minus
                            | UnOp::BitNot
                            | UnOp::Inc
                            | UnOp::Dec
                            | UnOp::ToNumber
                            | UnOp::ToNumeric,
                        ..
                    } => {}
                    Op::BinaryOp { op, left, right } => match op {
                        BinOp::Add => {
                            stack.push(*left);
                            stack.push(*right);
                        }
                        BinOp::Sub
                        | BinOp::Mul
                        | BinOp::Div
                        | BinOp::Mod
                        | BinOp::Exp
                        | BinOp::Shl
                        | BinOp::Shr
                        | BinOp::Ashr
                        | BinOp::BitAnd
                        | BinOp::BitOr
                        | BinOp::BitXor => {}
                    },
                    Op::Phi { entries } => {
                        if entries.is_empty() {
                            all_numeric = false;
                            break;
                        }
                        let mut any_base_arm = false;
                        for (_, inc) in entries {
                            if is_induction_step_of(module, *inc, v) {
                                continue;
                            }
                            any_base_arm = true;
                            stack.push(*inc);
                        }
                        if !any_base_arm {
                            all_numeric = false;
                            break;
                        }
                    }
                    _ => {
                        all_numeric = false;
                        break;
                    }
                }
            }
            ValueDef::Param(_) | ValueDef::ExceptionParam(_) => {
                all_numeric = false;
                break;
            }
        }
    }
    if all_numeric && !visited.is_empty() {
        FieldKey::AnyIndex
    } else {
        FieldKey::AnyDynamic
    }
}

/// Whether `arm_val` (after `Op::Mov` peeling) is an `Inc`/`Dec` step applied
/// directly (or via `ToNumeric`/`ToNumber` + `Mov`) to `phi_val` itself.
fn is_induction_step_of(module: &Module, arm_val: ValueId, phi_val: ValueId) -> bool {
    let step = peel_movs(module, arm_val);
    let Some(ValueDef::Inst(step_iid)) = module.value(step).map(|v| v.def) else {
        return false;
    };
    let Some(Op::UnaryOp {
        op: UnOp::Inc | UnOp::Dec,
        operand,
    }) = module.inst(step_iid).map(|i| &i.op)
    else {
        return false;
    };
    let mut cur = peel_movs(module, *operand);
    for _ in 0..4 {
        if cur == phi_val {
            return true;
        }
        let Some(ValueDef::Inst(iid)) = module.value(cur).map(|v| v.def) else {
            break;
        };
        let Some(Op::UnaryOp {
            op: UnOp::ToNumeric | UnOp::ToNumber,
            operand: inner,
        }) = module.inst(iid).map(|i| &i.op)
        else {
            break;
        };
        cur = peel_movs(module, *inner);
    }
    cur == phi_val
}

/// The base (receiver) value of a call instruction: explicit `this` (peeled
/// across `Op::Mov`), or — when `this` is `None` — the receiver of the
/// `LoadProp` / `LoadPropDyn` / `LoadPropIdx` / `LoadPrivate` / `LoadSuper`
/// instruction that produced `callee` (also peeled across `Op::Mov` / `Op::Phi`).
#[must_use]
pub fn call_base_value(module: &Module, call: &Inst) -> Option<ValueId> {
    let Op::Call { callee, this, .. } = &call.op else {
        return None;
    };
    if let Some(t) = this {
        return Some(peel_movs(module, *t));
    }
    base_through_movs(module, *callee).map(|obj| peel_movs(module, obj))
}

fn receiver_of_member_load(op: &Op) -> Option<ValueId> {
    match op {
        Op::LoadProp { object, .. }
        | Op::LoadPropDyn { object, .. }
        | Op::LoadPropIdx { object, .. } => Some(*object),
        Op::LoadPrivate { obj, .. } => Some(*obj),
        Op::LoadSuper { this_value, .. } => Some(*this_value),
        _ => None,
    }
}

fn base_through_movs(module: &Module, value: ValueId) -> Option<ValueId> {
    let v = module.value(value)?;
    let ValueDef::Inst(iid) = v.def else {
        return None;
    };
    let op = module.inst(iid).map(|i| &i.op)?;
    if let Some(obj) = receiver_of_member_load(op) {
        return Some(obj);
    }
    if !matches!(op, Op::Mov { .. } | Op::Phi { .. }) {
        return None;
    }
    let mut visiting = HashSet::new();
    let mut stack = vec![value];
    while let Some(cur) = stack.pop() {
        if !visiting.insert(cur) {
            continue;
        }
        let Some(cv) = module.value(cur) else {
            continue;
        };
        let ValueDef::Inst(ciid) = cv.def else {
            continue;
        };
        let Some(op) = module.inst(ciid).map(|i| &i.op) else {
            continue;
        };
        if let Some(obj) = receiver_of_member_load(op) {
            return Some(obj);
        }
        match op {
            Op::Mov { src } => stack.push(*src),
            Op::Phi { entries } => {
                for (_, incoming) in entries.iter().rev() {
                    stack.push(*incoming);
                }
            }
            _ => {}
        }
    }
    None
}

/// How caller operands bind to callee `params` (`N66`; [`crate::frame`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParamBinding {
    /// Resolved frame-slot layout: `this` → `this_slot`, `args[i]` → `params[formal_base + i]`.
    Precise {
        /// Index of the implicit `this` slot in `params`, if present.
        this_slot: Option<usize>,
        /// Index of the first formal argument in `params` (`= implicit_count()`).
        formal_base: usize,
    },
    /// Non-static function without a `callType` annotation (or malformed short
    /// `params` vector): conservative over-approximation across all `params`.
    OverApproxAll,
}

/// Resolve the interprocedural parameter binding layout for `callee` (`N66`).
#[must_use]
pub fn param_binding(module: &Module, callee: FuncId) -> ParamBinding {
    let Some(fd) = module.func(callee) else {
        return ParamBinding::OverApproxAll;
    };
    let Some(slots) = frame_slots_of(module, callee) else {
        return ParamBinding::OverApproxAll;
    };
    if fd.params.len() < slots.implicit_count() {
        return ParamBinding::OverApproxAll;
    }
    ParamBinding::Precise {
        this_slot: slots.this_index(),
        formal_base: slots.implicit_count(),
    }
}

/// Compact `[u64]` bitset indexed by `FuncId::index()` (`8x` denser than `Vec<bool>`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FuncBitSet(Box<[u64]>);

impl FuncBitSet {
    /// Allocate a zeroed bitset covering `n_funcs` function indices.
    #[must_use]
    #[inline]
    pub fn new(n_funcs: usize) -> Self {
        Self(vec![0u64; n_funcs.div_ceil(64)].into_boxed_slice())
    }

    /// Allocate a bitset with bits `0..n_funcs` initialized to `1`.
    #[must_use]
    #[inline]
    pub fn new_all_set(n_funcs: usize) -> Self {
        let mut words = vec![!0u64; n_funcs.div_ceil(64)];
        let rem = n_funcs % 64;
        if rem != 0
            && let Some(last) = words.last_mut()
        {
            *last = (1u64 << rem) - 1;
        }
        Self(words.into_boxed_slice())
    }

    /// Test whether bit `fi` is set (`false` when out of bounds).
    #[must_use]
    #[inline]
    pub fn get(&self, fi: usize) -> bool {
        self.0
            .get(fi / 64)
            .is_some_and(|&w| ((w >> (fi % 64)) & 1) != 0)
    }

    /// Set bit `fi` if in bounds; returns `true` iff bit `fi` transitioned `0 -> 1`.
    #[inline]
    pub fn set(&mut self, fi: usize) -> bool {
        let Some(w) = self.0.get_mut(fi / 64) else {
            return false;
        };
        let mask = 1u64 << (fi % 64);
        if (*w & mask) != 0 {
            false
        } else {
            *w |= mask;
            true
        }
    }

    /// Whether every bit in the set is `0`.
    #[must_use]
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.0.iter().all(|&w| w == 0)
    }

    /// Whether `self` and `other` share at least one `1` bit.
    #[must_use]
    #[inline]
    pub fn intersects(&self, other: &Self) -> bool {
        self.0
            .iter()
            .zip(other.0.iter())
            .any(|(&a, &b)| (a & b) != 0)
    }

    /// In-place bitwise union (`self |= other`).
    #[inline]
    pub fn or_with(&mut self, other: &Self) {
        for (a, &b) in self.0.iter_mut().zip(other.0.iter()) {
            *a |= b;
        }
    }

    /// In-place bitwise intersection (`self &= other`).
    #[inline]
    pub fn and_with(&mut self, other: &Self) {
        let shared = self.0.len().min(other.0.len());
        for (a, &b) in self.0[..shared].iter_mut().zip(other.0[..shared].iter()) {
            *a &= b;
        }
        for tail in &mut self.0[shared..] {
            *tail = 0;
        }
    }

    /// In-place bitwise difference (`self &= !other`).
    #[inline]
    pub fn and_not_with(&mut self, other: &Self) {
        for (a, &b) in self.0.iter_mut().zip(other.0.iter()) {
            *a &= !b;
        }
    }

    /// Invoke `f(bit_index)` in strictly ascending order for every `1` bit in `self`.
    #[inline]
    pub fn for_each_set(&self, mut f: impl FnMut(usize)) {
        for (wi, &word) in self.0.iter().enumerate() {
            let mut w = word;
            while w != 0 {
                let tz = w.trailing_zeros() as usize;
                f(wi * 64 + tz);
                w &= w - 1;
            }
        }
    }

    /// Invoke `f(bit_index)` in ascending order for every set bit in `self ∩ mask`.
    #[inline]
    pub fn for_each_in(&self, mask: &Self, mut f: impl FnMut(usize)) {
        let n = self.0.len().min(mask.0.len());
        for wi in 0..n {
            let mut w = self.0[wi] & mask.0[wi];
            while w != 0 {
                let tz = w.trailing_zeros() as usize;
                f(wi * 64 + tz);
                w &= w - 1;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use abcd_ir::{CmpOp, Edge, EdgeKind, UnOp};

    use super::*;
    use crate::testutil::{add_block, add_func, add_param, emit, entry_of, link, mk_module};

    #[test]
    fn classify_dyn_prop_key_recognizes_induction_phi_and_numeric_binops() {
        let mut m = mk_module();
        let f = add_func(&mut m);
        let p_this = add_param(&mut m, f, 0);
        let p_start = add_param(&mut m, f, 1);
        let p_other = add_param(&mut m, f, 2);
        let _ = p_this;

        let b_entry = entry_of(&m, f);
        let b_loop = add_block(&mut m, f);
        let b_latch = add_block(&mut m, f);
        link(&mut m, b_entry, b_loop);
        link(&mut m, b_loop, b_latch);
        link(&mut m, b_latch, b_loop);
        let e_entry = Edge {
            from: b_entry,
            kind: EdgeKind::Normal,
        };
        let e_latch = Edge {
            from: b_latch,
            kind: EdgeKind::Normal,
        };

        // `for (let i = p_start; ...; i++)` with untyped `p_start: Ty::Any`:
        // first iteration yields `ToPropertyKey(p_start)` (potentially any string),
        // so `phi_any` must stay conservative (`AnyDynamic`).
        let phi_any = emit(&mut m, b_loop, Op::Phi { entries: vec![] });
        let to_num_any = emit(
            &mut m,
            b_latch,
            Op::UnaryOp {
                op: UnOp::ToNumeric,
                operand: phi_any,
            },
        );
        let inc_any = emit(
            &mut m,
            b_latch,
            Op::UnaryOp {
                op: UnOp::Inc,
                operand: to_num_any,
            },
        );
        let ValueDef::Inst(phi_any_iid) = m.value(phi_any).unwrap().def else {
            panic!("expected Inst def for phi_any");
        };
        m.inst_mut(phi_any_iid).unwrap().op = Op::Phi {
            entries: vec![(e_entry, p_start), (e_latch, inc_any)],
        };
        assert_eq!(classify_dyn_prop_key(&m, phi_any), FieldKey::AnyDynamic);

        // Numeric base `0` + `Inc(ToNumeric(phi))` and `Dec(ToNumber(Mov(phi)))` -> `AnyIndex`.
        let zero_cid = m.consts.push(Const::Int32(0));
        let zero_start = emit(&mut m, b_entry, Op::LoadConst(zero_cid));
        let phi = emit(&mut m, b_loop, Op::Phi { entries: vec![] });
        let to_num = emit(
            &mut m,
            b_latch,
            Op::UnaryOp {
                op: UnOp::ToNumeric,
                operand: phi,
            },
        );
        let inc = emit(
            &mut m,
            b_latch,
            Op::UnaryOp {
                op: UnOp::Inc,
                operand: to_num,
            },
        );
        let ValueDef::Inst(phi_iid) = m.value(phi).unwrap().def else {
            panic!("expected Inst def for phi");
        };
        m.inst_mut(phi_iid).unwrap().op = Op::Phi {
            entries: vec![(e_entry, zero_start), (e_latch, inc)],
        };
        assert_eq!(classify_dyn_prop_key(&m, phi), FieldKey::AnyIndex);

        let phi_dec = emit(&mut m, b_loop, Op::Phi { entries: vec![] });
        let mov_phi = emit(&mut m, b_latch, Op::Mov { src: phi_dec });
        let to_number = emit(
            &mut m,
            b_latch,
            Op::UnaryOp {
                op: UnOp::ToNumber,
                operand: mov_phi,
            },
        );
        let dec = emit(
            &mut m,
            b_latch,
            Op::UnaryOp {
                op: UnOp::Dec,
                operand: to_number,
            },
        );
        let mov_dec = emit(&mut m, b_latch, Op::Mov { src: dec });
        let ValueDef::Inst(phi_dec_iid) = m.value(phi_dec).unwrap().def else {
            panic!("expected Inst def for phi_dec");
        };
        m.inst_mut(phi_dec_iid).unwrap().op = Op::Phi {
            entries: vec![(e_entry, zero_start), (e_latch, mov_dec)],
        };
        assert_eq!(classify_dyn_prop_key(&m, phi_dec), FieldKey::AnyIndex);

        // Non-numeric string base `"secret"` + `Inc` must stay `AnyDynamic`.
        let str_cid = m.consts.push(Const::String(m.sym.intern("secret")));
        let str_start = emit(&mut m, b_entry, Op::LoadConst(str_cid));
        let phi_str = emit(&mut m, b_loop, Op::Phi { entries: vec![] });
        let inc_str = emit(
            &mut m,
            b_latch,
            Op::UnaryOp {
                op: UnOp::Inc,
                operand: phi_str,
            },
        );
        let ValueDef::Inst(phi_str_iid) = m.value(phi_str).unwrap().def else {
            panic!("expected Inst def for phi_str");
        };
        m.inst_mut(phi_str_iid).unwrap().op = Op::Phi {
            entries: vec![(e_entry, str_start), (e_latch, inc_str)],
        };
        assert_eq!(classify_dyn_prop_key(&m, phi_str), FieldKey::AnyDynamic);

        // Degenerate self-cycle `Phi((b_latch, Inc(phi_self)))` with zero base arms -> `AnyDynamic`.
        let phi_self = emit(&mut m, b_loop, Op::Phi { entries: vec![] });
        let inc_self = emit(
            &mut m,
            b_latch,
            Op::UnaryOp {
                op: UnOp::Inc,
                operand: phi_self,
            },
        );
        let ValueDef::Inst(phi_self_iid) = m.value(phi_self).unwrap().def else {
            panic!("expected Inst def for phi_self");
        };
        m.inst_mut(phi_self_iid).unwrap().op = Op::Phi {
            entries: vec![(e_latch, inc_self)],
        };
        assert_eq!(classify_dyn_prop_key(&m, phi_self), FieldKey::AnyDynamic);

        // Non-induction `Phi(p_start, p_other)` stays conservative (`AnyDynamic`).
        let plain_phi = emit(
            &mut m,
            b_loop,
            Op::Phi {
                entries: vec![(e_entry, p_start), (e_latch, p_other)],
            },
        );
        assert_eq!(classify_dyn_prop_key(&m, plain_phi), FieldKey::AnyDynamic);

        // Non-`Add` arithmetic/bitwise `BinOp`s always produce `Number`/`BigInt` (`AnyIndex`),
        // whereas `BinOp::Add` on untyped params and `Compare` stay `AnyDynamic`.
        for num_op in [
            BinOp::Sub,
            BinOp::Mul,
            BinOp::Shr,
            BinOp::Ashr,
            BinOp::BitAnd,
        ] {
            let v = emit(
                &mut m,
                b_entry,
                Op::BinaryOp {
                    op: num_op,
                    left: p_start,
                    right: p_other,
                },
            );
            assert_eq!(classify_dyn_prop_key(&m, v), FieldKey::AnyIndex);
        }
        let add_untyped = emit(
            &mut m,
            b_entry,
            Op::BinaryOp {
                op: BinOp::Add,
                left: p_start,
                right: p_other,
            },
        );
        assert_eq!(classify_dyn_prop_key(&m, add_untyped), FieldKey::AnyDynamic);

        let cmp_bool = emit(
            &mut m,
            b_entry,
            Op::Compare {
                op: CmpOp::StrictEq,
                left: p_start,
                right: p_other,
            },
        );
        assert_eq!(classify_dyn_prop_key(&m, cmp_bool), FieldKey::AnyDynamic);
    }

    #[test]
    fn func_bitset_or_with_and_with_handle_mismatched_lengths() {
        let mut wide = FuncBitSet::new(140);
        wide.set(3);
        wide.set(70);
        wide.set(135);

        let mut narrow = FuncBitSet::new(64);
        narrow.set(3);
        narrow.set(42);

        let mut u_wide = wide.clone();
        u_wide.or_with(&narrow);
        assert!(u_wide.get(3) && u_wide.get(42) && u_wide.get(70) && u_wide.get(135));

        let mut u_narrow = narrow.clone();
        u_narrow.or_with(&wide);
        assert!(u_narrow.get(3) && u_narrow.get(42) && !u_narrow.get(70));

        let mut i_wide = wide.clone();
        i_wide.and_with(&narrow);
        assert!(i_wide.get(3));
        assert!(!i_wide.get(42) && !i_wide.get(70) && !i_wide.get(135));

        let mut i_narrow = narrow;
        i_narrow.and_with(&wide);
        assert!(i_narrow.get(3) && !i_narrow.get(42));

        let mut mask = FuncBitSet::new(200);
        mask.set(0);
        mask.set(3);
        mask.set(63);
        mask.set(70);
        mask.set(135);
        mask.set(190);
        wide.set(63);
        let mut visited = Vec::new();
        wide.for_each_in(&mask, |idx| visited.push(idx));
        assert_eq!(visited, vec![3, 63, 70, 135]);
    }

    #[test]
    fn func_bitset_and_not_with_and_for_each_set_across_word_boundaries() {
        let empty = FuncBitSet::new(130);
        let mut empty_out = Vec::new();
        empty.for_each_set(|idx| empty_out.push(idx));
        assert!(empty_out.is_empty());

        let mut wide = FuncBitSet::new(192);
        for bit in [191, 128, 127, 64, 63, 0, 42, 95, 150] {
            assert!(wide.set(bit));
        }
        let mut all_wide = Vec::new();
        wide.for_each_set(|idx| all_wide.push(idx));
        assert_eq!(all_wide, vec![0, 42, 63, 64, 95, 127, 128, 150, 191]);

        // `self` wider than `other`: shared words (`0..128`) are masked, trailing word (`128..192`) stays intact.
        let mut narrow = FuncBitSet::new(128);
        for bit in [0, 63, 64, 100, 127] {
            narrow.set(bit);
        }
        let mut diff_wide = wide.clone();
        diff_wide.and_not_with(&narrow);
        let mut diff_wide_bits = Vec::new();
        diff_wide.for_each_set(|idx| diff_wide_bits.push(idx));
        assert_eq!(diff_wide_bits, vec![42, 95, 128, 150, 191]);

        // `self` narrower than `other`: extra words in `other` (`64..192`) are ignored cleanly.
        let mut diff_narrow = FuncBitSet::new(64);
        for bit in [0, 17, 42, 63] {
            diff_narrow.set(bit);
        }
        diff_narrow.and_not_with(&wide);
        let mut diff_narrow_bits = Vec::new();
        diff_narrow.for_each_set(|idx| diff_narrow_bits.push(idx));
        assert_eq!(diff_narrow_bits, vec![17]);
    }
}
