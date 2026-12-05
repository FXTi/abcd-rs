//! Cycle-safe (`O(1)` stack and `O(1)` space via Floyd's tortoise-and-hare)
//! SSA definition-chain query helpers over [`Module`].

use crate::consts::Const;
use crate::function::ValueDef;
use crate::id::{ConstId, FuncId, Sym, ValueId};
use crate::module::Module;
use crate::op::Op;

#[inline]
fn step_mov(module: &Module, val: ValueId) -> Option<ValueId> {
    let ValueDef::Inst(iid) = module.value(val)?.def else {
        return None;
    };
    match &module.inst(iid)?.op {
        Op::Mov { src } => Some(*src),
        _ => None,
    }
}

#[inline]
fn step_mov_or_hole_guard(module: &Module, val: ValueId) -> Option<ValueId> {
    let ValueDef::Inst(iid) = module.value(val)?.def else {
        return None;
    };
    match &module.inst(iid)?.op {
        Op::Mov { src }
        | Op::ThrowUndefinedIfHole { value: src, .. }
        | Op::ThrowUndefinedIfHoleWithName { value: src, .. } => Some(*src),
        _ => None,
    }
}

#[inline]
fn step_closure_carrier(module: &Module, val: ValueId) -> Option<ValueId> {
    let ValueDef::Inst(iid) = module.value(val)?.def else {
        return None;
    };
    match &module.inst(iid)?.op {
        Op::Mov { src }
        | Op::ThrowUndefinedIfHole { value: src, .. }
        | Op::ThrowUndefinedIfHoleWithName { value: src, .. }
        | Op::AllocClosure { func: src }
        | Op::DefineMethod { func: src, .. }
        | Op::CreateGenerator { func: src }
        | Op::CreateAsyncGenerator { func: src } => Some(*src),
        _ => None,
    }
}

#[inline]
fn peel_chain_floyd<F>(val: ValueId, mut step: F) -> ValueId
where
    F: FnMut(ValueId) -> Option<ValueId>,
{
    let Some(mut slow) = step(val) else {
        return val;
    };
    let Some(mut fast) = step(slow) else {
        return slow;
    };
    while slow != fast {
        let Some(f1) = step(fast) else {
            return fast;
        };
        let Some(f2) = step(f1) else {
            return f1;
        };
        let Some(s1) = step(slow) else {
            return slow;
        };
        slow = s1;
        fast = f2;
    }
    // Malformed cyclic SSA chain: break deterministically at minimum `ValueId` (`N20`).
    let mut min_v = slow;
    let mut cur = slow;
    while let Some(next) = step(cur) {
        if next < min_v {
            min_v = next;
        }
        if next == slow {
            break;
        }
        cur = next;
    }
    min_v
}

/// Peel [`Op::Mov`] copies backward to the underlying non-`Mov` SSA definition
/// in `O(hops)` time and `O(1)` space (`0` heap allocations).
///
/// On malformed cyclic `Op::Mov` chains, terminates cleanly and returns the
/// canonical minimum [`ValueId`] on the cycle (`N20`).
#[must_use]
pub fn peel_movs(module: &Module, val: ValueId) -> ValueId {
    peel_chain_floyd(val, |cur| step_mov(module, cur))
}

/// Peel [`Op::Mov`], [`Op::ThrowUndefinedIfHole`], and
/// [`Op::ThrowUndefinedIfHoleWithName`] pass-through guards backward in
/// `O(hops)` time and `O(1)` space (`0` heap allocations).
#[must_use]
pub fn peel_movs_and_hole_checks(module: &Module, val: ValueId) -> ValueId {
    peel_chain_floyd(val, |cur| step_mov_or_hole_guard(module, cur))
}

/// Peel [`Op::Mov`], TDZ hole guards, [`Op::AllocClosure`], [`Op::DefineMethod`],
/// and generator-creation wrappers to recover the underlying [`FuncId`] from
/// [`Op::DefineFunc`] or [`Const::MethodRef`].
#[must_use]
pub fn peel_closure_func(module: &Module, val: ValueId) -> Option<FuncId> {
    let root = peel_chain_floyd(val, |cur| step_closure_carrier(module, cur));
    match module.value(root)?.def {
        ValueDef::Const(cid) => match module.consts.get(cid) {
            Some(Const::MethodRef { func, .. }) => Some(*func),
            _ => None,
        },
        ValueDef::Inst(iid) => match &module.inst(iid)?.op {
            Op::DefineFunc { body, .. } => Some(*body),
            Op::LoadConst(cid) => match module.consts.get(*cid) {
                Some(Const::MethodRef { func, .. }) => Some(*func),
                _ => None,
            },
            _ => None,
        },
        ValueDef::Param(_) | ValueDef::ExceptionParam(_) => None,
    }
}

/// Resolve `val` (peeled across [`Op::Mov`] copies only) to a pooled
/// [`ConstId`] when defined by [`ValueDef::Const`] or [`Op::LoadConst`].
///
/// Callers that also want to look through TDZ hole guards should pass
/// `peel_movs_and_hole_checks(module, val)` explicitly.
#[must_use]
pub fn const_id_of(module: &Module, val: ValueId) -> Option<ConstId> {
    let root = peel_movs(module, val);
    match module.value(root)?.def {
        ValueDef::Const(cid) => Some(cid),
        ValueDef::Inst(iid) => match &module.inst(iid)?.op {
            Op::LoadConst(cid) => Some(*cid),
            _ => None,
        },
        ValueDef::Param(_) | ValueDef::ExceptionParam(_) => None,
    }
}

/// Resolve `val` (peeled across [`Op::Mov`] copies only) to an interned
/// [`Sym`] when backed by [`Const::String`].
#[must_use]
pub fn const_string_sym(module: &Module, val: ValueId) -> Option<Sym> {
    let cid = const_id_of(module, val)?;
    match module.consts.get(cid) {
        Some(Const::String(sym)) => Some(*sym),
        _ => None,
    }
}

/// Resolve `val` (peeled across [`Op::Mov`] copies only) to its UTF-8
/// `&str` slice when backed by [`Const::String`].
#[must_use]
pub fn const_str(module: &Module, val: ValueId) -> Option<&str> {
    let sym = const_string_sym(module, val)?;
    module.sym.resolve(sym)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::build::FuncBuilder;
    use crate::frame::FrameAbi;
    use crate::function::Inst;
    use crate::id::InstId;
    use crate::module::{Dialect, FunctionKind};
    use crate::op::EnvBase;
    use crate::ty::Ty;

    #[test]
    fn peel_movs_hole_checks_closures_and_cyclic_chains() {
        let mut module = Module::new();
        let target_name = module.sym.intern("inner_fn");
        let target_fn = {
            let mut b = FuncBuilder::new(
                &mut module,
                target_name,
                FunctionKind::Function,
                Dialect::DynamicEcma,
                FrameAbi::DYNAMIC_DEFAULT,
                &[Ty::Any, Ty::Any, Ty::Any],
            );
            let u = b.const_undefined();
            b.ret(Some(u));
            b.finish()
        };

        let outer_name = module.sym.intern("outer_fn");
        let var_sym = module.sym.intern("x");
        let mut b = FuncBuilder::new(
            &mut module,
            outer_name,
            FunctionKind::Function,
            Dialect::DynamicEcma,
            FrameAbi::DYNAMIC_DEFAULT,
            &[Ty::Any, Ty::Any, Ty::Any],
        );
        let s_val = b.const_str("hello_query");
        let m1 = b.emit_val(Op::Mov { src: s_val }, Ty::Any);
        let h1 = b.emit_val(
            Op::ThrowUndefinedIfHoleWithName {
                name: var_sym,
                value: m1,
            },
            Ty::Any,
        );
        let m2 = b.emit_val(Op::Mov { src: h1 }, Ty::Any);

        let def_fn = b.emit_val(
            Op::DefineFunc {
                body: target_fn,
                length: 0,
                env: EnvBase::Current,
                captures: Vec::new(),
            },
            Ty::Any,
        );
        let clos = b.emit_val(Op::AllocClosure { func: def_fn }, Ty::Any);
        let clos_mov = b.emit_val(Op::Mov { src: clos }, Ty::Any);
        b.ret(Some(clos_mov));
        let _ = b.finish();

        assert_eq!(peel_movs(&module, m2), h1);
        assert_eq!(peel_movs_and_hole_checks(&module, m2), s_val);
        // `const_id_of` / `const_string_sym` / `const_str` peel `Op::Mov` only:
        assert_eq!(const_str(&module, m1), Some("hello_query"));
        assert_eq!(
            const_string_sym(&module, m1),
            Some(module.sym.intern("hello_query"))
        );
        assert_eq!(const_id_of(&module, m2), None);
        assert_eq!(const_string_sym(&module, m2), None);
        assert_eq!(const_str(&module, m2), None);
        assert_eq!(
            const_str(&module, peel_movs_and_hole_checks(&module, m2)),
            Some("hello_query")
        );
        assert_eq!(peel_closure_func(&module, clos_mov), Some(target_fn));
        assert_eq!(peel_closure_func(&module, m2), None);

        // Construct an unverified 3-node Mov cycle and verify termination + minimum ID!
        let b0 = module.functions[0].blocks[0];
        let iid_a = InstId::new(module.insts.len() as u32);
        let va = ValueId::new(module.values.len() as u32);
        module.values.push(crate::Value {
            def: ValueDef::Inst(iid_a),
            ty: Ty::Any,
        });
        let iid_b = InstId::new(iid_a.raw() + 1);
        let vb = ValueId::new(va.raw() + 1);
        module.values.push(crate::Value {
            def: ValueDef::Inst(iid_b),
            ty: Ty::Any,
        });
        let iid_c = InstId::new(iid_a.raw() + 2);
        let vc = ValueId::new(va.raw() + 2);
        module.values.push(crate::Value {
            def: ValueDef::Inst(iid_c),
            ty: Ty::Any,
        });
        module.insts.push(Inst {
            op: Op::Mov { src: vb },
            result: Some(va),
            block: b0,
            loc: None,
        });
        module.insts.push(Inst {
            op: Op::Mov { src: vc },
            result: Some(vb),
            block: b0,
            loc: None,
        });
        module.insts.push(Inst {
            op: Op::Mov { src: va },
            result: Some(vc),
            block: b0,
            loc: None,
        });

        assert_eq!(peel_movs(&module, vc), va);
        assert_eq!(peel_movs_and_hole_checks(&module, vb), va);
        assert_eq!(peel_closure_func(&module, vc), None);
        assert_eq!(const_str(&module, vc), None);
    }
}
