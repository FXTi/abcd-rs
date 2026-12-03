//! Virtual register read/write traversal and `StackFrameLayout` argument slot helpers.

use crate::op::{HbcOp, Reg};

/// Number of outgoing call metadata slots reserved at the top of a caller's frame
/// (`PreviousFrame (-1)` through `CalleeClosureOrCB (-6)` in `StackFrameLayout.h`).
pub const CALLER_EXTRA_REGISTERS_AT_END: u32 = 6;

/// Number of scratch slots at the start of a callee frame (`Scratch (0)` in `StackFrameLayout.h`).
pub const CALLEE_EXTRA_REGISTERS_AT_START: u32 = 1;

/// Compute the caller frame register holding `this` (`ThisArg = -7`, i.e. `r_{frame_size - 7}`)
/// for `Call`, `Construct`, and `CallDirect` instructions.
#[must_use]
#[inline]
pub const fn call_this_reg(frame_size: u32) -> Option<Reg> {
    match frame_size.checked_sub(CALLER_EXTRA_REGISTERS_AT_END + 1) {
        Some(r) => Some(Reg(r)),
        None => None,
    }
}

/// Compute the caller frame register holding outgoing call argument `arg_index_including_this`
/// (`0` = `this`, `1` = `arg0`, `2` = `arg1`, ...) in reverse order from the top of `frame_size`.
#[must_use]
#[inline]
pub const fn call_arg_reg(frame_size: u32, arg_index_including_this: u32) -> Option<Reg> {
    let Some(this_slot) = frame_size.checked_sub(CALLER_EXTRA_REGISTERS_AT_END + 1) else {
        return None;
    };
    match this_slot.checked_sub(arg_index_including_this) {
        Some(r) => Some(Reg(r)),
        None => None,
    }
}

impl HbcOp {
    /// Visit every explicit [`Reg`] operand read by `self` (in canonical operand order).
    ///
    /// Note: Outgoing frame-tail argument registers read implicitly by `Call`, `Construct`,
    /// `CallDirect`, and `CallBuiltin` depend on `FunctionHeader.frameSize`; use
    /// [`Self::for_each_reg_read_with_frame`] when `frame_size` is known.
    pub fn for_each_reg_read(&self, mut f: impl FnMut(Reg)) {
        match *self {
            Self::Unreachable
            | Self::NewObjectWithBuffer { .. }
            | Self::NewObject { .. }
            | Self::NewArrayWithBuffer { .. }
            | Self::NewArray { .. }
            | Self::GetEnvironment { .. }
            | Self::GetGlobalObject { .. }
            | Self::GetNewTarget { .. }
            | Self::CreateEnvironment { .. }
            | Self::DeclareGlobalVar { .. }
            | Self::ThrowIfHasRestrictedGlobalProperty { .. }
            | Self::CallDirect { .. }
            | Self::CallBuiltin { .. }
            | Self::GetBuiltinClosure { .. }
            | Self::Catch { .. }
            | Self::Debugger
            | Self::AsyncBreakCheck
            | Self::ProfilePoint { .. }
            | Self::LoadParam { .. }
            | Self::LoadConstInt { .. }
            | Self::LoadConstDouble { .. }
            | Self::LoadConstBigInt { .. }
            | Self::LoadConstString { .. }
            | Self::LoadConstEmpty { .. }
            | Self::LoadConstUndefined { .. }
            | Self::LoadConstNull { .. }
            | Self::LoadConstTrue { .. }
            | Self::LoadConstFalse { .. }
            | Self::LoadConstZero { .. }
            | Self::LoadThisNS { .. }
            | Self::CreateRegExp { .. }
            | Self::StartGenerator
            | Self::ResumeGenerator { .. }
            | Self::CompleteGenerator
            | Self::Jmp { .. }
            | Self::SaveGenerator { .. } => {}

            Self::NewObjectWithParent { parent: r, .. }
            | Self::Mov { src: r, .. }
            | Self::Negate { src: r, .. }
            | Self::Not { src: r, .. }
            | Self::BitNot { src: r, .. }
            | Self::TypeOf { src: r, .. }
            | Self::Inc { src: r, .. }
            | Self::Dec { src: r, .. }
            | Self::LoadFromEnvironment { env: r, .. }
            | Self::CreateInnerEnvironment { parent: r, .. }
            | Self::GetById { obj: r, .. }
            | Self::TryGetById { obj: r, .. }
            | Self::DelById { obj: r, .. }
            | Self::GetPNameList { obj: r, .. }
            | Self::Call { callee: r, .. }
            | Self::Construct { callee: r, .. }
            | Self::Ret { value: r }
            | Self::DirectEval { eval_text: r, .. }
            | Self::Throw { value: r }
            | Self::ThrowIfEmpty { src: r, .. }
            | Self::CreateClosure { env: r, .. }
            | Self::CreateGeneratorClosure { env: r, .. }
            | Self::CreateAsyncClosure { env: r, .. }
            | Self::CoerceThisNS { src: r, .. }
            | Self::ToNumber { src: r, .. }
            | Self::ToNumeric { src: r, .. }
            | Self::ToInt32 { src: r, .. }
            | Self::AddEmptyString { src: r, .. }
            | Self::GetArgumentsLength { lazy_reg: r, .. }
            | Self::ReifyArguments { lazy_reg: r }
            | Self::SwitchImm { val: r, .. }
            | Self::CreateGenerator { env: r, .. }
            | Self::IteratorBegin {
                source_or_next: r, ..
            }
            | Self::IteratorClose { iter_or_idx: r, .. }
            | Self::JmpTrue { cond: r, .. }
            | Self::JmpFalse { cond: r, .. }
            | Self::JmpUndefined { cond: r, .. } => f(r),

            Self::Eq { lhs: a, rhs: b, .. }
            | Self::StrictEq { lhs: a, rhs: b, .. }
            | Self::Neq { lhs: a, rhs: b, .. }
            | Self::StrictNeq { lhs: a, rhs: b, .. }
            | Self::Less { lhs: a, rhs: b, .. }
            | Self::LessEq { lhs: a, rhs: b, .. }
            | Self::Greater { lhs: a, rhs: b, .. }
            | Self::GreaterEq { lhs: a, rhs: b, .. }
            | Self::Add { lhs: a, rhs: b, .. }
            | Self::AddN { lhs: a, rhs: b, .. }
            | Self::Mul { lhs: a, rhs: b, .. }
            | Self::MulN { lhs: a, rhs: b, .. }
            | Self::Div { lhs: a, rhs: b, .. }
            | Self::DivN { lhs: a, rhs: b, .. }
            | Self::Mod { lhs: a, rhs: b, .. }
            | Self::Sub { lhs: a, rhs: b, .. }
            | Self::SubN { lhs: a, rhs: b, .. }
            | Self::LShift { lhs: a, rhs: b, .. }
            | Self::RShift { lhs: a, rhs: b, .. }
            | Self::URshift { lhs: a, rhs: b, .. }
            | Self::BitAnd { lhs: a, rhs: b, .. }
            | Self::BitXor { lhs: a, rhs: b, .. }
            | Self::BitOr { lhs: a, rhs: b, .. }
            | Self::InstanceOf { lhs: a, rhs: b, .. }
            | Self::IsIn { lhs: a, rhs: b, .. }
            | Self::StoreToEnvironment {
                env: a, value: b, ..
            }
            | Self::StoreNPToEnvironment {
                env: a, value: b, ..
            }
            | Self::PutById {
                obj: a, value: b, ..
            }
            | Self::TryPutById {
                obj: a, value: b, ..
            }
            | Self::PutNewOwnById {
                obj: a, value: b, ..
            }
            | Self::PutNewOwnNEById {
                obj: a, value: b, ..
            }
            | Self::PutOwnByIndex {
                obj: a, value: b, ..
            }
            | Self::GetByVal { obj: a, key: b, .. }
            | Self::DelByVal { obj: a, key: b, .. }
            | Self::Call1 {
                callee: a, arg0: b, ..
            }
            | Self::CreateThis {
                prototype: a,
                closure: b,
                ..
            }
            | Self::SelectObject {
                this_obj: a,
                constructed: b,
                ..
            }
            | Self::GetArgumentsPropByVal {
                index: a,
                lazy_reg: b,
                ..
            }
            | Self::IteratorNext {
                iter_or_idx: a,
                source_or_next: b,
                ..
            }
            | Self::JLess { lhs: a, rhs: b, .. }
            | Self::JNotLess { lhs: a, rhs: b, .. }
            | Self::JLessN { lhs: a, rhs: b, .. }
            | Self::JNotLessN { lhs: a, rhs: b, .. }
            | Self::JLessEqual { lhs: a, rhs: b, .. }
            | Self::JNotLessEqual { lhs: a, rhs: b, .. }
            | Self::JLessEqualN { lhs: a, rhs: b, .. }
            | Self::JNotLessEqualN { lhs: a, rhs: b, .. }
            | Self::JGreater { lhs: a, rhs: b, .. }
            | Self::JNotGreater { lhs: a, rhs: b, .. }
            | Self::JGreaterN { lhs: a, rhs: b, .. }
            | Self::JNotGreaterN { lhs: a, rhs: b, .. }
            | Self::JGreaterEqual { lhs: a, rhs: b, .. }
            | Self::JNotGreaterEqual { lhs: a, rhs: b, .. }
            | Self::JGreaterEqualN { lhs: a, rhs: b, .. }
            | Self::JNotGreaterEqualN { lhs: a, rhs: b, .. }
            | Self::JEqual { lhs: a, rhs: b, .. }
            | Self::JNotEqual { lhs: a, rhs: b, .. }
            | Self::JStrictEqual { lhs: a, rhs: b, .. }
            | Self::JStrictNotEqual { lhs: a, rhs: b, .. } => {
                f(a);
                f(b);
            }

            Self::PutOwnByVal {
                obj: a,
                value: b,
                key: c,
                ..
            }
            | Self::PutByVal {
                obj: a,
                key: b,
                value: c,
            }
            | Self::Call2 {
                callee: a,
                arg0: b,
                arg1: c,
                ..
            } => {
                f(a);
                f(b);
                f(c);
            }

            Self::PutOwnGetterSetterByVal {
                obj: a,
                key: b,
                getter: c,
                setter: d,
                ..
            }
            | Self::GetNextPName {
                prop_list: a,
                obj: b,
                iter_idx: c,
                list_size: d,
                ..
            }
            | Self::Call3 {
                callee: a,
                arg0: b,
                arg1: c,
                arg2: d,
                ..
            } => {
                f(a);
                f(b);
                f(c);
                f(d);
            }

            Self::Call4 {
                callee,
                arg0,
                arg1,
                arg2,
                arg3,
                ..
            } => {
                f(callee);
                f(arg0);
                f(arg1);
                f(arg2);
                f(arg3);
            }
        }
    }

    /// Visit every explicit [`Reg`] read by `self` **plus** all outgoing frame-tail argument
    /// registers read by `Call`, `Construct`, `CallDirect`, and `CallBuiltin` in `frame_size`.
    pub fn for_each_reg_read_with_frame(&self, frame_size: u32, mut f: impl FnMut(Reg)) {
        self.for_each_reg_read(&mut f);
        match *self {
            Self::Call { argc, .. } | Self::Construct { argc, .. } => {
                for k in 0..argc {
                    if let Some(reg) = call_arg_reg(frame_size, k) {
                        f(reg);
                    }
                }
            }
            Self::CallDirect { argc, .. } => {
                for k in 0..u32::from(argc) {
                    if let Some(reg) = call_arg_reg(frame_size, k) {
                        f(reg);
                    }
                }
            }
            Self::CallBuiltin { argc, .. } => {
                // `CallBuiltin` sets `thisArg` (`k = 0`) to `undefined` and reads `k = 1..argc`.
                for k in 1..argc {
                    if let Some(reg) = call_arg_reg(frame_size, k) {
                        f(reg);
                    }
                }
            }
            _ => {}
        }
    }

    /// Visit every [`Reg`] operand written (defined or mutated in-place) by `self`.
    pub fn for_each_reg_write(&self, mut f: impl FnMut(Reg)) {
        match *self {
            Self::NewObjectWithBuffer { dst, .. }
            | Self::NewObject { dst }
            | Self::NewObjectWithParent { dst, .. }
            | Self::NewArrayWithBuffer { dst, .. }
            | Self::NewArray { dst, .. }
            | Self::Mov { dst, .. }
            | Self::Negate { dst, .. }
            | Self::Not { dst, .. }
            | Self::BitNot { dst, .. }
            | Self::TypeOf { dst, .. }
            | Self::Eq { dst, .. }
            | Self::StrictEq { dst, .. }
            | Self::Neq { dst, .. }
            | Self::StrictNeq { dst, .. }
            | Self::Less { dst, .. }
            | Self::LessEq { dst, .. }
            | Self::Greater { dst, .. }
            | Self::GreaterEq { dst, .. }
            | Self::Add { dst, .. }
            | Self::AddN { dst, .. }
            | Self::Mul { dst, .. }
            | Self::MulN { dst, .. }
            | Self::Div { dst, .. }
            | Self::DivN { dst, .. }
            | Self::Mod { dst, .. }
            | Self::Sub { dst, .. }
            | Self::SubN { dst, .. }
            | Self::LShift { dst, .. }
            | Self::RShift { dst, .. }
            | Self::URshift { dst, .. }
            | Self::BitAnd { dst, .. }
            | Self::BitXor { dst, .. }
            | Self::BitOr { dst, .. }
            | Self::Inc { dst, .. }
            | Self::Dec { dst, .. }
            | Self::InstanceOf { dst, .. }
            | Self::IsIn { dst, .. }
            | Self::GetEnvironment { dst, .. }
            | Self::LoadFromEnvironment { dst, .. }
            | Self::GetGlobalObject { dst }
            | Self::GetNewTarget { dst }
            | Self::CreateEnvironment { dst }
            | Self::CreateInnerEnvironment { dst, .. }
            | Self::GetById { dst, .. }
            | Self::TryGetById { dst, .. }
            | Self::DelById { dst, .. }
            | Self::GetByVal { dst, .. }
            | Self::DelByVal { dst, .. }
            | Self::Call { dst, .. }
            | Self::Construct { dst, .. }
            | Self::Call1 { dst, .. }
            | Self::CallDirect { dst, .. }
            | Self::Call2 { dst, .. }
            | Self::Call3 { dst, .. }
            | Self::Call4 { dst, .. }
            | Self::CallBuiltin { dst, .. }
            | Self::GetBuiltinClosure { dst, .. }
            | Self::Catch { dst }
            | Self::DirectEval { dst, .. }
            | Self::ThrowIfEmpty { dst, .. }
            | Self::CreateClosure { dst, .. }
            | Self::CreateGeneratorClosure { dst, .. }
            | Self::CreateAsyncClosure { dst, .. }
            | Self::CreateThis { dst, .. }
            | Self::SelectObject { dst, .. }
            | Self::LoadParam { dst, .. }
            | Self::LoadConstInt { dst, .. }
            | Self::LoadConstDouble { dst, .. }
            | Self::LoadConstBigInt { dst, .. }
            | Self::LoadConstString { dst, .. }
            | Self::LoadConstEmpty { dst }
            | Self::LoadConstUndefined { dst }
            | Self::LoadConstNull { dst }
            | Self::LoadConstTrue { dst }
            | Self::LoadConstFalse { dst }
            | Self::LoadConstZero { dst }
            | Self::CoerceThisNS { dst, .. }
            | Self::LoadThisNS { dst }
            | Self::ToNumber { dst, .. }
            | Self::ToNumeric { dst, .. }
            | Self::ToInt32 { dst, .. }
            | Self::AddEmptyString { dst, .. }
            | Self::GetArgumentsLength { dst, .. }
            | Self::ReifyArguments { lazy_reg: dst }
            | Self::CreateRegExp { dst, .. }
            | Self::CreateGenerator { dst, .. } => f(dst),

            Self::GetArgumentsPropByVal {
                dst: a,
                lazy_reg: b,
                ..
            }
            | Self::ResumeGenerator {
                dst: a,
                is_return: b,
            }
            | Self::IteratorBegin {
                iter_or_idx: a,
                source_or_next: b,
            }
            | Self::IteratorNext {
                dst: a,
                iter_or_idx: b,
                ..
            }
            | Self::GetNextPName {
                dst: a,
                iter_idx: b,
                ..
            } => {
                f(a);
                f(b);
            }

            Self::GetPNameList {
                prop_list,
                iter_idx,
                list_size,
                ..
            } => {
                f(prop_list);
                f(iter_idx);
                f(list_size);
            }

            _ => {}
        }
    }
}
