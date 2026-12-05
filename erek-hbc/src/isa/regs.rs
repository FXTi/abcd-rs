//! Virtual register read/write traversal and version-aware `StackFrameLayout` helpers.

use super::generated::HbcVersion;
use super::op::{HbcOp, Reg};

/// Number of outgoing call metadata slots reserved at the top of a Legacy HBC (`v84`–`v96`)
/// caller's frame (`PreviousFrame (-1)` through `CalleeClosureOrCB (-6)` in `StackFrameLayout.h`).
pub const CALLER_EXTRA_REGISTERS_AT_END: u32 = 6;

/// Number of outgoing call metadata slots reserved at the top of a Hermes V1 (`v98`–`v99`)
/// caller's frame (`SHLocals (-4)` added between `SavedCodeBlock (-3)` and `ArgCount (-5)` in
/// `sh_stack_frame_layout.h`, so `CalleeClosureOrCB` is `-7` and `ThisArg` is `-8`).
pub const CALLER_EXTRA_REGISTERS_AT_END_V98: u32 = 7;

/// Number of extra slots at the start of a callee frame (`Scratch` / `DebugEnvironment` in `StackFrameLayout.h`).
pub const CALLEE_EXTRA_REGISTERS_AT_START: u32 = 1;

/// Return `CallerExtraRegistersAtEnd` for `version` (`6` for `v84`–`v96`, `7` for `v98`–`v99`).
#[must_use]
#[inline]
pub const fn caller_extra_registers_at_end(version: HbcVersion) -> u32 {
    if version.is_v1() {
        CALLER_EXTRA_REGISTERS_AT_END_V98
    } else {
        CALLER_EXTRA_REGISTERS_AT_END
    }
}

/// Compute the caller frame register holding `this` for `version` (`r_{frame_size - 7}` in
/// `v84`–`v96`, `r_{frame_size - 8}` in `v98`–`v99`).
#[must_use]
#[inline]
pub const fn call_this_reg_for(version: HbcVersion, frame_size: u32) -> Option<Reg> {
    match frame_size.checked_sub(caller_extra_registers_at_end(version) + 1) {
        Some(r) => Some(Reg(r)),
        None => None,
    }
}

/// Compute the caller frame register holding outgoing call argument `arg_index_including_this`
/// (`0` = `this`, `1` = `arg0`, `2` = `arg1`, ...) in reverse order from the top of `frame_size`
/// for `version`.
#[must_use]
#[inline]
pub const fn call_arg_reg_for(
    version: HbcVersion,
    frame_size: u32,
    arg_index_including_this: u32,
) -> Option<Reg> {
    let Some(this_slot) = call_this_reg_for(version, frame_size) else {
        return None;
    };
    match this_slot.0.checked_sub(arg_index_including_this) {
        Some(r) => Some(Reg(r)),
        None => None,
    }
}

/// Compute the Legacy HBC (`v84`–`v96`) caller frame register holding `this` (`r_{frame_size - 7}`).
#[must_use]
#[inline]
pub const fn call_this_reg(frame_size: u32) -> Option<Reg> {
    call_this_reg_for(HbcVersion::V96, frame_size)
}

/// Compute the Legacy HBC (`v84`–`v96`) caller frame register holding outgoing call argument
/// `arg_index_including_this` (`0` = `this`, `1` = `arg0`, `2` = `arg1`, ...).
#[must_use]
#[inline]
pub const fn call_arg_reg(frame_size: u32, arg_index_including_this: u32) -> Option<Reg> {
    call_arg_reg_for(HbcVersion::V96, frame_size, arg_index_including_this)
}

impl HbcOp {
    /// Visit every explicit [`Reg`] operand read by `self` (in canonical operand order).
    ///
    /// Note: Outgoing frame-tail argument registers read implicitly by `Call`, `Construct`,
    /// `CallWithNewTarget`, `CallDirect`, and `CallBuiltin` depend on `FunctionHeader.frameSize`
    /// and [`HbcVersion`]; use [`Self::for_each_reg_read_with_frame_for`] when `frame_size` is known.
    pub fn for_each_reg_read(&self, mut f: impl FnMut(Reg)) {
        match *self {
            Self::Unreachable
            | Self::NewObjectWithBuffer { .. }
            | Self::NewObjectWithBufferV98 { .. }
            | Self::NewObject { .. }
            | Self::NewArrayWithBuffer { .. }
            | Self::NewArray { .. }
            | Self::NewFastArray { .. }
            | Self::GetEnvironment { .. }
            | Self::GetParentEnvironment { .. }
            | Self::GetGlobalObject { .. }
            | Self::GetNewTarget { .. }
            | Self::CreateEnvironment { .. }
            | Self::CreateFunctionEnvironment { .. }
            | Self::CreateTopLevelEnvironment { .. }
            | Self::CreatePrivateName { .. }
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
            | Self::NewObjectWithBufferAndParent { parent: r, .. }
            | Self::NewTypedObjectWithBuffer { parent: r, .. }
            | Self::CacheNewObject { constructor: r, .. }
            | Self::FastArrayLength { array: r, .. }
            | Self::Mov { src: r, .. }
            | Self::Negate { src: r, .. }
            | Self::Not { src: r, .. }
            | Self::BitNot { src: r, .. }
            | Self::TypeOf { src: r, .. }
            | Self::TypeOfIs { src: r, .. }
            | Self::Inc { src: r, .. }
            | Self::Dec { src: r, .. }
            | Self::GetEnvironmentV98 { env: r, .. }
            | Self::GetClosureEnvironment { closure: r, .. }
            | Self::LoadParentNoTraps { obj: r, .. }
            | Self::TypedLoadParent { obj: r, .. }
            | Self::LoadFromEnvironment { env: r, .. }
            | Self::CreateInnerEnvironment { parent: r, .. }
            | Self::CreateEnvironmentV98 { parent_env: r, .. }
            | Self::GetById { obj: r, .. }
            | Self::TryGetById { obj: r, .. }
            | Self::GetOwnBySlotIdx { obj: r, .. }
            | Self::GetByIndex { obj: r, .. }
            | Self::DelById { obj: r, .. }
            | Self::GetPNameList { obj: r, .. }
            | Self::Call { callee: r, .. }
            | Self::Construct { callee: r, .. }
            | Self::CallRequire { callee: r, .. }
            | Self::Ret { value: r }
            | Self::DirectEval { eval_text: r, .. }
            | Self::Throw { value: r }
            | Self::ThrowIfEmpty { src: r, .. }
            | Self::ThrowIfUndefined { src: r, .. }
            | Self::ThrowIfThisInitialized { checked_this: r }
            | Self::CreateBaseClass { env: r, .. }
            | Self::CreateClosure { env: r, .. }
            | Self::CreateGeneratorClosure { env: r, .. }
            | Self::CreateAsyncClosure { env: r, .. }
            | Self::CreateThisForNew { closure: r, .. }
            | Self::CoerceThisNS { src: r, .. }
            | Self::ToNumber { src: r, .. }
            | Self::ToNumeric { src: r, .. }
            | Self::ToInt32 { src: r, .. }
            | Self::ToUint32 { src: r, .. }
            | Self::ToPropertyKey { src: r, .. }
            | Self::AddEmptyString { src: r, .. }
            | Self::GetArgumentsLength { lazy_reg: r, .. }
            | Self::ReifyArguments { lazy_reg: r }
            | Self::ReifyArgumentsStrict { lazy_reg: r }
            | Self::ReifyArgumentsLoose { lazy_reg: r }
            | Self::SwitchImm { val: r, .. }
            | Self::UIntSwitchImm { val: r, .. }
            | Self::StringSwitchImm { val: r, .. }
            | Self::CreateGenerator { env: r, .. }
            | Self::IteratorBegin {
                source_or_next: r, ..
            }
            | Self::IteratorClose { iter_or_idx: r, .. }
            | Self::JmpTrue { cond: r, .. }
            | Self::JmpFalse { cond: r, .. }
            | Self::JmpUndefined { cond: r, .. }
            | Self::JmpTypeOfIs { cond: r, .. }
            | Self::JmpBuiltinIs { cond: r, .. }
            | Self::JmpBuiltinIsNot { cond: r, .. } => f(r),

            Self::FastArrayLoad {
                array: a, index: b, ..
            }
            | Self::FastArrayPush {
                array: a, value: b, ..
            }
            | Self::FastArrayAppend {
                dst_array: a,
                src_array: b,
            }
            | Self::Eq { lhs: a, rhs: b, .. }
            | Self::StrictEq { lhs: a, rhs: b, .. }
            | Self::Neq { lhs: a, rhs: b, .. }
            | Self::StrictNeq { lhs: a, rhs: b, .. }
            | Self::Less { lhs: a, rhs: b, .. }
            | Self::LessEq { lhs: a, rhs: b, .. }
            | Self::Greater { lhs: a, rhs: b, .. }
            | Self::GreaterEq { lhs: a, rhs: b, .. }
            | Self::Add { lhs: a, rhs: b, .. }
            | Self::AddN { lhs: a, rhs: b, .. }
            | Self::AddS { lhs: a, rhs: b, .. }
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
            | Self::PrivateIsIn { sym: a, obj: b, .. }
            | Self::StoreToEnvironment {
                env: a, value: b, ..
            }
            | Self::StoreNPToEnvironment {
                env: a, value: b, ..
            }
            | Self::GetByIdWithReceiver {
                obj: a,
                receiver: b,
                ..
            }
            | Self::PutById {
                obj: a, value: b, ..
            }
            | Self::PutByIdLoose {
                obj: a, value: b, ..
            }
            | Self::PutByIdStrict {
                obj: a, value: b, ..
            }
            | Self::TryPutById {
                obj: a, value: b, ..
            }
            | Self::TryPutByIdLoose {
                obj: a, value: b, ..
            }
            | Self::TryPutByIdStrict {
                obj: a, value: b, ..
            }
            | Self::PutOwnBySlotIdx {
                obj: a, value: b, ..
            }
            | Self::DefineOwnById {
                obj: a, value: b, ..
            }
            | Self::DefineOwnByIndex {
                obj: a, value: b, ..
            }
            | Self::DefineOwnInDenseArray {
                array: a, value: b, ..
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
            | Self::DelByValV98 { obj: a, key: b, .. }
            | Self::GetOwnPrivateBySym { obj: a, sym: b, .. }
            | Self::Call1 {
                callee: a, arg0: b, ..
            }
            | Self::CallWithNewTarget {
                callee: a,
                new_target: b,
                ..
            }
            | Self::CreateDerivedClass {
                env: a,
                super_class: b,
                ..
            }
            | Self::CreateThis {
                prototype: a,
                closure: b,
                ..
            }
            | Self::CreateThisForSuper {
                super_ctor: a,
                new_target: b,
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
            | Self::GetArgumentsPropByValLoose {
                index: a,
                lazy_reg: b,
                ..
            }
            | Self::GetArgumentsPropByValStrict {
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

            Self::FastArrayStore {
                array: a,
                index: b,
                value: c,
            }
            | Self::PutOwnByVal {
                obj: a,
                value: b,
                key: c,
                ..
            }
            | Self::DefineOwnByVal {
                obj: a,
                value: b,
                key: c,
                ..
            }
            | Self::GetByValWithReceiver {
                obj: a,
                key: b,
                receiver: c,
                ..
            }
            | Self::PutByVal {
                obj: a,
                key: b,
                value: c,
            }
            | Self::PutByValLoose {
                obj: a,
                key: b,
                value: c,
            }
            | Self::PutByValStrict {
                obj: a,
                key: b,
                value: c,
            }
            | Self::AddOwnPrivateBySym {
                obj: a,
                value: b,
                sym: c,
            }
            | Self::PutOwnPrivateBySym {
                obj: a,
                value: b,
                sym: c,
                ..
            }
            | Self::Call2 {
                callee: a,
                arg0: b,
                arg1: c,
                ..
            }
            | Self::CallWithNewTargetLong {
                callee: a,
                new_target: b,
                argc_reg: c,
                ..
            } => {
                f(a);
                f(b);
                f(c);
            }

            Self::PutByValWithReceiver {
                obj: a,
                key: b,
                value: c,
                receiver: d,
                ..
            }
            | Self::PutOwnGetterSetterByVal {
                obj: a,
                key: b,
                getter: c,
                setter: d,
                ..
            }
            | Self::DefineOwnGetterSetterByVal {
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
    /// registers read by `Call`, `Construct`, `CallWithNewTarget`, `CallDirect`, and `CallBuiltin`
    /// in `frame_size` under `version`'s `StackFrameLayout`.
    pub fn for_each_reg_read_with_frame_for(
        &self,
        version: HbcVersion,
        frame_size: u32,
        mut f: impl FnMut(Reg),
    ) {
        self.for_each_reg_read(&mut f);
        match *self {
            Self::Call { argc, .. } | Self::Construct { argc, .. } => {
                for k in 0..argc {
                    let Some(reg) = call_arg_reg_for(version, frame_size, k) else {
                        break;
                    };
                    f(reg);
                }
            }
            Self::CallWithNewTarget { argc, .. } | Self::CallDirect { argc, .. } => {
                for k in 0..u32::from(argc) {
                    let Some(reg) = call_arg_reg_for(version, frame_size, k) else {
                        break;
                    };
                    f(reg);
                }
            }
            Self::CallBuiltin { argc, .. } => {
                // `CallBuiltin` sets `thisArg` (`k = 0`) to `undefined` and reads `k = 1..argc`.
                for k in 1..argc {
                    let Some(reg) = call_arg_reg_for(version, frame_size, k) else {
                        break;
                    };
                    f(reg);
                }
            }
            _ => {}
        }
    }

    /// Visit every explicit [`Reg`] read by `self` **plus** all Legacy HBC (`v84`–`v96`)
    /// outgoing frame-tail argument registers in `frame_size`.
    #[inline]
    pub fn for_each_reg_read_with_frame(&self, frame_size: u32, f: impl FnMut(Reg)) {
        self.for_each_reg_read_with_frame_for(HbcVersion::V96, frame_size, f);
    }

    /// Visit every [`Reg`] operand written (defined or mutated in-place) by `self`.
    pub fn for_each_reg_write(&self, mut f: impl FnMut(Reg)) {
        match *self {
            Self::NewObjectWithBuffer { dst, .. }
            | Self::NewObjectWithBufferV98 { dst, .. }
            | Self::NewObjectWithBufferAndParent { dst, .. }
            | Self::NewTypedObjectWithBuffer { dst, .. }
            | Self::CacheNewObject { dst, .. }
            | Self::NewObject { dst }
            | Self::NewObjectWithParent { dst, .. }
            | Self::NewArrayWithBuffer { dst, .. }
            | Self::NewArray { dst, .. }
            | Self::NewFastArray { dst, .. }
            | Self::FastArrayLength { dst, .. }
            | Self::FastArrayLoad { dst, .. }
            | Self::Mov { dst, .. }
            | Self::Negate { dst, .. }
            | Self::Not { dst, .. }
            | Self::BitNot { dst, .. }
            | Self::TypeOf { dst, .. }
            | Self::TypeOfIs { dst, .. }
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
            | Self::AddS { dst, .. }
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
            | Self::PrivateIsIn { dst, .. }
            | Self::GetEnvironment { dst, .. }
            | Self::GetEnvironmentV98 { dst, .. }
            | Self::GetParentEnvironment { dst, .. }
            | Self::GetClosureEnvironment { dst, .. }
            | Self::LoadParentNoTraps { dst, .. }
            | Self::TypedLoadParent { dst, .. }
            | Self::LoadFromEnvironment { dst, .. }
            | Self::GetGlobalObject { dst }
            | Self::GetNewTarget { dst }
            | Self::CreateEnvironment { dst }
            | Self::CreateFunctionEnvironment { dst, .. }
            | Self::CreateTopLevelEnvironment { dst, .. }
            | Self::CreateEnvironmentV98 { dst, .. }
            | Self::CreateInnerEnvironment { dst, .. }
            | Self::GetById { dst, .. }
            | Self::GetByIdWithReceiver { dst, .. }
            | Self::TryGetById { dst, .. }
            | Self::GetOwnBySlotIdx { dst, .. }
            | Self::DelById { dst, .. }
            | Self::GetByVal { dst, .. }
            | Self::GetByIndex { dst, .. }
            | Self::GetByValWithReceiver { dst, .. }
            | Self::DelByVal { dst, .. }
            | Self::DelByValV98 { dst, .. }
            | Self::CreatePrivateName { dst, .. }
            | Self::GetOwnPrivateBySym { dst, .. }
            | Self::Call { dst, .. }
            | Self::Construct { dst, .. }
            | Self::Call1 { dst, .. }
            | Self::CallWithNewTarget { dst, .. }
            | Self::CallWithNewTargetLong { dst, .. }
            | Self::CallRequire { dst, .. }
            | Self::CallDirect { dst, .. }
            | Self::Call2 { dst, .. }
            | Self::Call3 { dst, .. }
            | Self::Call4 { dst, .. }
            | Self::CallBuiltin { dst, .. }
            | Self::GetBuiltinClosure { dst, .. }
            | Self::Catch { dst }
            | Self::DirectEval { dst, .. }
            | Self::ThrowIfEmpty { dst, .. }
            | Self::ThrowIfUndefined { dst, .. }
            | Self::CreateClosure { dst, .. }
            | Self::CreateGeneratorClosure { dst, .. }
            | Self::CreateAsyncClosure { dst, .. }
            | Self::CreateThis { dst, .. }
            | Self::CreateThisForNew { dst, .. }
            | Self::CreateThisForSuper { dst, .. }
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
            | Self::ToUint32 { dst, .. }
            | Self::ToPropertyKey { dst, .. }
            | Self::AddEmptyString { dst, .. }
            | Self::GetArgumentsLength { dst, .. }
            | Self::ReifyArguments { lazy_reg: dst }
            | Self::ReifyArgumentsStrict { lazy_reg: dst }
            | Self::ReifyArgumentsLoose { lazy_reg: dst }
            | Self::CreateRegExp { dst, .. }
            | Self::CreateGenerator { dst, .. } => f(dst),

            Self::CreateBaseClass {
                dst_closure: a,
                dst_home_obj: b,
                ..
            }
            | Self::CreateDerivedClass {
                dst_closure: a,
                dst_home_obj: b,
                ..
            }
            | Self::GetArgumentsPropByVal {
                dst: a,
                lazy_reg: b,
                ..
            }
            | Self::GetArgumentsPropByValLoose {
                dst: a,
                lazy_reg: b,
                ..
            }
            | Self::GetArgumentsPropByValStrict {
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::isa::FunctionId;

    #[test]
    fn huge_argc_call_and_call_builtin_terminate_immediately_within_frame() {
        let call = HbcOp::Call {
            dst: Reg(0),
            callee: Reg(1),
            argc: 0xFFFF_FFF0,
        };
        let call_builtin = HbcOp::CallBuiltin {
            dst: Reg(0),
            builtin_idx: 0,
            argc: 0xFFFF_FFF0,
        };
        let call_direct = HbcOp::CallDirect {
            dst: Reg(0),
            argc: u8::MAX,
            func_id: FunctionId(0),
        };

        // Legacy V96 (`this` = r_{16 - 7} = r9):
        let mut regs = Vec::new();
        call.for_each_reg_read_with_frame_for(HbcVersion::V96, 16, |r| regs.push(r));
        assert_eq!(
            regs,
            vec![
                Reg(1),
                Reg(9),
                Reg(8),
                Reg(7),
                Reg(6),
                Reg(5),
                Reg(4),
                Reg(3),
                Reg(2),
                Reg(1),
                Reg(0),
            ]
        );
        assert!(regs.iter().all(|r| r.0 < 16));

        regs.clear();
        call_builtin.for_each_reg_read_with_frame_for(HbcVersion::V96, 16, |r| regs.push(r));
        assert_eq!(
            regs,
            vec![
                Reg(8),
                Reg(7),
                Reg(6),
                Reg(5),
                Reg(4),
                Reg(3),
                Reg(2),
                Reg(1),
                Reg(0),
            ]
        );
        assert!(regs.len() < 10 && regs.iter().all(|r| r.0 < 16));

        // Hermes V1 V98 (`this` = r_{16 - 8} = r8):
        regs.clear();
        call.for_each_reg_read_with_frame_for(HbcVersion::V98, 16, |r| regs.push(r));
        assert_eq!(
            regs,
            vec![
                Reg(1),
                Reg(8),
                Reg(7),
                Reg(6),
                Reg(5),
                Reg(4),
                Reg(3),
                Reg(2),
                Reg(1),
                Reg(0),
            ]
        );
        assert!(regs.iter().all(|r| r.0 < 16));

        // `frame_size = 0` (no outgoing frame-tail slots exist; only explicit regs are visited):
        regs.clear();
        call.for_each_reg_read_with_frame_for(HbcVersion::V96, 0, |r| regs.push(r));
        assert_eq!(regs, vec![Reg(1)]);

        regs.clear();
        call_builtin.for_each_reg_read_with_frame_for(HbcVersion::V96, 0, |r| regs.push(r));
        assert!(regs.is_empty());

        regs.clear();
        call_direct.for_each_reg_read_with_frame_for(HbcVersion::V96, 0, |r| regs.push(r));
        assert!(regs.is_empty());
    }
}
