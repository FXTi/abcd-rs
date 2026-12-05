//! Two-pass Meta Hermes bytecode decoder (`v84`–`v99`) resolving jumps and switch tables.

use super::error::IsaError;
use super::generated::{HbcVersion, RawMnemonic};
use super::op::{BigIntId, DecodedInst, FunctionId, HbcOp, Label, RegExpId, ShapeId, StringId};
use super::switch::{
    CodeSlice, MAX_FUNC_SWITCH_CASES, decode_string_switch_raw_targets, decode_switch_raw_targets,
};
use super::unlinked::decode_one_unlinked;

#[derive(Clone, Copy)]
enum PendingSwitchKind {
    Dense {
        is_v98_uint: bool,
        table_offset: u32,
        min: u32,
        max: u32,
    },
    String {
        table_offset: u32,
        num_cases: u32,
    },
}

#[derive(Clone, Copy)]
struct PendingSwitch {
    inst_idx: usize,
    byte_offset: u32,
    default_rel: i32,
    kind: PendingSwitchKind,
}

/// Decode a Hermes function [`CodeSlice`] for `version` into width-erased [`DecodedInst`]s
/// with all `Addr8`, `Addr32`, and 4-byte-aligned `SwitchImm` / `UIntSwitchImm` / `StringSwitchImm`
/// jump targets resolved to [`Label`]s.
pub fn decode(version: HbcVersion, slice: CodeSlice<'_>) -> Result<Vec<DecodedInst>, IsaError> {
    if slice.code.is_empty() {
        return Ok(Vec::new());
    }

    let mut out: Vec<DecodedInst> = Vec::with_capacity(slice.code.len() / 3);
    let mut pending_jumps: Vec<(usize, u32, i32)> = Vec::new();
    let mut pending_switches: Vec<PendingSwitch> = Vec::new();
    let mut offset = 0usize;

    macro_rules! dst_only {
        ($v:ident, $o:expr) => {
            HbcOp::$v {
                dst: $o[0].as_reg(),
            }
        };
    }
    macro_rules! un_reg {
        ($v:ident, $o:expr) => {
            HbcOp::$v {
                dst: $o[0].as_reg(),
                src: $o[1].as_reg(),
            }
        };
    }
    macro_rules! bin_reg {
        ($v:ident, $o:expr) => {
            HbcOp::$v {
                dst: $o[0].as_reg(),
                lhs: $o[1].as_reg(),
                rhs: $o[2].as_reg(),
            }
        };
    }
    macro_rules! closure_op {
        ($v:ident, $o:expr) => {
            HbcOp::$v {
                dst: $o[0].as_reg(),
                env: $o[1].as_reg(),
                func_id: FunctionId($o[2].as_u32()),
            }
        };
    }
    macro_rules! prop_ic {
        ($v:ident, $f0:ident, $f1:ident, $o:expr) => {
            HbcOp::$v {
                $f0: $o[0].as_reg(),
                $f1: $o[1].as_reg(),
                cache_idx: $o[2].as_u32() as u8,
                name_id: StringId($o[3].as_u32()),
            }
        };
    }
    macro_rules! jmp1 {
        ($v:ident, $idx:expr, $off:expr, $o:expr) => {{
            pending_jumps.push(($idx, $off, $o[0].as_addr()));
            HbcOp::$v { target: Label(0) }
        }};
    }
    macro_rules! jmp_cond1 {
        ($v:ident, $idx:expr, $off:expr, $o:expr) => {{
            pending_jumps.push(($idx, $off, $o[0].as_addr()));
            HbcOp::$v {
                target: Label(0),
                cond: $o[1].as_reg(),
            }
        }};
    }
    macro_rules! jmp_cond2 {
        ($v:ident, $idx:expr, $off:expr, $o:expr) => {{
            pending_jumps.push(($idx, $off, $o[0].as_addr()));
            HbcOp::$v {
                target: Label(0),
                lhs: $o[1].as_reg(),
                rhs: $o[2].as_reg(),
            }
        }};
    }

    while offset < slice.code.len() {
        let raw = decode_one_unlinked(version, slice.code, offset)?;
        let inst_idx = out.len();
        let o = &raw.operands;

        let op = match raw.raw_mnemonic {
            RawMnemonic::Unreachable => HbcOp::Unreachable,
            RawMnemonic::NewObjectWithBuffer | RawMnemonic::NewObjectWithBufferLong => {
                if version.is_v1() {
                    HbcOp::NewObjectWithBufferV98 {
                        dst: o[0].as_reg(),
                        shape_id: ShapeId(o[1].as_u32()),
                        val_buf_idx: o[2].as_u32(),
                    }
                } else {
                    HbcOp::NewObjectWithBuffer {
                        dst: o[0].as_reg(),
                        size_hint: o[1].as_u32() as u16,
                        static_elements: o[2].as_u32() as u16,
                        key_buf_idx: o[3].as_u32(),
                        val_buf_idx: o[4].as_u32(),
                    }
                }
            }
            RawMnemonic::NewObjectWithBufferAndParent => HbcOp::NewObjectWithBufferAndParent {
                dst: o[0].as_reg(),
                parent: o[1].as_reg(),
                shape_id: ShapeId(o[2].as_u32()),
                val_buf_idx: o[3].as_u32(),
            },
            RawMnemonic::NewTypedObjectWithBuffer => HbcOp::NewTypedObjectWithBuffer {
                dst: o[0].as_reg(),
                parent: o[1].as_reg(),
                shape_id: ShapeId(o[2].as_u32()),
                val_buf_idx: o[3].as_u32(),
                non_enumerable: o[4].as_u32() as u8,
            },
            RawMnemonic::CacheNewObject => HbcOp::CacheNewObject {
                dst: o[0].as_reg(),
                constructor: o[1].as_reg(),
                keys_shape_id: ShapeId(o[2].as_u32()),
                cache_idx: o[3].as_u32() as u8,
            },
            RawMnemonic::NewObject => dst_only!(NewObject, o),
            RawMnemonic::NewObjectWithParent => HbcOp::NewObjectWithParent {
                dst: o[0].as_reg(),
                parent: o[1].as_reg(),
            },
            RawMnemonic::NewArrayWithBuffer | RawMnemonic::NewArrayWithBufferLong => {
                HbcOp::NewArrayWithBuffer {
                    dst: o[0].as_reg(),
                    size_hint: o[1].as_u32() as u16,
                    static_elements: o[2].as_u32() as u16,
                    array_buf_idx: o[3].as_u32(),
                }
            }
            RawMnemonic::NewArray => HbcOp::NewArray {
                dst: o[0].as_reg(),
                size: o[1].as_u32() as u16,
            },
            RawMnemonic::NewFastArray => HbcOp::NewFastArray {
                dst: o[0].as_reg(),
                size: o[1].as_u32() as u16,
            },
            RawMnemonic::FastArrayLength => HbcOp::FastArrayLength {
                dst: o[0].as_reg(),
                array: o[1].as_reg(),
            },
            RawMnemonic::FastArrayLoad => HbcOp::FastArrayLoad {
                dst: o[0].as_reg(),
                array: o[1].as_reg(),
                index: o[2].as_reg(),
            },
            RawMnemonic::FastArrayStore => HbcOp::FastArrayStore {
                array: o[0].as_reg(),
                index: o[1].as_reg(),
                value: o[2].as_reg(),
            },
            RawMnemonic::FastArrayPush => HbcOp::FastArrayPush {
                array: o[0].as_reg(),
                value: o[1].as_reg(),
            },
            RawMnemonic::FastArrayAppend => HbcOp::FastArrayAppend {
                dst_array: o[0].as_reg(),
                src_array: o[1].as_reg(),
            },
            RawMnemonic::Mov | RawMnemonic::MovLong => un_reg!(Mov, o),
            RawMnemonic::Negate => un_reg!(Negate, o),
            RawMnemonic::Not => un_reg!(Not, o),
            RawMnemonic::BitNot => un_reg!(BitNot, o),
            RawMnemonic::TypeOf => un_reg!(TypeOf, o),
            RawMnemonic::TypeOfIs => HbcOp::TypeOfIs {
                dst: o[0].as_reg(),
                src: o[1].as_reg(),
                types_mask: o[2].as_u32() as u16,
            },
            RawMnemonic::Eq => bin_reg!(Eq, o),
            RawMnemonic::StrictEq => bin_reg!(StrictEq, o),
            RawMnemonic::Neq => bin_reg!(Neq, o),
            RawMnemonic::StrictNeq => bin_reg!(StrictNeq, o),
            RawMnemonic::Less => bin_reg!(Less, o),
            RawMnemonic::LessEq => bin_reg!(LessEq, o),
            RawMnemonic::Greater => bin_reg!(Greater, o),
            RawMnemonic::GreaterEq => bin_reg!(GreaterEq, o),
            RawMnemonic::Add => bin_reg!(Add, o),
            RawMnemonic::AddN => bin_reg!(AddN, o),
            RawMnemonic::AddS => bin_reg!(AddS, o),
            RawMnemonic::Mul => bin_reg!(Mul, o),
            RawMnemonic::MulN => bin_reg!(MulN, o),
            RawMnemonic::Div => bin_reg!(Div, o),
            RawMnemonic::DivN => bin_reg!(DivN, o),
            RawMnemonic::Mod => bin_reg!(Mod, o),
            RawMnemonic::Sub => bin_reg!(Sub, o),
            RawMnemonic::SubN => bin_reg!(SubN, o),
            RawMnemonic::LShift => bin_reg!(LShift, o),
            RawMnemonic::RShift => bin_reg!(RShift, o),
            RawMnemonic::URshift => bin_reg!(URshift, o),
            RawMnemonic::BitAnd => bin_reg!(BitAnd, o),
            RawMnemonic::BitXor => bin_reg!(BitXor, o),
            RawMnemonic::BitOr => bin_reg!(BitOr, o),
            RawMnemonic::Inc => un_reg!(Inc, o),
            RawMnemonic::Dec => un_reg!(Dec, o),
            RawMnemonic::InstanceOf => bin_reg!(InstanceOf, o),
            RawMnemonic::IsIn => bin_reg!(IsIn, o),
            RawMnemonic::PrivateIsIn => HbcOp::PrivateIsIn {
                dst: o[0].as_reg(),
                sym: o[1].as_reg(),
                obj: o[2].as_reg(),
                // `BytecodeList.def` types `op4` as `Reg8`, while `Interpreter.cpp` reads it as a `u8` cache index!
                cache_idx: o[3].as_reg().0 as u8,
            },
            RawMnemonic::GetParentEnvironment => HbcOp::GetParentEnvironment {
                dst: o[0].as_reg(),
                level: o[1].as_u32() as u8,
            },
            RawMnemonic::GetEnvironment => {
                if version.is_v1() {
                    HbcOp::GetEnvironmentV98 {
                        dst: o[0].as_reg(),
                        env: o[1].as_reg(),
                        level: o[2].as_u32() as u8,
                    }
                } else {
                    HbcOp::GetEnvironment {
                        dst: o[0].as_reg(),
                        depth: o[1].as_u32() as u8,
                    }
                }
            }
            RawMnemonic::GetClosureEnvironment => HbcOp::GetClosureEnvironment {
                dst: o[0].as_reg(),
                closure: o[1].as_reg(),
            },
            RawMnemonic::StoreToEnvironment | RawMnemonic::StoreToEnvironmentL => {
                HbcOp::StoreToEnvironment {
                    env: o[0].as_reg(),
                    slot: o[1].as_u32() as u16,
                    value: o[2].as_reg(),
                }
            }
            RawMnemonic::StoreNPToEnvironment | RawMnemonic::StoreNPToEnvironmentL => {
                HbcOp::StoreNPToEnvironment {
                    env: o[0].as_reg(),
                    slot: o[1].as_u32() as u16,
                    value: o[2].as_reg(),
                }
            }
            RawMnemonic::LoadFromEnvironment | RawMnemonic::LoadFromEnvironmentL => {
                HbcOp::LoadFromEnvironment {
                    dst: o[0].as_reg(),
                    env: o[1].as_reg(),
                    slot: o[2].as_u32() as u16,
                }
            }
            RawMnemonic::GetGlobalObject => dst_only!(GetGlobalObject, o),
            RawMnemonic::GetNewTarget => dst_only!(GetNewTarget, o),
            RawMnemonic::LoadParentNoTraps => HbcOp::LoadParentNoTraps {
                dst: o[0].as_reg(),
                obj: o[1].as_reg(),
            },
            RawMnemonic::TypedLoadParent => HbcOp::TypedLoadParent {
                dst: o[0].as_reg(),
                obj: o[1].as_reg(),
            },
            RawMnemonic::CreateFunctionEnvironment => HbcOp::CreateFunctionEnvironment {
                dst: o[0].as_reg(),
                size: o[1].as_u32() as u8,
            },
            RawMnemonic::CreateTopLevelEnvironment => HbcOp::CreateTopLevelEnvironment {
                dst: o[0].as_reg(),
                size: o[1].as_u32(),
            },
            RawMnemonic::CreateEnvironment => {
                if version.is_v1() {
                    HbcOp::CreateEnvironmentV98 {
                        dst: o[0].as_reg(),
                        parent_env: o[1].as_reg(),
                        size: o[2].as_u32(),
                    }
                } else {
                    dst_only!(CreateEnvironment, o)
                }
            }
            RawMnemonic::CreateInnerEnvironment => HbcOp::CreateInnerEnvironment {
                dst: o[0].as_reg(),
                parent: o[1].as_reg(),
                size: o[2].as_u32(),
            },
            RawMnemonic::DeclareGlobalVar => HbcOp::DeclareGlobalVar {
                name_id: StringId(o[0].as_u32()),
            },
            RawMnemonic::ThrowIfHasRestrictedGlobalProperty => {
                HbcOp::ThrowIfHasRestrictedGlobalProperty {
                    name_id: StringId(o[0].as_u32()),
                }
            }
            RawMnemonic::GetByIdShort | RawMnemonic::GetById | RawMnemonic::GetByIdLong => {
                prop_ic!(GetById, dst, obj, o)
            }
            RawMnemonic::GetByIdWithReceiverLong => HbcOp::GetByIdWithReceiver {
                dst: o[0].as_reg(),
                obj: o[1].as_reg(),
                cache_idx: o[2].as_u32() as u8,
                receiver: o[3].as_reg(),
                name_id: StringId(o[4].as_u32()),
            },
            RawMnemonic::TryGetById | RawMnemonic::TryGetByIdLong => {
                prop_ic!(TryGetById, dst, obj, o)
            }
            RawMnemonic::PutById | RawMnemonic::PutByIdLong => prop_ic!(PutById, obj, value, o),
            RawMnemonic::PutByIdLoose | RawMnemonic::PutByIdLooseLong => {
                prop_ic!(PutByIdLoose, obj, value, o)
            }
            RawMnemonic::PutByIdStrict | RawMnemonic::PutByIdStrictLong => {
                prop_ic!(PutByIdStrict, obj, value, o)
            }
            RawMnemonic::TryPutById | RawMnemonic::TryPutByIdLong => {
                prop_ic!(TryPutById, obj, value, o)
            }
            RawMnemonic::TryPutByIdLoose | RawMnemonic::TryPutByIdLooseLong => {
                prop_ic!(TryPutByIdLoose, obj, value, o)
            }
            RawMnemonic::TryPutByIdStrict | RawMnemonic::TryPutByIdStrictLong => {
                prop_ic!(TryPutByIdStrict, obj, value, o)
            }
            RawMnemonic::PutOwnBySlotIdx | RawMnemonic::PutOwnBySlotIdxLong => {
                HbcOp::PutOwnBySlotIdx {
                    obj: o[0].as_reg(),
                    value: o[1].as_reg(),
                    slot_idx: o[2].as_u32(),
                }
            }
            RawMnemonic::GetOwnBySlotIdx | RawMnemonic::GetOwnBySlotIdxLong => {
                HbcOp::GetOwnBySlotIdx {
                    dst: o[0].as_reg(),
                    obj: o[1].as_reg(),
                    slot_idx: o[2].as_u32(),
                }
            }
            RawMnemonic::DefineOwnById | RawMnemonic::DefineOwnByIdLong => {
                prop_ic!(DefineOwnById, obj, value, o)
            }
            RawMnemonic::DefineOwnByIndex | RawMnemonic::DefineOwnByIndexL => {
                HbcOp::DefineOwnByIndex {
                    obj: o[0].as_reg(),
                    value: o[1].as_reg(),
                    index: o[2].as_u32(),
                }
            }
            RawMnemonic::DefineOwnInDenseArray | RawMnemonic::DefineOwnInDenseArrayL => {
                HbcOp::DefineOwnInDenseArray {
                    array: o[0].as_reg(),
                    value: o[1].as_reg(),
                    index: o[2].as_u32() as u16,
                }
            }
            RawMnemonic::DefineOwnByVal => HbcOp::DefineOwnByVal {
                obj: o[0].as_reg(),
                value: o[1].as_reg(),
                key: o[2].as_reg(),
                enumerable: o[3].as_u32() as u8,
            },
            RawMnemonic::PutNewOwnByIdShort
            | RawMnemonic::PutNewOwnById
            | RawMnemonic::PutNewOwnByIdLong => HbcOp::PutNewOwnById {
                obj: o[0].as_reg(),
                value: o[1].as_reg(),
                name_id: StringId(o[2].as_u32()),
            },
            RawMnemonic::PutNewOwnNEById | RawMnemonic::PutNewOwnNEByIdLong => {
                HbcOp::PutNewOwnNEById {
                    obj: o[0].as_reg(),
                    value: o[1].as_reg(),
                    name_id: StringId(o[2].as_u32()),
                }
            }
            RawMnemonic::PutOwnByIndex | RawMnemonic::PutOwnByIndexL => HbcOp::PutOwnByIndex {
                obj: o[0].as_reg(),
                value: o[1].as_reg(),
                index: o[2].as_u32(),
            },
            RawMnemonic::PutOwnByVal => HbcOp::PutOwnByVal {
                obj: o[0].as_reg(),
                value: o[1].as_reg(),
                key: o[2].as_reg(),
                is_enumerable: o[3].as_u32() != 0,
            },
            RawMnemonic::DelById | RawMnemonic::DelByIdLong => HbcOp::DelById {
                dst: o[0].as_reg(),
                obj: o[1].as_reg(),
                name_id: StringId(o[2].as_u32()),
            },
            RawMnemonic::GetByVal => HbcOp::GetByVal {
                dst: o[0].as_reg(),
                obj: o[1].as_reg(),
                key: o[2].as_reg(),
            },
            RawMnemonic::GetByIndex => HbcOp::GetByIndex {
                dst: o[0].as_reg(),
                obj: o[1].as_reg(),
                index: o[2].as_u32() as u8,
            },
            RawMnemonic::GetByValWithReceiver => HbcOp::GetByValWithReceiver {
                dst: o[0].as_reg(),
                obj: o[1].as_reg(),
                key: o[2].as_reg(),
                receiver: o[3].as_reg(),
            },
            RawMnemonic::PutByVal => HbcOp::PutByVal {
                obj: o[0].as_reg(),
                key: o[1].as_reg(),
                value: o[2].as_reg(),
            },
            RawMnemonic::PutByValLoose => HbcOp::PutByValLoose {
                obj: o[0].as_reg(),
                key: o[1].as_reg(),
                value: o[2].as_reg(),
            },
            RawMnemonic::PutByValStrict => HbcOp::PutByValStrict {
                obj: o[0].as_reg(),
                key: o[1].as_reg(),
                value: o[2].as_reg(),
            },
            RawMnemonic::PutByValWithReceiver => HbcOp::PutByValWithReceiver {
                obj: o[0].as_reg(),
                key: o[1].as_reg(),
                value: o[2].as_reg(),
                receiver: o[3].as_reg(),
                is_strict: o[4].as_u32() as u8,
            },
            RawMnemonic::DelByVal => {
                if version.is_v1() {
                    HbcOp::DelByValV98 {
                        dst: o[0].as_reg(),
                        obj: o[1].as_reg(),
                        key: o[2].as_reg(),
                        is_strict: o[3].as_u32() as u8,
                    }
                } else {
                    HbcOp::DelByVal {
                        dst: o[0].as_reg(),
                        obj: o[1].as_reg(),
                        key: o[2].as_reg(),
                    }
                }
            }
            RawMnemonic::AddOwnPrivateBySym => HbcOp::AddOwnPrivateBySym {
                obj: o[0].as_reg(),
                value: o[1].as_reg(),
                sym: o[2].as_reg(),
            },
            RawMnemonic::GetOwnPrivateBySym => HbcOp::GetOwnPrivateBySym {
                dst: o[0].as_reg(),
                obj: o[1].as_reg(),
                cache_idx: o[2].as_u32() as u8,
                sym: o[3].as_reg(),
            },
            RawMnemonic::PutOwnPrivateBySym => HbcOp::PutOwnPrivateBySym {
                obj: o[0].as_reg(),
                value: o[1].as_reg(),
                cache_idx: o[2].as_u32() as u8,
                sym: o[3].as_reg(),
            },
            RawMnemonic::PutOwnGetterSetterByVal => HbcOp::PutOwnGetterSetterByVal {
                obj: o[0].as_reg(),
                key: o[1].as_reg(),
                getter: o[2].as_reg(),
                setter: o[3].as_reg(),
                is_enumerable: o[4].as_u32() != 0,
            },
            RawMnemonic::DefineOwnGetterSetterByVal => HbcOp::DefineOwnGetterSetterByVal {
                obj: o[0].as_reg(),
                key: o[1].as_reg(),
                getter: o[2].as_reg(),
                setter: o[3].as_reg(),
                enumerable: o[4].as_u32() as u8,
            },
            RawMnemonic::GetPNameList => HbcOp::GetPNameList {
                prop_list: o[0].as_reg(),
                obj: o[1].as_reg(),
                iter_idx: o[2].as_reg(),
                list_size: o[3].as_reg(),
            },
            RawMnemonic::GetNextPName => HbcOp::GetNextPName {
                dst: o[0].as_reg(),
                prop_list: o[1].as_reg(),
                obj: o[2].as_reg(),
                iter_idx: o[3].as_reg(),
                list_size: o[4].as_reg(),
            },
            RawMnemonic::Call | RawMnemonic::CallLong => HbcOp::Call {
                dst: o[0].as_reg(),
                callee: o[1].as_reg(),
                argc: o[2].as_u32(),
            },
            RawMnemonic::Construct | RawMnemonic::ConstructLong => HbcOp::Construct {
                dst: o[0].as_reg(),
                callee: o[1].as_reg(),
                argc: o[2].as_u32(),
            },
            RawMnemonic::Call1 => HbcOp::Call1 {
                dst: o[0].as_reg(),
                callee: o[1].as_reg(),
                arg0: o[2].as_reg(),
            },
            RawMnemonic::CallWithNewTarget => HbcOp::CallWithNewTarget {
                dst: o[0].as_reg(),
                callee: o[1].as_reg(),
                new_target: o[2].as_reg(),
                argc: o[3].as_u32() as u8,
            },
            RawMnemonic::CallWithNewTargetLong => HbcOp::CallWithNewTargetLong {
                dst: o[0].as_reg(),
                callee: o[1].as_reg(),
                new_target: o[2].as_reg(),
                argc_reg: o[3].as_reg(),
            },
            RawMnemonic::CallRequire => HbcOp::CallRequire {
                dst: o[0].as_reg(),
                callee: o[1].as_reg(),
                mod_idx: o[2].as_u32(),
            },
            RawMnemonic::CallDirect | RawMnemonic::CallDirectLongIndex => HbcOp::CallDirect {
                dst: o[0].as_reg(),
                argc: o[1].as_u32() as u8,
                func_id: FunctionId(o[2].as_u32()),
            },
            RawMnemonic::Call2 => HbcOp::Call2 {
                dst: o[0].as_reg(),
                callee: o[1].as_reg(),
                arg0: o[2].as_reg(),
                arg1: o[3].as_reg(),
            },
            RawMnemonic::Call3 => HbcOp::Call3 {
                dst: o[0].as_reg(),
                callee: o[1].as_reg(),
                arg0: o[2].as_reg(),
                arg1: o[3].as_reg(),
                arg2: o[4].as_reg(),
            },
            RawMnemonic::Call4 => HbcOp::Call4 {
                dst: o[0].as_reg(),
                callee: o[1].as_reg(),
                arg0: o[2].as_reg(),
                arg1: o[3].as_reg(),
                arg2: o[4].as_reg(),
                arg3: o[5].as_reg(),
            },
            RawMnemonic::CallBuiltin | RawMnemonic::CallBuiltinLong => HbcOp::CallBuiltin {
                dst: o[0].as_reg(),
                builtin_idx: o[1].as_u32() as u8,
                argc: o[2].as_u32(),
            },
            RawMnemonic::GetBuiltinClosure => HbcOp::GetBuiltinClosure {
                dst: o[0].as_reg(),
                builtin_idx: o[1].as_u32() as u8,
            },
            RawMnemonic::Ret => HbcOp::Ret {
                value: o[0].as_reg(),
            },
            RawMnemonic::Catch => dst_only!(Catch, o),
            RawMnemonic::DirectEval => HbcOp::DirectEval {
                dst: o[0].as_reg(),
                eval_text: o[1].as_reg(),
                is_strict: (raw.operand_count >= 3).then(|| o[2].as_u32() != 0),
            },
            RawMnemonic::Throw => HbcOp::Throw {
                value: o[0].as_reg(),
            },
            RawMnemonic::ThrowIfEmpty => un_reg!(ThrowIfEmpty, o),
            RawMnemonic::ThrowIfUndefined => un_reg!(ThrowIfUndefined, o),
            RawMnemonic::ThrowIfThisInitialized => HbcOp::ThrowIfThisInitialized {
                checked_this: o[0].as_reg(),
            },
            RawMnemonic::Debugger => HbcOp::Debugger,
            RawMnemonic::AsyncBreakCheck => HbcOp::AsyncBreakCheck,
            RawMnemonic::ProfilePoint => HbcOp::ProfilePoint {
                point_idx: o[0].as_u32() as u16,
            },
            RawMnemonic::CreateBaseClass | RawMnemonic::CreateBaseClassLongIndex => {
                HbcOp::CreateBaseClass {
                    dst_closure: o[0].as_reg(),
                    dst_home_obj: o[1].as_reg(),
                    env: o[2].as_reg(),
                    func_id: FunctionId(o[3].as_u32()),
                }
            }
            RawMnemonic::CreateDerivedClass | RawMnemonic::CreateDerivedClassLongIndex => {
                HbcOp::CreateDerivedClass {
                    dst_closure: o[0].as_reg(),
                    dst_home_obj: o[1].as_reg(),
                    env: o[2].as_reg(),
                    super_class: o[3].as_reg(),
                    func_id: FunctionId(o[4].as_u32()),
                }
            }
            RawMnemonic::CreateClosure | RawMnemonic::CreateClosureLongIndex => {
                closure_op!(CreateClosure, o)
            }
            RawMnemonic::CreateGeneratorClosure | RawMnemonic::CreateGeneratorClosureLongIndex => {
                closure_op!(CreateGeneratorClosure, o)
            }
            RawMnemonic::CreateAsyncClosure | RawMnemonic::CreateAsyncClosureLongIndex => {
                closure_op!(CreateAsyncClosure, o)
            }
            RawMnemonic::CreateThis => HbcOp::CreateThis {
                dst: o[0].as_reg(),
                prototype: o[1].as_reg(),
                closure: o[2].as_reg(),
            },
            RawMnemonic::CreateThisForNew => HbcOp::CreateThisForNew {
                dst: o[0].as_reg(),
                closure: o[1].as_reg(),
                cache_idx: o[2].as_u32() as u8,
            },
            RawMnemonic::CreateThisForSuper => HbcOp::CreateThisForSuper {
                dst: o[0].as_reg(),
                super_ctor: o[1].as_reg(),
                new_target: o[2].as_reg(),
                cache_idx: o[3].as_u32() as u8,
            },
            RawMnemonic::SelectObject => HbcOp::SelectObject {
                dst: o[0].as_reg(),
                this_obj: o[1].as_reg(),
                constructed: o[2].as_reg(),
            },
            RawMnemonic::LoadParam | RawMnemonic::LoadParamLong => HbcOp::LoadParam {
                dst: o[0].as_reg(),
                param_idx: o[1].as_u32(),
            },
            RawMnemonic::LoadConstUInt8 => HbcOp::LoadConstInt {
                dst: o[0].as_reg(),
                value: o[1].as_u32() as i32,
            },
            RawMnemonic::LoadConstInt => HbcOp::LoadConstInt {
                dst: o[0].as_reg(),
                value: o[1].as_imm32(),
            },
            RawMnemonic::LoadConstDouble => HbcOp::LoadConstDouble {
                dst: o[0].as_reg(),
                raw_bits: o[1].as_double_bits(),
            },
            RawMnemonic::LoadConstBigInt | RawMnemonic::LoadConstBigIntLongIndex => {
                HbcOp::LoadConstBigInt {
                    dst: o[0].as_reg(),
                    bigint_id: BigIntId(o[1].as_u32()),
                }
            }
            RawMnemonic::LoadConstString | RawMnemonic::LoadConstStringLongIndex => {
                HbcOp::LoadConstString {
                    dst: o[0].as_reg(),
                    str_id: StringId(o[1].as_u32()),
                }
            }
            RawMnemonic::LoadConstEmpty => dst_only!(LoadConstEmpty, o),
            RawMnemonic::LoadConstUndefined => dst_only!(LoadConstUndefined, o),
            RawMnemonic::LoadConstNull => dst_only!(LoadConstNull, o),
            RawMnemonic::LoadConstTrue => dst_only!(LoadConstTrue, o),
            RawMnemonic::LoadConstFalse => dst_only!(LoadConstFalse, o),
            RawMnemonic::LoadConstZero => dst_only!(LoadConstZero, o),
            RawMnemonic::CoerceThisNS => un_reg!(CoerceThisNS, o),
            RawMnemonic::LoadThisNS => dst_only!(LoadThisNS, o),
            RawMnemonic::ToNumber => un_reg!(ToNumber, o),
            RawMnemonic::ToNumeric => un_reg!(ToNumeric, o),
            RawMnemonic::ToInt32 => un_reg!(ToInt32, o),
            RawMnemonic::ToUint32 => un_reg!(ToUint32, o),
            RawMnemonic::ToPropertyKey => un_reg!(ToPropertyKey, o),
            RawMnemonic::AddEmptyString => un_reg!(AddEmptyString, o),
            RawMnemonic::CreatePrivateName => HbcOp::CreatePrivateName {
                dst: o[0].as_reg(),
                desc_id: StringId(o[1].as_u32()),
            },
            RawMnemonic::GetArgumentsPropByVal => HbcOp::GetArgumentsPropByVal {
                dst: o[0].as_reg(),
                index: o[1].as_reg(),
                lazy_reg: o[2].as_reg(),
            },
            RawMnemonic::GetArgumentsPropByValLoose => HbcOp::GetArgumentsPropByValLoose {
                dst: o[0].as_reg(),
                index: o[1].as_reg(),
                lazy_reg: o[2].as_reg(),
            },
            RawMnemonic::GetArgumentsPropByValStrict => HbcOp::GetArgumentsPropByValStrict {
                dst: o[0].as_reg(),
                index: o[1].as_reg(),
                lazy_reg: o[2].as_reg(),
            },
            RawMnemonic::GetArgumentsLength => HbcOp::GetArgumentsLength {
                dst: o[0].as_reg(),
                lazy_reg: o[1].as_reg(),
            },
            RawMnemonic::ReifyArguments => HbcOp::ReifyArguments {
                lazy_reg: o[0].as_reg(),
            },
            RawMnemonic::ReifyArgumentsStrict => HbcOp::ReifyArgumentsStrict {
                lazy_reg: o[0].as_reg(),
            },
            RawMnemonic::ReifyArgumentsLoose => HbcOp::ReifyArgumentsLoose {
                lazy_reg: o[0].as_reg(),
            },
            RawMnemonic::CreateRegExp => HbcOp::CreateRegExp {
                dst: o[0].as_reg(),
                pattern_id: StringId(o[1].as_u32()),
                flags_id: StringId(o[2].as_u32()),
                regexp_id: RegExpId(o[3].as_u32()),
            },
            RawMnemonic::SwitchImm => {
                let (table_offset, default_rel, min, max) =
                    (o[1].as_u32(), o[2].as_addr(), o[3].as_u32(), o[4].as_u32());
                pending_switches.push(PendingSwitch {
                    inst_idx,
                    byte_offset: raw.byte_offset,
                    default_rel,
                    kind: PendingSwitchKind::Dense {
                        is_v98_uint: false,
                        table_offset,
                        min,
                        max,
                    },
                });
                HbcOp::SwitchImm {
                    val: o[0].as_reg(),
                    table_offset,
                    default_target: Label(0),
                    min,
                    max,
                    cases: Vec::new(),
                }
            }
            RawMnemonic::UIntSwitchImm => {
                let (table_offset, default_rel, min, max) =
                    (o[1].as_u32(), o[2].as_addr(), o[3].as_u32(), o[4].as_u32());
                pending_switches.push(PendingSwitch {
                    inst_idx,
                    byte_offset: raw.byte_offset,
                    default_rel,
                    kind: PendingSwitchKind::Dense {
                        is_v98_uint: true,
                        table_offset,
                        min,
                        max,
                    },
                });
                HbcOp::UIntSwitchImm {
                    val: o[0].as_reg(),
                    default_target: Label(0),
                    min,
                    max,
                    cases: Vec::new(),
                }
            }
            RawMnemonic::StringSwitchImm => {
                let (table_id, table_offset, default_rel, num_cases) =
                    (o[1].as_u32(), o[2].as_u32(), o[3].as_addr(), o[4].as_u32());
                pending_switches.push(PendingSwitch {
                    inst_idx,
                    byte_offset: raw.byte_offset,
                    default_rel,
                    kind: PendingSwitchKind::String {
                        table_offset,
                        num_cases,
                    },
                });
                HbcOp::StringSwitchImm {
                    val: o[0].as_reg(),
                    table_id,
                    default_target: Label(0),
                    cases: Vec::new(),
                }
            }
            RawMnemonic::StartGenerator => HbcOp::StartGenerator,
            RawMnemonic::ResumeGenerator => HbcOp::ResumeGenerator {
                dst: o[0].as_reg(),
                is_return: o[1].as_reg(),
            },
            RawMnemonic::CompleteGenerator => HbcOp::CompleteGenerator,
            RawMnemonic::CreateGenerator | RawMnemonic::CreateGeneratorLongIndex => {
                closure_op!(CreateGenerator, o)
            }
            RawMnemonic::IteratorBegin => HbcOp::IteratorBegin {
                iter_or_idx: o[0].as_reg(),
                source_or_next: o[1].as_reg(),
            },
            RawMnemonic::IteratorNext => HbcOp::IteratorNext {
                dst: o[0].as_reg(),
                iter_or_idx: o[1].as_reg(),
                source_or_next: o[2].as_reg(),
            },
            RawMnemonic::IteratorClose => HbcOp::IteratorClose {
                iter_or_idx: o[0].as_reg(),
                ignore_inner_exception: o[1].as_u32() != 0,
            },
            RawMnemonic::Jmp | RawMnemonic::JmpLong => jmp1!(Jmp, inst_idx, raw.byte_offset, o),
            RawMnemonic::JmpTrue | RawMnemonic::JmpTrueLong => {
                jmp_cond1!(JmpTrue, inst_idx, raw.byte_offset, o)
            }
            RawMnemonic::JmpFalse | RawMnemonic::JmpFalseLong => {
                jmp_cond1!(JmpFalse, inst_idx, raw.byte_offset, o)
            }
            RawMnemonic::JmpUndefined | RawMnemonic::JmpUndefinedLong => {
                jmp_cond1!(JmpUndefined, inst_idx, raw.byte_offset, o)
            }
            RawMnemonic::JmpTypeOfIs => {
                pending_jumps.push((inst_idx, raw.byte_offset, o[0].as_addr()));
                HbcOp::JmpTypeOfIs {
                    target: Label(0),
                    cond: o[1].as_reg(),
                    types_mask: o[2].as_u32() as u16,
                }
            }
            RawMnemonic::JmpBuiltinIs | RawMnemonic::JmpBuiltinIsLong => {
                pending_jumps.push((inst_idx, raw.byte_offset, o[0].as_addr()));
                HbcOp::JmpBuiltinIs {
                    target: Label(0),
                    builtin_idx: o[1].as_u32() as u8,
                    cond: o[2].as_reg(),
                }
            }
            RawMnemonic::JmpBuiltinIsNot | RawMnemonic::JmpBuiltinIsNotLong => {
                pending_jumps.push((inst_idx, raw.byte_offset, o[0].as_addr()));
                HbcOp::JmpBuiltinIsNot {
                    target: Label(0),
                    builtin_idx: o[1].as_u32() as u8,
                    cond: o[2].as_reg(),
                }
            }
            RawMnemonic::SaveGenerator | RawMnemonic::SaveGeneratorLong => {
                jmp1!(SaveGenerator, inst_idx, raw.byte_offset, o)
            }
            RawMnemonic::JLess | RawMnemonic::JLessLong => {
                jmp_cond2!(JLess, inst_idx, raw.byte_offset, o)
            }
            RawMnemonic::JNotLess | RawMnemonic::JNotLessLong => {
                jmp_cond2!(JNotLess, inst_idx, raw.byte_offset, o)
            }
            RawMnemonic::JLessN | RawMnemonic::JLessNLong => {
                jmp_cond2!(JLessN, inst_idx, raw.byte_offset, o)
            }
            RawMnemonic::JNotLessN | RawMnemonic::JNotLessNLong => {
                jmp_cond2!(JNotLessN, inst_idx, raw.byte_offset, o)
            }
            RawMnemonic::JLessEqual | RawMnemonic::JLessEqualLong => {
                jmp_cond2!(JLessEqual, inst_idx, raw.byte_offset, o)
            }
            RawMnemonic::JNotLessEqual | RawMnemonic::JNotLessEqualLong => {
                jmp_cond2!(JNotLessEqual, inst_idx, raw.byte_offset, o)
            }
            RawMnemonic::JLessEqualN | RawMnemonic::JLessEqualNLong => {
                jmp_cond2!(JLessEqualN, inst_idx, raw.byte_offset, o)
            }
            RawMnemonic::JNotLessEqualN | RawMnemonic::JNotLessEqualNLong => {
                jmp_cond2!(JNotLessEqualN, inst_idx, raw.byte_offset, o)
            }
            RawMnemonic::JGreater | RawMnemonic::JGreaterLong => {
                jmp_cond2!(JGreater, inst_idx, raw.byte_offset, o)
            }
            RawMnemonic::JNotGreater | RawMnemonic::JNotGreaterLong => {
                jmp_cond2!(JNotGreater, inst_idx, raw.byte_offset, o)
            }
            RawMnemonic::JGreaterN | RawMnemonic::JGreaterNLong => {
                jmp_cond2!(JGreaterN, inst_idx, raw.byte_offset, o)
            }
            RawMnemonic::JNotGreaterN | RawMnemonic::JNotGreaterNLong => {
                jmp_cond2!(JNotGreaterN, inst_idx, raw.byte_offset, o)
            }
            RawMnemonic::JGreaterEqual | RawMnemonic::JGreaterEqualLong => {
                jmp_cond2!(JGreaterEqual, inst_idx, raw.byte_offset, o)
            }
            RawMnemonic::JNotGreaterEqual | RawMnemonic::JNotGreaterEqualLong => {
                jmp_cond2!(JNotGreaterEqual, inst_idx, raw.byte_offset, o)
            }
            RawMnemonic::JGreaterEqualN | RawMnemonic::JGreaterEqualNLong => {
                jmp_cond2!(JGreaterEqualN, inst_idx, raw.byte_offset, o)
            }
            RawMnemonic::JNotGreaterEqualN | RawMnemonic::JNotGreaterEqualNLong => {
                jmp_cond2!(JNotGreaterEqualN, inst_idx, raw.byte_offset, o)
            }
            RawMnemonic::JEqual | RawMnemonic::JEqualLong => {
                jmp_cond2!(JEqual, inst_idx, raw.byte_offset, o)
            }
            RawMnemonic::JNotEqual | RawMnemonic::JNotEqualLong => {
                jmp_cond2!(JNotEqual, inst_idx, raw.byte_offset, o)
            }
            RawMnemonic::JStrictEqual | RawMnemonic::JStrictEqualLong => {
                jmp_cond2!(JStrictEqual, inst_idx, raw.byte_offset, o)
            }
            RawMnemonic::JStrictNotEqual | RawMnemonic::JStrictNotEqualLong => {
                jmp_cond2!(JStrictNotEqual, inst_idx, raw.byte_offset, o)
            }
        };

        out.push(DecodedInst {
            byte_offset: raw.byte_offset,
            byte_len: raw.byte_len,
            raw_opcode: raw.raw_opcode,
            raw_mnemonic: raw.raw_mnemonic,
            op,
        });
        offset += usize::from(raw.byte_len);
    }

    if out.len() > u32::MAX as usize {
        return Err(IsaError::TooManyInstructions { count: out.len() });
    }

    for (inst_idx, from_off, rel) in pending_jumps {
        let lbl = resolve_byte_target(&out, from_off, i64::from(from_off) + i64::from(rel))?;
        set_jump_label(&mut out[inst_idx].op, lbl);
    }

    let mut total_switch_cases: usize = 0;
    for sw in pending_switches {
        let default_byte = i64::from(sw.byte_offset) + i64::from(sw.default_rel);
        let default_lbl = resolve_byte_target(&out, sw.byte_offset, default_byte)?;
        match sw.kind {
            PendingSwitchKind::Dense {
                is_v98_uint,
                table_offset,
                min,
                max,
            } => {
                let raw_cases =
                    decode_switch_raw_targets(slice, sw.byte_offset, table_offset, min, max)?;
                total_switch_cases = total_switch_cases.saturating_add(raw_cases.len());
                if total_switch_cases > MAX_FUNC_SWITCH_CASES {
                    return Err(IsaError::SwitchBudgetExceeded {
                        offset: sw.byte_offset,
                        accumulated: total_switch_cases,
                        limit: MAX_FUNC_SWITCH_CASES,
                    });
                }
                let mut resolved_cases = Vec::with_capacity(raw_cases.len());
                for (case_val, case_target_byte) in raw_cases {
                    resolved_cases.push((
                        case_val,
                        resolve_byte_target(&out, sw.byte_offset, case_target_byte)?,
                    ));
                }
                if is_v98_uint {
                    if let HbcOp::UIntSwitchImm {
                        default_target,
                        cases,
                        ..
                    } = &mut out[sw.inst_idx].op
                    {
                        *default_target = default_lbl;
                        *cases = resolved_cases;
                    }
                } else if let HbcOp::SwitchImm {
                    default_target,
                    cases,
                    ..
                } = &mut out[sw.inst_idx].op
                {
                    *default_target = default_lbl;
                    *cases = resolved_cases;
                }
            }
            PendingSwitchKind::String {
                table_offset,
                num_cases,
            } => {
                let raw_cases = decode_string_switch_raw_targets(
                    slice,
                    sw.byte_offset,
                    table_offset,
                    num_cases,
                )?;
                total_switch_cases = total_switch_cases.saturating_add(raw_cases.len());
                if total_switch_cases > MAX_FUNC_SWITCH_CASES {
                    return Err(IsaError::SwitchBudgetExceeded {
                        offset: sw.byte_offset,
                        accumulated: total_switch_cases,
                        limit: MAX_FUNC_SWITCH_CASES,
                    });
                }
                let mut resolved_cases = Vec::with_capacity(raw_cases.len());
                for (str_id, case_target_byte) in raw_cases {
                    resolved_cases.push((
                        str_id,
                        resolve_byte_target(&out, sw.byte_offset, case_target_byte)?,
                    ));
                }
                if let HbcOp::StringSwitchImm {
                    default_target,
                    cases,
                    ..
                } = &mut out[sw.inst_idx].op
                {
                    *default_target = default_lbl;
                    *cases = resolved_cases;
                }
            }
        }
    }

    Ok(out)
}

#[inline]
fn resolve_byte_target(
    insns: &[DecodedInst],
    from_offset: u32,
    target_byte: i64,
) -> Result<Label, IsaError> {
    let Ok(target_u32) = u32::try_from(target_byte) else {
        return Err(IsaError::InvalidJumpTarget {
            offset: from_offset,
            target: target_byte,
        });
    };
    let idx = insns
        .binary_search_by_key(&target_u32, |inst| inst.byte_offset)
        .map_err(|_| IsaError::InvalidJumpTarget {
            offset: from_offset,
            target: target_byte,
        })?;
    Ok(Label(idx as u32))
}

#[inline]
fn set_jump_label(op: &mut HbcOp, new_target: Label) {
    match op {
        HbcOp::Jmp { target }
        | HbcOp::JmpTrue { target, .. }
        | HbcOp::JmpFalse { target, .. }
        | HbcOp::JmpUndefined { target, .. }
        | HbcOp::SaveGenerator { target }
        | HbcOp::JLess { target, .. }
        | HbcOp::JNotLess { target, .. }
        | HbcOp::JLessN { target, .. }
        | HbcOp::JNotLessN { target, .. }
        | HbcOp::JLessEqual { target, .. }
        | HbcOp::JNotLessEqual { target, .. }
        | HbcOp::JLessEqualN { target, .. }
        | HbcOp::JNotLessEqualN { target, .. }
        | HbcOp::JGreater { target, .. }
        | HbcOp::JNotGreater { target, .. }
        | HbcOp::JGreaterN { target, .. }
        | HbcOp::JNotGreaterN { target, .. }
        | HbcOp::JGreaterEqual { target, .. }
        | HbcOp::JNotGreaterEqual { target, .. }
        | HbcOp::JGreaterEqualN { target, .. }
        | HbcOp::JNotGreaterEqualN { target, .. }
        | HbcOp::JEqual { target, .. }
        | HbcOp::JNotEqual { target, .. }
        | HbcOp::JStrictEqual { target, .. }
        | HbcOp::JStrictNotEqual { target, .. }
        | HbcOp::JmpTypeOfIs { target, .. }
        | HbcOp::JmpBuiltinIs { target, .. }
        | HbcOp::JmpBuiltinIsNot { target, .. } => *target = new_target,
        _ => {}
    }
}
