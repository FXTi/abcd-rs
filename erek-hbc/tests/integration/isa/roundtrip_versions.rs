//! Exhaustive multi-version (`v84`–`v99`) round-trip, width-tier, and `hermesc` hex vector tests.

use std::collections::BTreeSet;

use erek_hbc::isa::{
    BigIntId, CodeSlice, FunctionId, HbcBuiltin, HbcOp, HbcVersion, IsaError, Label, RawMnemonic,
    Reg, RegExpId, ShapeId, StringId, decode, decode_unlinked, encode,
};

fn decode_hex(hex: &str) -> Vec<u8> {
    assert_eq!(hex.len() % 2, 0);
    let bytes = hex.as_bytes();
    let mut out = Vec::with_capacity(hex.len() / 2);
    let mut i = 0usize;
    while i < bytes.len() {
        let hi = (bytes[i] as char).to_digit(16).expect("hex hi") as u8;
        let lo = (bytes[i + 1] as char).to_digit(16).expect("hex lo") as u8;
        out.push((hi << 4) | lo);
        i += 2;
    }
    out
}

/// Build a comprehensive program exercising every `HbcOp` variant and every operand width tier
/// (`Reg8`/`Reg32`, `UInt8`/`UInt16`/`UInt32`, `Addr8` and `Addr32`) supported in `ver`.
fn all_ops_for_version(ver: HbcVersion) -> Vec<HbcOp> {
    let (r0, r1, r2, r3, r4, r5, r6, r7, r8) = (
        Reg(0),
        Reg(1),
        Reg(2),
        Reg(3),
        Reg(4),
        Reg(5),
        Reg(6),
        Reg(7),
        Reg(8),
    );
    macro_rules! un {
        ($v:ident) => {
            HbcOp::$v { dst: r0, src: r1 }
        };
    }
    macro_rules! bin {
        ($v:ident) => {
            HbcOp::$v {
                dst: r0,
                lhs: r1,
                rhs: r2,
            }
        };
    }
    macro_rules! dst1 {
        ($v:ident) => {
            HbcOp::$v { dst: r0 }
        };
    }

    let mut ops = vec![
        HbcOp::NewObject { dst: r2 },
        HbcOp::NewObjectWithParent {
            dst: r3,
            parent: r2,
        },
        HbcOp::NewArrayWithBuffer {
            dst: r4,
            size_hint: 3,
            static_elements: 3,
            array_buf_idx: 16,
        },
        HbcOp::NewArrayWithBuffer {
            dst: r5,
            size_hint: 5,
            static_elements: 5,
            array_buf_idx: 90_000,
        },
        HbcOp::NewArray {
            dst: r6,
            size: 1024,
        },
        HbcOp::Mov { dst: r7, src: r6 },
        HbcOp::Mov {
            dst: Reg(300),
            src: r7,
        },
        HbcOp::Mov {
            dst: r7,
            src: Reg(100_000),
        },
        un!(Negate),
        un!(Not),
        un!(BitNot),
        un!(TypeOf),
        bin!(Eq),
        bin!(StrictEq),
        bin!(Neq),
        bin!(StrictNeq),
        bin!(Less),
        bin!(LessEq),
        bin!(Greater),
        bin!(GreaterEq),
        bin!(Add),
        bin!(AddN),
        bin!(Mul),
        bin!(MulN),
        bin!(Div),
        bin!(DivN),
        bin!(Mod),
        bin!(Sub),
        bin!(SubN),
        bin!(LShift),
        bin!(RShift),
        bin!(URshift),
        bin!(BitAnd),
        bin!(BitXor),
        bin!(BitOr),
        bin!(InstanceOf),
        bin!(IsIn),
        HbcOp::StoreToEnvironment {
            env: r3,
            slot: 7,
            value: r0,
        },
        HbcOp::StoreToEnvironment {
            env: r3,
            slot: 500,
            value: r0,
        },
        HbcOp::StoreNPToEnvironment {
            env: r3,
            slot: 8,
            value: r0,
        },
        HbcOp::StoreNPToEnvironment {
            env: r3,
            slot: 600,
            value: r0,
        },
        HbcOp::LoadFromEnvironment {
            dst: r4,
            env: r3,
            slot: 9,
        },
        HbcOp::LoadFromEnvironment {
            dst: r4,
            env: r3,
            slot: 700,
        },
        HbcOp::GetGlobalObject { dst: r5 },
        HbcOp::GetNewTarget { dst: r6 },
        HbcOp::DeclareGlobalVar {
            name_id: StringId(99_999),
        },
        HbcOp::GetById {
            dst: r0,
            obj: r5,
            cache_idx: 1,
            name_id: StringId(42),
        },
        HbcOp::GetById {
            dst: r0,
            obj: r5,
            cache_idx: 2,
            name_id: StringId(1_000),
        },
        HbcOp::GetById {
            dst: r0,
            obj: r5,
            cache_idx: 3,
            name_id: StringId(100_000),
        },
        HbcOp::TryGetById {
            dst: r0,
            obj: r5,
            cache_idx: 4,
            name_id: StringId(500),
        },
        HbcOp::TryGetById {
            dst: r0,
            obj: r5,
            cache_idx: 5,
            name_id: StringId(100_001),
        },
        HbcOp::GetByVal {
            dst: r0,
            obj: r2,
            key: r1,
        },
        HbcOp::GetPNameList {
            prop_list: r6,
            obj: r2,
            iter_idx: r7,
            list_size: r8,
        },
        HbcOp::GetNextPName {
            dst: r0,
            prop_list: r6,
            obj: r2,
            iter_idx: r7,
            list_size: r8,
        },
        HbcOp::Call {
            dst: r0,
            callee: r1,
            argc: 3,
        },
        HbcOp::Construct {
            dst: r0,
            callee: r1,
            argc: 2,
        },
        HbcOp::Call1 {
            dst: r0,
            callee: r1,
            arg0: r2,
        },
        HbcOp::Call2 {
            dst: r0,
            callee: r1,
            arg0: r2,
            arg1: r3,
        },
        HbcOp::Call3 {
            dst: r0,
            callee: r1,
            arg0: r2,
            arg1: r3,
            arg2: r4,
        },
        HbcOp::Call4 {
            dst: r0,
            callee: r1,
            arg0: r2,
            arg1: r3,
            arg2: r4,
            arg3: r5,
        },
        HbcOp::CallBuiltin {
            dst: r0,
            builtin_idx: 0,
            argc: 2,
        },
        HbcOp::CallBuiltin {
            dst: r0,
            builtin_idx: 0,
            argc: 512,
        },
        HbcOp::GetBuiltinClosure {
            dst: r0,
            builtin_idx: 0,
        },
        HbcOp::Catch { dst: Reg(9) },
        HbcOp::DirectEval {
            dst: r0,
            eval_text: r1,
            is_strict: (ver.as_u32() >= 96).then_some(true),
        },
        HbcOp::ThrowIfEmpty { dst: r0, src: r1 },
        HbcOp::Debugger,
        HbcOp::AsyncBreakCheck,
        HbcOp::ProfilePoint { point_idx: 42 },
        HbcOp::CreateClosure {
            dst: r0,
            env: r3,
            func_id: FunctionId(5),
        },
        HbcOp::CreateClosure {
            dst: r0,
            env: r3,
            func_id: FunctionId(80_000),
        },
        HbcOp::SelectObject {
            dst: r0,
            this_obj: r1,
            constructed: r2,
        },
        HbcOp::LoadParam {
            dst: r0,
            param_idx: 1,
        },
        HbcOp::LoadParam {
            dst: r0,
            param_idx: 300,
        },
        HbcOp::LoadConstInt {
            dst: r0,
            value: 255,
        },
        HbcOp::LoadConstInt {
            dst: r0,
            value: -42,
        },
        HbcOp::LoadConstDouble {
            dst: r1,
            raw_bits: 0x7ff8_0000_dead_beef,
        },
        HbcOp::LoadConstString {
            dst: r0,
            str_id: StringId(12),
        },
        HbcOp::LoadConstString {
            dst: r0,
            str_id: StringId(99_999),
        },
        dst1!(LoadConstEmpty),
        dst1!(LoadConstUndefined),
        dst1!(LoadConstNull),
        dst1!(LoadConstTrue),
        dst1!(LoadConstFalse),
        dst1!(LoadConstZero),
        un!(CoerceThisNS),
        dst1!(LoadThisNS),
        un!(ToNumber),
        un!(ToInt32),
        un!(AddEmptyString),
        HbcOp::GetArgumentsLength {
            dst: r0,
            lazy_reg: r2,
        },
        HbcOp::CreateRegExp {
            dst: r0,
            pattern_id: StringId(1),
            flags_id: StringId(2),
            regexp_id: RegExpId(0),
        },
        HbcOp::CreateGenerator {
            dst: r0,
            env: r3,
            func_id: FunctionId(8),
        },
        HbcOp::CreateGenerator {
            dst: r0,
            env: r3,
            func_id: FunctionId(80_003),
        },
        HbcOp::IteratorBegin {
            iter_or_idx: r0,
            source_or_next: r1,
        },
        HbcOp::IteratorNext {
            dst: r2,
            iter_or_idx: r0,
            source_or_next: r1,
        },
        HbcOp::IteratorClose {
            iter_or_idx: r0,
            ignore_inner_exception: true,
        },
    ];

    if ver.as_u32() >= 85 {
        ops.push(HbcOp::Inc { dst: r0, src: r1 });
        ops.push(HbcOp::Dec { dst: r0, src: r1 });
    }
    if ver.has_bigint_table() {
        ops.push(HbcOp::LoadConstBigInt {
            dst: r0,
            bigint_id: BigIntId(3),
        });
        ops.push(HbcOp::LoadConstBigInt {
            dst: r0,
            bigint_id: BigIntId(70_000),
        });
        ops.push(HbcOp::ToNumeric { dst: r0, src: r1 });
    }
    if ver.has_scope_desc_debug() {
        ops.push(HbcOp::CreateInnerEnvironment {
            dst: r3,
            parent: r3,
            size: 16,
        });
        ops.push(HbcOp::ThrowIfHasRestrictedGlobalProperty {
            name_id: StringId(5),
        });
    }

    if !ver.is_v1() {
        // Legacy (`v84`–`v96`) signature variants & opcodes:
        ops.extend([
            HbcOp::NewObjectWithBuffer {
                dst: r0,
                size_hint: 2,
                static_elements: 2,
                key_buf_idx: 12,
                val_buf_idx: 24,
            },
            HbcOp::NewObjectWithBuffer {
                dst: r1,
                size_hint: 4,
                static_elements: 4,
                key_buf_idx: 70_000,
                val_buf_idx: 80_000,
            },
            HbcOp::GetEnvironment { dst: r3, depth: 2 },
            HbcOp::CreateEnvironment { dst: r3 },
            HbcOp::PutById {
                obj: r5,
                value: r0,
                cache_idx: 1,
                name_id: StringId(501),
            },
            HbcOp::PutById {
                obj: r5,
                value: r0,
                cache_idx: 2,
                name_id: StringId(100_002),
            },
            HbcOp::TryPutById {
                obj: r5,
                value: r0,
                cache_idx: 3,
                name_id: StringId(502),
            },
            HbcOp::TryPutById {
                obj: r5,
                value: r0,
                cache_idx: 4,
                name_id: StringId(100_003),
            },
            HbcOp::PutNewOwnById {
                obj: r2,
                value: r0,
                name_id: StringId(10),
            },
            HbcOp::PutNewOwnById {
                obj: r2,
                value: r0,
                name_id: StringId(1_024),
            },
            HbcOp::PutNewOwnById {
                obj: r2,
                value: r0,
                name_id: StringId(100_004),
            },
            HbcOp::PutNewOwnNEById {
                obj: r2,
                value: r0,
                name_id: StringId(1_025),
            },
            HbcOp::PutNewOwnNEById {
                obj: r2,
                value: r0,
                name_id: StringId(100_005),
            },
            HbcOp::PutOwnByIndex {
                obj: r4,
                value: r0,
                index: 7,
            },
            HbcOp::PutOwnByIndex {
                obj: r4,
                value: r0,
                index: 1_000,
            },
            HbcOp::PutOwnByVal {
                obj: r2,
                value: r0,
                key: r1,
                is_enumerable: true,
            },
            HbcOp::DelById {
                dst: r0,
                obj: r2,
                name_id: StringId(300),
            },
            HbcOp::DelById {
                dst: r0,
                obj: r2,
                name_id: StringId(90_000),
            },
            HbcOp::PutByVal {
                obj: r2,
                key: r1,
                value: r0,
            },
            HbcOp::DelByVal {
                dst: r0,
                obj: r2,
                key: r1,
            },
            HbcOp::PutOwnGetterSetterByVal {
                obj: r2,
                key: r1,
                getter: r3,
                setter: r4,
                is_enumerable: false,
            },
            HbcOp::Call {
                dst: r0,
                callee: r1,
                argc: 300,
            },
            HbcOp::Construct {
                dst: r0,
                callee: r1,
                argc: 400,
            },
            HbcOp::CallDirect {
                dst: r0,
                argc: 2,
                func_id: FunctionId(15),
            },
            HbcOp::CallDirect {
                dst: r0,
                argc: 2,
                func_id: FunctionId(70_000),
            },
            HbcOp::CreateGeneratorClosure {
                dst: r0,
                env: r3,
                func_id: FunctionId(6),
            },
            HbcOp::CreateGeneratorClosure {
                dst: r0,
                env: r3,
                func_id: FunctionId(80_001),
            },
            HbcOp::CreateAsyncClosure {
                dst: r0,
                env: r3,
                func_id: FunctionId(7),
            },
            HbcOp::CreateAsyncClosure {
                dst: r0,
                env: r3,
                func_id: FunctionId(80_002),
            },
            HbcOp::CreateThis {
                dst: r0,
                prototype: r1,
                closure: r2,
            },
            HbcOp::GetArgumentsPropByVal {
                dst: r0,
                index: r1,
                lazy_reg: r2,
            },
            HbcOp::ReifyArguments { lazy_reg: r2 },
            HbcOp::StartGenerator,
            HbcOp::ResumeGenerator {
                dst: r0,
                is_return: r1,
            },
            HbcOp::CompleteGenerator,
        ]);
    } else {
        // Hermes V1 (`v98`–`v99`) signature variants & newly added opcodes:
        ops.extend([
            HbcOp::NewObjectWithBufferV98 {
                dst: r0,
                shape_id: ShapeId(12),
                val_buf_idx: 24,
            },
            HbcOp::NewObjectWithBufferV98 {
                dst: r1,
                shape_id: ShapeId(70_000),
                val_buf_idx: 80_000,
            },
            HbcOp::NewObjectWithBufferAndParent {
                dst: r0,
                parent: r2,
                shape_id: ShapeId(99_000),
                val_buf_idx: 120_000,
            },
            HbcOp::NewFastArray { dst: r4, size: 64 },
            HbcOp::FastArrayLength { dst: r0, array: r4 },
            HbcOp::FastArrayLoad {
                dst: r0,
                array: r4,
                index: r1,
            },
            HbcOp::FastArrayStore {
                array: r4,
                index: r1,
                value: r2,
            },
            HbcOp::FastArrayPush {
                array: r4,
                value: r2,
            },
            HbcOp::FastArrayAppend {
                dst_array: r4,
                src_array: r6,
            },
            bin!(AddS),
            HbcOp::PrivateIsIn {
                dst: r0,
                sym: r1,
                obj: r2,
                cache_idx: 7,
            },
            HbcOp::TypeOfIs {
                dst: r0,
                src: r1,
                types_mask: 0x003F,
            },
            HbcOp::GetParentEnvironment { dst: r3, level: 1 },
            HbcOp::GetEnvironmentV98 {
                dst: r3,
                env: r3,
                level: 2,
            },
            HbcOp::GetClosureEnvironment {
                dst: r3,
                closure: r1,
            },
            HbcOp::LoadParentNoTraps { dst: r0, obj: r2 },
            HbcOp::TypedLoadParent { dst: r0, obj: r2 },
            HbcOp::CreateFunctionEnvironment { dst: r3, size: 16 },
            HbcOp::CreateTopLevelEnvironment {
                dst: r3,
                size: 1_024,
            },
            HbcOp::CreateEnvironmentV98 {
                dst: r3,
                parent_env: r3,
                size: 512,
            },
            HbcOp::GetByIdWithReceiver {
                dst: r0,
                obj: r2,
                cache_idx: 3,
                receiver: r5,
                name_id: StringId(100_500),
            },
            HbcOp::PutByIdLoose {
                obj: r2,
                value: r0,
                cache_idx: 1,
                name_id: StringId(500),
            },
            HbcOp::PutByIdLoose {
                obj: r2,
                value: r0,
                cache_idx: 2,
                name_id: StringId(90_001),
            },
            HbcOp::PutByIdStrict {
                obj: r2,
                value: r0,
                cache_idx: 3,
                name_id: StringId(501),
            },
            HbcOp::PutByIdStrict {
                obj: r2,
                value: r0,
                cache_idx: 4,
                name_id: StringId(90_002),
            },
            HbcOp::TryPutByIdLoose {
                obj: r5,
                value: r0,
                cache_idx: 5,
                name_id: StringId(502),
            },
            HbcOp::TryPutByIdLoose {
                obj: r5,
                value: r0,
                cache_idx: 6,
                name_id: StringId(90_003),
            },
            HbcOp::TryPutByIdStrict {
                obj: r5,
                value: r0,
                cache_idx: 7,
                name_id: StringId(503),
            },
            HbcOp::TryPutByIdStrict {
                obj: r5,
                value: r0,
                cache_idx: 8,
                name_id: StringId(90_004),
            },
            HbcOp::PutOwnBySlotIdx {
                obj: r2,
                value: r0,
                slot_idx: 4,
            },
            HbcOp::PutOwnBySlotIdx {
                obj: r2,
                value: r0,
                slot_idx: 1_000,
            },
            HbcOp::GetOwnBySlotIdx {
                dst: r0,
                obj: r2,
                slot_idx: 4,
            },
            HbcOp::GetOwnBySlotIdx {
                dst: r0,
                obj: r2,
                slot_idx: 1_000,
            },
            HbcOp::DefineOwnById {
                obj: r2,
                value: r0,
                cache_idx: 9,
                name_id: StringId(400),
            },
            HbcOp::DefineOwnById {
                obj: r2,
                value: r0,
                cache_idx: 10,
                name_id: StringId(90_005),
            },
            HbcOp::DefineOwnByIndex {
                obj: r4,
                value: r0,
                index: 7,
            },
            HbcOp::DefineOwnByIndex {
                obj: r4,
                value: r0,
                index: 70_000,
            },
            HbcOp::DefineOwnInDenseArray {
                array: r4,
                value: r0,
                index: 12,
            },
            HbcOp::DefineOwnInDenseArray {
                array: r4,
                value: r0,
                index: 1_024,
            },
            HbcOp::DefineOwnByVal {
                obj: r2,
                value: r0,
                key: r1,
                enumerable: 1,
            },
            HbcOp::GetByIndex {
                dst: r0,
                obj: r2,
                index: 9,
            },
            HbcOp::GetByValWithReceiver {
                dst: r0,
                obj: r2,
                key: r1,
                receiver: r5,
            },
            HbcOp::PutByValLoose {
                obj: r2,
                key: r1,
                value: r0,
            },
            HbcOp::PutByValStrict {
                obj: r2,
                key: r1,
                value: r0,
            },
            HbcOp::PutByValWithReceiver {
                obj: r2,
                key: r1,
                value: r0,
                receiver: r5,
                is_strict: 1,
            },
            HbcOp::DelByValV98 {
                dst: r0,
                obj: r2,
                key: r1,
                is_strict: 1,
            },
            HbcOp::CreatePrivateName {
                dst: r0,
                desc_id: StringId(77),
            },
            HbcOp::AddOwnPrivateBySym {
                obj: r2,
                value: r0,
                sym: r1,
            },
            HbcOp::GetOwnPrivateBySym {
                dst: r0,
                obj: r2,
                cache_idx: 2,
                sym: r1,
            },
            HbcOp::PutOwnPrivateBySym {
                obj: r2,
                value: r0,
                cache_idx: 3,
                sym: r1,
            },
            HbcOp::DefineOwnGetterSetterByVal {
                obj: r2,
                key: r1,
                getter: r3,
                setter: r4,
                enumerable: 1,
            },
            HbcOp::CallWithNewTarget {
                dst: r0,
                callee: r1,
                new_target: r6,
                argc: 3,
            },
            HbcOp::CallWithNewTargetLong {
                dst: r0,
                callee: r1,
                new_target: r6,
                argc_reg: r7,
            },
            HbcOp::CallRequire {
                dst: r0,
                callee: r1,
                mod_idx: 42,
            },
            HbcOp::ThrowIfUndefined { dst: r0, src: r1 },
            HbcOp::ThrowIfThisInitialized { checked_this: r2 },
            HbcOp::CreateBaseClass {
                dst_closure: r0,
                dst_home_obj: r1,
                env: r3,
                func_id: FunctionId(11),
            },
            HbcOp::CreateBaseClass {
                dst_closure: r0,
                dst_home_obj: r1,
                env: r3,
                func_id: FunctionId(85_000),
            },
            HbcOp::CreateDerivedClass {
                dst_closure: r0,
                dst_home_obj: r1,
                env: r3,
                super_class: r2,
                func_id: FunctionId(12),
            },
            HbcOp::CreateDerivedClass {
                dst_closure: r0,
                dst_home_obj: r1,
                env: r3,
                super_class: r2,
                func_id: FunctionId(85_001),
            },
            HbcOp::CreateThisForNew {
                dst: r0,
                closure: r1,
                cache_idx: 4,
            },
            HbcOp::CreateThisForSuper {
                dst: r0,
                super_ctor: r1,
                new_target: r6,
                cache_idx: 5,
            },
            HbcOp::GetArgumentsPropByValLoose {
                dst: r0,
                index: r1,
                lazy_reg: r2,
            },
            HbcOp::GetArgumentsPropByValStrict {
                dst: r0,
                index: r1,
                lazy_reg: r2,
            },
            HbcOp::ReifyArgumentsStrict { lazy_reg: r2 },
            HbcOp::ReifyArgumentsLoose { lazy_reg: r2 },
            un!(ToPropertyKey),
            HbcOp::JmpTypeOfIs {
                target: Label(0),
                cond: r0,
                types_mask: 0x0105,
            },
        ]);

        if ver == HbcVersion::V98 {
            ops.push(HbcOp::CacheNewObject {
                dst: r0,
                constructor: r1,
                keys_shape_id: ShapeId(19),
                cache_idx: 2,
            });
        }
        if ver.as_u32() >= 99 {
            ops.push(HbcOp::NewTypedObjectWithBuffer {
                dst: r0,
                parent: r2,
                shape_id: ShapeId(77_777),
                val_buf_idx: 88_888,
                non_enumerable: 1,
            });
            ops.push(un!(ToUint32));
        }
    }

    // Emit every supported relaxable jump kind TWICE: once at `Addr8` short range (self-branch `0`),
    // and once at `Addr32` `*Long` range (backward branch to `Label(0)`, `> 500` bytes away)!
    let far = Label(0);
    for is_far in [false, true] {
        let tgt = |here: usize| if is_far { far } else { Label(here as u32) };
        macro_rules! push_jmp {
            ($build:expr) => {{
                let idx = ops.len();
                ops.push($build(tgt(idx)));
            }};
        }
        push_jmp!(|target| HbcOp::Jmp { target });
        push_jmp!(|target| HbcOp::JmpTrue { target, cond: r0 });
        push_jmp!(|target| HbcOp::JmpFalse { target, cond: r0 });
        push_jmp!(|target| HbcOp::JmpUndefined { target, cond: r0 });
        push_jmp!(|target| HbcOp::JLess {
            target,
            lhs: r0,
            rhs: r1
        });
        push_jmp!(|target| HbcOp::JNotLess {
            target,
            lhs: r0,
            rhs: r1
        });
        push_jmp!(|target| HbcOp::JLessN {
            target,
            lhs: r0,
            rhs: r1
        });
        push_jmp!(|target| HbcOp::JNotLessN {
            target,
            lhs: r0,
            rhs: r1
        });
        push_jmp!(|target| HbcOp::JLessEqual {
            target,
            lhs: r0,
            rhs: r1
        });
        push_jmp!(|target| HbcOp::JNotLessEqual {
            target,
            lhs: r0,
            rhs: r1
        });
        push_jmp!(|target| HbcOp::JLessEqualN {
            target,
            lhs: r0,
            rhs: r1
        });
        push_jmp!(|target| HbcOp::JNotLessEqualN {
            target,
            lhs: r0,
            rhs: r1
        });
        push_jmp!(|target| HbcOp::JGreater {
            target,
            lhs: r0,
            rhs: r1
        });
        push_jmp!(|target| HbcOp::JNotGreater {
            target,
            lhs: r0,
            rhs: r1
        });
        push_jmp!(|target| HbcOp::JGreaterEqual {
            target,
            lhs: r0,
            rhs: r1
        });
        push_jmp!(|target| HbcOp::JNotGreaterEqual {
            target,
            lhs: r0,
            rhs: r1
        });
        push_jmp!(|target| HbcOp::JEqual {
            target,
            lhs: r0,
            rhs: r1
        });
        push_jmp!(|target| HbcOp::JNotEqual {
            target,
            lhs: r0,
            rhs: r1
        });
        push_jmp!(|target| HbcOp::JStrictEqual {
            target,
            lhs: r0,
            rhs: r1
        });
        push_jmp!(|target| HbcOp::JStrictNotEqual {
            target,
            lhs: r0,
            rhs: r1
        });

        if !ver.is_v1() {
            push_jmp!(|target| HbcOp::SaveGenerator { target });
            push_jmp!(|target| HbcOp::JGreaterN {
                target,
                lhs: r0,
                rhs: r1
            });
            push_jmp!(|target| HbcOp::JNotGreaterN {
                target,
                lhs: r0,
                rhs: r1
            });
            push_jmp!(|target| HbcOp::JGreaterEqualN {
                target,
                lhs: r0,
                rhs: r1
            });
            push_jmp!(|target| HbcOp::JNotGreaterEqualN {
                target,
                lhs: r0,
                rhs: r1
            });
        } else {
            push_jmp!(|target| HbcOp::JmpBuiltinIs {
                target,
                builtin_idx: 0,
                cond: r0,
            });
            push_jmp!(|target| HbcOp::JmpBuiltinIsNot {
                target,
                builtin_idx: 1,
                cond: r0,
            });
        }
    }

    if !ver.is_v1() {
        ops.push(HbcOp::SwitchImm {
            val: r0,
            table_offset: 0,
            default_target: far,
            min: 10,
            max: 12,
            cases: vec![(10, Label(0)), (11, Label(1)), (12, Label(2))],
        });
    } else {
        ops.push(HbcOp::StringSwitchImm {
            val: r0,
            table_id: 7,
            default_target: far,
            cases: vec![(StringId(100), Label(0)), (StringId(200), Label(1))],
        });
        ops.push(HbcOp::UIntSwitchImm {
            val: r0,
            default_target: far,
            min: 10,
            max: 12,
            cases: vec![(10, Label(0)), (11, Label(1)), (12, Label(2))],
        });
    }

    ops.extend([
        HbcOp::Throw { value: r0 },
        HbcOp::Ret { value: r0 },
        HbcOp::Unreachable,
    ]);
    ops
}

#[test]
fn roundtrips_every_single_raw_mnemonic_across_v84_to_v99() {
    for &ver in HbcVersion::ALL {
        assert_eq!(HbcVersion::from_u32(ver.as_u32()), Some(ver));
        let ops = all_ops_for_version(ver);
        for align in 0u8..=3 {
            let enc1 = encode(ver, &ops, align).expect("encode pass 1");
            assert_eq!(enc1.inst_offsets.len(), ops.len());

            let unlinked = decode_unlinked(ver, &enc1.code).expect("decode_unlinked");
            assert_eq!(unlinked.len(), ops.len());

            let dec1 = decode(ver, CodeSlice::new(&enc1.code, &enc1.jump_tables, align))
                .expect("decode pass 1");
            assert_eq!(dec1.len(), ops.len());
            for (i, inst) in dec1.iter().enumerate() {
                assert_eq!(inst.byte_offset, enc1.inst_offsets[i]);
                assert!(inst.op.semantic_eq(&ops[i]), "mismatch at {ver:?} #{i}");
            }

            // Prove 100% `RawMnemonic` coverage in every version (`v84`..`v99`)!
            let seen_mnems: BTreeSet<RawMnemonic> =
                dec1.iter().map(|inst| inst.raw_mnemonic).collect();
            let expected_mnems: BTreeSet<RawMnemonic> = RawMnemonic::ALL
                .iter()
                .copied()
                .filter(|m| m.raw_opcode_in(ver).is_some())
                .collect();
            assert_eq!(
                seen_mnems, expected_mnems,
                "100% RawMnemonic encode->decode coverage required on {ver:?}"
            );

            // Bit-exact fixpoint (`N20`):
            let ops2: Vec<HbcOp> = dec1.iter().map(|d| d.op.clone()).collect();
            let enc2 = encode(ver, &ops2, align).expect("encode pass 2");
            assert_eq!(enc1, enc2, "N20 bit-exact idempotence failed on {ver:?}");
        }
    }
}

#[test]
fn preserves_negative_zero_and_nan_payload_bits_losslessly() {
    let ops = vec![
        HbcOp::from_double(Reg(0), -0.0),
        HbcOp::from_double(Reg(1), 0.0),
        HbcOp::LoadConstDouble {
            dst: Reg(2),
            raw_bits: 0x7ff8_1234_5678_9abc,
        },
        HbcOp::LoadConstDouble {
            dst: Reg(3),
            raw_bits: 0xfff8_0000_0000_0001,
        },
        HbcOp::Ret { value: Reg(0) },
    ];
    assert_ne!(ops[0], ops[1]);
    assert_eq!(ops[2], ops[2].clone());

    let enc = encode(HbcVersion::V96, &ops, 0).expect("encode doubles");
    let dec = decode(HbcVersion::V96, CodeSlice::from_code(&enc.code)).expect("decode doubles");
    let got: Vec<HbcOp> = dec.into_iter().map(|d| d.op).collect();
    assert_eq!(got, ops);
    assert!(got[0].double_value().unwrap().is_sign_negative());
    assert!(got[1].double_value().unwrap().is_sign_positive());
    assert!(got[2].double_value().unwrap().is_nan());
}

#[test]
fn matches_real_hermesc_v84_v89_v96_micro_vectors_byte_for_byte() {
    let cases = [
        (
            HbcVersion::V84,
            "680301680202550015036d0001005a00005800",
            21u8,
            None,
        ),
        (
            HbcVersion::V89,
            "6a03016a020257001303710001005c00005a00",
            19u8,
            None,
        ),
        (
            HbcVersion::V96,
            "6c03016c020259001303730001005e0000005c00",
            19u8,
            Some(false),
        ),
    ];

    for (ver, hex_bytes, expected_pow_idx, expected_strict) in cases {
        let raw = decode_hex(hex_bytes);
        let dec = decode(ver, CodeSlice::from_code(&raw)).expect("decode hermesc vector");
        assert_eq!(dec.len(), 6);
        assert_eq!(
            dec[2].op,
            HbcOp::CallBuiltin {
                dst: Reg(0),
                builtin_idx: expected_pow_idx,
                argc: 3
            }
        );
        assert_eq!(dec[2].op.resolved_builtin(ver), Some(HbcBuiltin::MathPow));
        assert_eq!(
            dec[4].op,
            HbcOp::DirectEval {
                dst: Reg(0),
                eval_text: Reg(0),
                is_strict: expected_strict
            }
        );

        let ops: Vec<HbcOp> = dec.iter().map(|i| i.op.clone()).collect();
        let reencoded = encode(ver, &ops, 3).expect("re-encode hermesc vector");
        assert_eq!(reencoded.code, raw, "byte-exact hermesc parity on {ver:?}");
    }
}

#[test]
fn enforces_direct_eval_and_version_gated_opcodes_strictly() {
    let v94_eval = [HbcOp::DirectEval {
        dst: Reg(0),
        eval_text: Reg(1),
        is_strict: None,
    }];
    let v96_eval = [HbcOp::DirectEval {
        dst: Reg(0),
        eval_text: Reg(1),
        is_strict: Some(false),
    }];

    assert!(encode(HbcVersion::V94, &v94_eval, 0).is_ok());
    assert!(matches!(
        encode(HbcVersion::V94, &v96_eval, 0),
        Err(IsaError::UnsupportedInVersion {
            version: HbcVersion::V94,
            ..
        })
    ));
    assert!(encode(HbcVersion::V96, &v96_eval, 0).is_ok());
    assert!(encode(HbcVersion::V98, &v96_eval, 0).is_ok());
    assert!(encode(HbcVersion::V99, &v96_eval, 0).is_ok());
    assert!(matches!(
        encode(HbcVersion::V96, &v94_eval, 0),
        Err(IsaError::UnsupportedInVersion {
            version: HbcVersion::V96,
            ..
        })
    ));
    assert!(matches!(
        encode(HbcVersion::V99, &v94_eval, 0),
        Err(IsaError::UnsupportedInVersion {
            version: HbcVersion::V99,
            ..
        })
    ));

    assert!(matches!(
        encode(
            HbcVersion::V84,
            &[HbcOp::Inc {
                dst: Reg(0),
                src: Reg(0)
            }],
            0
        ),
        Err(IsaError::UnsupportedInVersion {
            version: HbcVersion::V84,
            op_name: "Inc"
        })
    ));
    assert!(matches!(
        encode(
            HbcVersion::V85,
            &[HbcOp::LoadConstBigInt {
                dst: Reg(0),
                bigint_id: BigIntId(0)
            }],
            0
        ),
        Err(IsaError::UnsupportedInVersion {
            version: HbcVersion::V85,
            op_name: "LoadConstBigInt"
        })
    ));
    assert!(matches!(
        encode(
            HbcVersion::V90,
            &[HbcOp::CreateInnerEnvironment {
                dst: Reg(0),
                parent: Reg(1),
                size: 4
            }],
            0
        ),
        Err(IsaError::UnsupportedInVersion {
            version: HbcVersion::V90,
            op_name: "CreateInnerEnvironment"
        })
    ));
}
