//! Semantic `RawOpcodeMeta` overlay table, `HbcOpFlags`, `may_throw`, and `HbcBuiltin` queries.

use bitflags::bitflags;

use crate::generated::{HbcBuiltin, HbcVersion, RawMnemonic};
use crate::op::HbcOp;

bitflags! {
    /// Classification bitflags for [`RawMnemonic`] and [`HbcOp`] (symmetric to `erek_abc_isa::BytecodeFlags`).
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub struct HbcOpFlags: u16 {
        /// Instruction may raise a JS-catchable exception in the Hermes VM.
        const MAY_THROW = 1 << 0;
        /// Instruction is a PC-relative jump or `SaveGenerator` (`Addr8` / `Addr32`).
        const IS_JUMP = 1 << 1;
        /// Instruction ends straight-line fallthrough (`Unreachable`, `Ret`, `Throw`, `*SwitchImm`, or branch).
        const IS_TERMINATOR = 1 << 2;
        /// Instruction is marked `DEFINE_RET_TARGET` (JS call/construct site).
        const IS_RET_TARGET = 1 << 3;
        /// Instruction reads outgoing arguments from the caller's stack frame tail.
        const READS_FRAME_ARGS = 1 << 4;
        /// Instruction carries at least one `StringId` operand.
        const HAS_STRING_ID = 1 << 5;
        /// Instruction carries a `FunctionId` operand.
        const HAS_FUNCTION_ID = 1 << 6;
        /// Instruction carries a `BigIntId` operand.
        const HAS_BIGINT_ID = 1 << 7;
    }
}

/// Static semantic metadata entry for a [`RawMnemonic`], mirroring `erek-hbc-isa/spec/overlay.toml`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RawOpcodeMeta {
    /// Whether this instruction can raise a JS-catchable exception in the Hermes VM.
    pub may_throw: bool,
    /// Sorted 1-based operand indices (`Reg8` / `Reg32`) read by this instruction.
    pub reads: &'static [u8],
    /// Sorted 1-based operand indices (`Reg8` / `Reg32`) written by this instruction.
    pub writes: &'static [u8],
    /// Whether this call instruction additionally reads outgoing frame-tail argument registers.
    pub reads_frame_args: bool,
}

const fn m(
    may_throw: bool,
    reads: &'static [u8],
    writes: &'static [u8],
    reads_frame_args: bool,
) -> RawOpcodeMeta {
    RawOpcodeMeta {
        may_throw,
        reads,
        writes,
        reads_frame_args,
    }
}

/// Dense `O(1)` metadata table indexed by `RawMnemonic as usize` (`264` entries).
static RAW_OPCODE_META: [RawOpcodeMeta; RawMnemonic::COUNT] = [
    m(false, &[], &[], false),              // 0: Unreachable
    m(false, &[], &[1], false),             // 1: NewObjectWithBuffer
    m(false, &[], &[1], false),             // 2: NewObjectWithBufferLong
    m(false, &[], &[1], false),             // 3: NewObject
    m(false, &[2], &[1], false),            // 4: NewObjectWithParent
    m(false, &[], &[1], false),             // 5: NewArrayWithBuffer
    m(false, &[], &[1], false),             // 6: NewArrayWithBufferLong
    m(false, &[], &[1], false),             // 7: NewArray
    m(false, &[2], &[1], false),            // 8: Mov
    m(false, &[2], &[1], false),            // 9: MovLong
    m(true, &[2], &[1], false),             // 10: Negate
    m(false, &[2], &[1], false),            // 11: Not
    m(true, &[2], &[1], false),             // 12: BitNot
    m(false, &[2], &[1], false),            // 13: TypeOf
    m(true, &[2, 3], &[1], false),          // 14: Eq
    m(false, &[2, 3], &[1], false),         // 15: StrictEq
    m(true, &[2, 3], &[1], false),          // 16: Neq
    m(false, &[2, 3], &[1], false),         // 17: StrictNeq
    m(true, &[2, 3], &[1], false),          // 18: Less
    m(true, &[2, 3], &[1], false),          // 19: LessEq
    m(true, &[2, 3], &[1], false),          // 20: Greater
    m(true, &[2, 3], &[1], false),          // 21: GreaterEq
    m(true, &[2, 3], &[1], false),          // 22: Add
    m(false, &[2, 3], &[1], false),         // 23: AddN
    m(true, &[2, 3], &[1], false),          // 24: Mul
    m(false, &[2, 3], &[1], false),         // 25: MulN
    m(true, &[2, 3], &[1], false),          // 26: Div
    m(false, &[2, 3], &[1], false),         // 27: DivN
    m(true, &[2, 3], &[1], false),          // 28: Mod
    m(true, &[2, 3], &[1], false),          // 29: Sub
    m(false, &[2, 3], &[1], false),         // 30: SubN
    m(true, &[2, 3], &[1], false),          // 31: LShift
    m(true, &[2, 3], &[1], false),          // 32: RShift
    m(true, &[2, 3], &[1], false),          // 33: URshift
    m(true, &[2, 3], &[1], false),          // 34: BitAnd
    m(true, &[2, 3], &[1], false),          // 35: BitXor
    m(true, &[2, 3], &[1], false),          // 36: BitOr
    m(true, &[2], &[1], false),             // 37: Inc
    m(true, &[2], &[1], false),             // 38: Dec
    m(true, &[2, 3], &[1], false),          // 39: InstanceOf
    m(true, &[2, 3], &[1], false),          // 40: IsIn
    m(false, &[2], &[1], false),            // 41: GetEnvironment (v98+; use reads_in for v84..v96)
    m(false, &[1, 3], &[], false),          // 42: StoreToEnvironment
    m(false, &[1, 3], &[], false),          // 43: StoreToEnvironmentL
    m(false, &[1, 3], &[], false),          // 44: StoreNPToEnvironment
    m(false, &[1, 3], &[], false),          // 45: StoreNPToEnvironmentL
    m(false, &[2], &[1], false),            // 46: LoadFromEnvironment
    m(false, &[2], &[1], false),            // 47: LoadFromEnvironmentL
    m(false, &[], &[1], false),             // 48: GetGlobalObject
    m(false, &[], &[1], false),             // 49: GetNewTarget
    m(false, &[2], &[1], false), // 50: CreateEnvironment (v98+; use reads_in for v84..v96)
    m(false, &[2], &[1], false), // 51: CreateInnerEnvironment
    m(true, &[], &[], false),    // 52: DeclareGlobalVar
    m(true, &[], &[], false),    // 53: ThrowIfHasRestrictedGlobalProperty
    m(true, &[2], &[1], false),  // 54: GetByIdShort
    m(true, &[2], &[1], false),  // 55: GetById
    m(true, &[2], &[1], false),  // 56: GetByIdLong
    m(true, &[2], &[1], false),  // 57: TryGetById
    m(true, &[2], &[1], false),  // 58: TryGetByIdLong
    m(true, &[1, 2], &[], false), // 59: PutById
    m(true, &[1, 2], &[], false), // 60: PutByIdLong
    m(true, &[1, 2], &[], false), // 61: TryPutById
    m(true, &[1, 2], &[], false), // 62: TryPutByIdLong
    m(true, &[1, 2], &[], false), // 63: PutNewOwnByIdShort
    m(true, &[1, 2], &[], false), // 64: PutNewOwnById
    m(true, &[1, 2], &[], false), // 65: PutNewOwnByIdLong
    m(true, &[1, 2], &[], false), // 66: PutNewOwnNEById
    m(true, &[1, 2], &[], false), // 67: PutNewOwnNEByIdLong
    m(true, &[1, 2], &[], false), // 68: PutOwnByIndex
    m(true, &[1, 2], &[], false), // 69: PutOwnByIndexL
    m(true, &[1, 2, 3], &[], false), // 70: PutOwnByVal
    m(true, &[2], &[1], false),  // 71: DelById
    m(true, &[2], &[1], false),  // 72: DelByIdLong
    m(true, &[2, 3], &[1], false), // 73: GetByVal
    m(true, &[1, 2, 3], &[], false), // 74: PutByVal
    m(true, &[2, 3], &[1], false), // 75: DelByVal
    m(true, &[1, 2, 3, 4], &[], false), // 76: PutOwnGetterSetterByVal
    m(true, &[2], &[1, 3, 4], false), // 77: GetPNameList
    m(true, &[2, 3, 4, 5], &[1, 4], false), // 78: GetNextPName
    m(true, &[2], &[1], true),   // 79: Call
    m(true, &[2], &[1], true),   // 80: Construct
    m(true, &[2, 3], &[1], false), // 81: Call1
    m(true, &[], &[1], true),    // 82: CallDirect
    m(true, &[2, 3, 4], &[1], false), // 83: Call2
    m(true, &[2, 3, 4, 5], &[1], false), // 84: Call3
    m(true, &[2, 3, 4, 5, 6], &[1], false), // 85: Call4
    m(true, &[2], &[1], true),   // 86: CallLong
    m(true, &[2], &[1], true),   // 87: ConstructLong
    m(true, &[], &[1], true),    // 88: CallDirectLongIndex
    m(true, &[], &[1], true),    // 89: CallBuiltin
    m(true, &[], &[1], true),    // 90: CallBuiltinLong
    m(false, &[], &[1], false),  // 91: GetBuiltinClosure
    m(false, &[1], &[], false),  // 92: Ret
    m(false, &[], &[1], false),  // 93: Catch
    m(true, &[2], &[1], false),  // 94: DirectEval
    m(true, &[1], &[], false),   // 95: Throw
    m(true, &[2], &[1], false),  // 96: ThrowIfEmpty
    m(false, &[], &[], false),   // 97: Debugger
    m(true, &[], &[], false),    // 98: AsyncBreakCheck
    m(false, &[], &[], false),   // 99: ProfilePoint
    m(false, &[2], &[1], false), // 100: CreateClosure
    m(false, &[2], &[1], false), // 101: CreateClosureLongIndex
    m(false, &[2], &[1], false), // 102: CreateGeneratorClosure
    m(false, &[2], &[1], false), // 103: CreateGeneratorClosureLongIndex
    m(false, &[2], &[1], false), // 104: CreateAsyncClosure
    m(false, &[2], &[1], false), // 105: CreateAsyncClosureLongIndex
    m(true, &[2, 3], &[1], false), // 106: CreateThis
    m(false, &[2, 3], &[1], false), // 107: SelectObject
    m(false, &[], &[1], false),  // 108: LoadParam
    m(false, &[], &[1], false),  // 109: LoadParamLong
    m(false, &[], &[1], false),  // 110: LoadConstUInt8
    m(false, &[], &[1], false),  // 111: LoadConstInt
    m(false, &[], &[1], false),  // 112: LoadConstDouble
    m(false, &[], &[1], false),  // 113: LoadConstBigInt
    m(false, &[], &[1], false),  // 114: LoadConstBigIntLongIndex
    m(false, &[], &[1], false),  // 115: LoadConstString
    m(false, &[], &[1], false),  // 116: LoadConstStringLongIndex
    m(false, &[], &[1], false),  // 117: LoadConstEmpty
    m(false, &[], &[1], false),  // 118: LoadConstUndefined
    m(false, &[], &[1], false),  // 119: LoadConstNull
    m(false, &[], &[1], false),  // 120: LoadConstTrue
    m(false, &[], &[1], false),  // 121: LoadConstFalse
    m(false, &[], &[1], false),  // 122: LoadConstZero
    m(false, &[2], &[1], false), // 123: CoerceThisNS
    m(false, &[], &[1], false),  // 124: LoadThisNS
    m(true, &[2], &[1], false),  // 125: ToNumber
    m(true, &[2], &[1], false),  // 126: ToNumeric
    m(true, &[2], &[1], false),  // 127: ToInt32
    m(true, &[2], &[1], false),  // 128: AddEmptyString
    m(true, &[2, 3], &[1, 3], false), // 129: GetArgumentsPropByVal
    m(true, &[2], &[1], false),  // 130: GetArgumentsLength
    m(false, &[1], &[1], false), // 131: ReifyArguments
    m(false, &[], &[1], false),  // 132: CreateRegExp
    m(false, &[1], &[], false),  // 133: SwitchImm
    m(false, &[], &[], false),   // 134: StartGenerator
    m(true, &[], &[1, 2], false), // 135: ResumeGenerator
    m(false, &[], &[], false),   // 136: CompleteGenerator
    m(false, &[2], &[1], false), // 137: CreateGenerator
    m(false, &[2], &[1], false), // 138: CreateGeneratorLongIndex
    m(true, &[2], &[1, 2], false), // 139: IteratorBegin
    m(true, &[2, 3], &[1, 2], false), // 140: IteratorNext
    m(true, &[1], &[], false),   // 141: IteratorClose
    m(false, &[], &[], false),   // 142: Jmp
    m(false, &[], &[], false),   // 143: JmpLong
    m(false, &[2], &[], false),  // 144: JmpTrue
    m(false, &[2], &[], false),  // 145: JmpTrueLong
    m(false, &[2], &[], false),  // 146: JmpFalse
    m(false, &[2], &[], false),  // 147: JmpFalseLong
    m(false, &[2], &[], false),  // 148: JmpUndefined
    m(false, &[2], &[], false),  // 149: JmpUndefinedLong
    m(false, &[], &[], false),   // 150: SaveGenerator
    m(false, &[], &[], false),   // 151: SaveGeneratorLong
    m(true, &[2, 3], &[], false), // 152: JLess
    m(true, &[2, 3], &[], false), // 153: JLessLong
    m(true, &[2, 3], &[], false), // 154: JNotLess
    m(true, &[2, 3], &[], false), // 155: JNotLessLong
    m(false, &[2, 3], &[], false), // 156: JLessN
    m(false, &[2, 3], &[], false), // 157: JLessNLong
    m(false, &[2, 3], &[], false), // 158: JNotLessN
    m(false, &[2, 3], &[], false), // 159: JNotLessNLong
    m(true, &[2, 3], &[], false), // 160: JLessEqual
    m(true, &[2, 3], &[], false), // 161: JLessEqualLong
    m(true, &[2, 3], &[], false), // 162: JNotLessEqual
    m(true, &[2, 3], &[], false), // 163: JNotLessEqualLong
    m(false, &[2, 3], &[], false), // 164: JLessEqualN
    m(false, &[2, 3], &[], false), // 165: JLessEqualNLong
    m(false, &[2, 3], &[], false), // 166: JNotLessEqualN
    m(false, &[2, 3], &[], false), // 167: JNotLessEqualNLong
    m(true, &[2, 3], &[], false), // 168: JGreater
    m(true, &[2, 3], &[], false), // 169: JGreaterLong
    m(true, &[2, 3], &[], false), // 170: JNotGreater
    m(true, &[2, 3], &[], false), // 171: JNotGreaterLong
    m(false, &[2, 3], &[], false), // 172: JGreaterN
    m(false, &[2, 3], &[], false), // 173: JGreaterNLong
    m(false, &[2, 3], &[], false), // 174: JNotGreaterN
    m(false, &[2, 3], &[], false), // 175: JNotGreaterNLong
    m(true, &[2, 3], &[], false), // 176: JGreaterEqual
    m(true, &[2, 3], &[], false), // 177: JGreaterEqualLong
    m(true, &[2, 3], &[], false), // 178: JNotGreaterEqual
    m(true, &[2, 3], &[], false), // 179: JNotGreaterEqualLong
    m(false, &[2, 3], &[], false), // 180: JGreaterEqualN
    m(false, &[2, 3], &[], false), // 181: JGreaterEqualNLong
    m(false, &[2, 3], &[], false), // 182: JNotGreaterEqualN
    m(false, &[2, 3], &[], false), // 183: JNotGreaterEqualNLong
    m(true, &[2, 3], &[], false), // 184: JEqual
    m(true, &[2, 3], &[], false), // 185: JEqualLong
    m(true, &[2, 3], &[], false), // 186: JNotEqual
    m(true, &[2, 3], &[], false), // 187: JNotEqualLong
    m(false, &[2, 3], &[], false), // 188: JStrictEqual
    m(false, &[2, 3], &[], false), // 189: JStrictEqualLong
    m(false, &[2, 3], &[], false), // 190: JStrictNotEqual
    m(false, &[2, 3], &[], false), // 191: JStrictNotEqualLong
    m(false, &[2], &[1], false), // 192: NewObjectWithBufferAndParent
    m(true, &[], &[1], false),   // 193: NewFastArray
    m(false, &[2], &[1], false), // 194: FastArrayLength
    m(true, &[2, 3], &[1], false), // 195: FastArrayLoad
    m(true, &[1, 2, 3], &[], false), // 196: FastArrayStore
    m(true, &[1, 2], &[], false), // 197: FastArrayPush
    m(true, &[1, 2], &[], false), // 198: FastArrayAppend
    m(false, &[2], &[1], false), // 199: CacheNewObject
    m(true, &[2, 3], &[1], false), // 200: AddS
    m(true, &[2, 3], &[1], false), // 201: PrivateIsIn (op4 is cache_idx, not Reg)
    m(false, &[2], &[1], false), // 202: TypeOfIs
    m(false, &[], &[1], false),  // 203: GetParentEnvironment
    m(false, &[2], &[1], false), // 204: GetClosureEnvironment
    m(false, &[2], &[1], false), // 205: LoadParentNoTraps
    m(false, &[], &[1], false),  // 206: CreateFunctionEnvironment
    m(false, &[], &[1], false),  // 207: CreateTopLevelEnvironment
    m(true, &[2, 4], &[1], false), // 208: GetByIdWithReceiverLong
    m(true, &[1, 2], &[], false), // 209: PutByIdLoose
    m(true, &[1, 2], &[], false), // 210: PutByIdStrict
    m(true, &[1, 2], &[], false), // 211: PutByIdLooseLong
    m(true, &[1, 2], &[], false), // 212: PutByIdStrictLong
    m(true, &[1, 2], &[], false), // 213: TryPutByIdLoose
    m(true, &[1, 2], &[], false), // 214: TryPutByIdStrict
    m(true, &[1, 2], &[], false), // 215: TryPutByIdLooseLong
    m(true, &[1, 2], &[], false), // 216: TryPutByIdStrictLong
    m(false, &[1, 2], &[], false), // 217: PutOwnBySlotIdx
    m(false, &[1, 2], &[], false), // 218: PutOwnBySlotIdxLong
    m(false, &[2], &[1], false), // 219: GetOwnBySlotIdx
    m(false, &[2], &[1], false), // 220: GetOwnBySlotIdxLong
    m(true, &[1, 2], &[], false), // 221: DefineOwnById
    m(true, &[1, 2], &[], false), // 222: DefineOwnByIdLong
    m(true, &[1, 2], &[], false), // 223: DefineOwnByIndex
    m(true, &[1, 2], &[], false), // 224: DefineOwnByIndexL
    m(false, &[1, 2], &[], false), // 225: DefineOwnInDenseArray
    m(false, &[1, 2], &[], false), // 226: DefineOwnInDenseArrayL
    m(true, &[1, 2, 3], &[], false), // 227: DefineOwnByVal
    m(true, &[2], &[1], false),  // 228: GetByIndex
    m(true, &[2, 3, 4], &[1], false), // 229: GetByValWithReceiver
    m(true, &[1, 2, 3], &[], false), // 230: PutByValLoose
    m(true, &[1, 2, 3], &[], false), // 231: PutByValStrict
    m(true, &[1, 2, 3, 4], &[], false), // 232: PutByValWithReceiver
    m(true, &[1, 2, 3], &[], false), // 233: AddOwnPrivateBySym
    m(true, &[2, 4], &[1], false), // 234: GetOwnPrivateBySym
    m(true, &[1, 2, 4], &[], false), // 235: PutOwnPrivateBySym
    m(true, &[1, 2, 3, 4], &[], false), // 236: DefineOwnGetterSetterByVal
    m(true, &[2, 3], &[1], true), // 237: CallWithNewTarget
    m(true, &[2, 3, 4], &[1], false), // 238: CallWithNewTargetLong
    m(true, &[2], &[1], false),  // 239: CallRequire
    m(true, &[2], &[1], false),  // 240: ThrowIfUndefined
    m(true, &[1], &[], false),   // 241: ThrowIfThisInitialized
    m(true, &[3], &[1, 2], false), // 242: CreateBaseClass
    m(true, &[3], &[1, 2], false), // 243: CreateBaseClassLongIndex
    m(true, &[3, 4], &[1, 2], false), // 244: CreateDerivedClass
    m(true, &[3, 4], &[1, 2], false), // 245: CreateDerivedClassLongIndex
    m(true, &[2], &[1], false),  // 246: CreateThisForNew
    m(true, &[2, 3], &[1], false), // 247: CreateThisForSuper
    m(false, &[], &[1], false),  // 248: CreatePrivateName
    m(true, &[2, 3], &[1, 3], false), // 249: GetArgumentsPropByValLoose
    m(true, &[2, 3], &[1, 3], false), // 250: GetArgumentsPropByValStrict
    m(false, &[1], &[1], false), // 251: ReifyArgumentsStrict
    m(false, &[1], &[1], false), // 252: ReifyArgumentsLoose
    m(true, &[2], &[1], false),  // 253: ToPropertyKey
    m(false, &[1], &[], false),  // 254: UIntSwitchImm
    m(false, &[1], &[], false),  // 255: StringSwitchImm
    m(false, &[2], &[1], false), // 256: TypedLoadParent
    m(false, &[2], &[], false),  // 257: JmpTypeOfIs
    m(false, &[3], &[], false),  // 258: JmpBuiltinIs
    m(false, &[3], &[], false),  // 259: JmpBuiltinIsLong
    m(false, &[3], &[], false),  // 260: JmpBuiltinIsNot
    m(false, &[3], &[], false),  // 261: JmpBuiltinIsNotLong
    m(true, &[2], &[1], false),  // 262: NewTypedObjectWithBuffer
    m(true, &[2], &[1], false),  // 263: ToUint32
];

impl RawMnemonic {
    /// Look up the static semantic overlay metadata for this raw mnemonic in `O(1)`.
    #[must_use]
    #[inline]
    pub const fn opcode_meta(self) -> &'static RawOpcodeMeta {
        &RAW_OPCODE_META[self as usize]
    }

    /// Sorted 1-based register operand positions read by this mnemonic in `version`.
    ///
    /// Accounts for the `v84`–`v96` (`reads = &[]`) vs. `v98`–`v99` (`reads = &[2]`)
    /// operand layout change on `CreateEnvironment` and `GetEnvironment`.
    #[must_use]
    #[inline]
    pub const fn reads_in(self, version: HbcVersion) -> &'static [u8] {
        if !version.is_v1() && matches!(self, Self::CreateEnvironment | Self::GetEnvironment) {
            &[]
        } else {
            self.opcode_meta().reads
        }
    }

    /// Compute classification [`HbcOpFlags`] for this raw mnemonic.
    #[must_use]
    pub const fn op_flags(self) -> HbcOpFlags {
        let meta = self.opcode_meta();
        let mut bits = 0u16;
        if meta.may_throw {
            bits |= HbcOpFlags::MAY_THROW.bits();
        }
        let is_jump = self.is_jump() || matches!(self, Self::JmpTypeOfIs);
        if is_jump {
            bits |= HbcOpFlags::IS_JUMP.bits();
        }
        if matches!(
            self,
            Self::Unreachable
                | Self::Ret
                | Self::Throw
                | Self::SwitchImm
                | Self::UIntSwitchImm
                | Self::StringSwitchImm
        ) || (is_jump && !matches!(self, Self::SaveGenerator | Self::SaveGeneratorLong))
        {
            bits |= HbcOpFlags::IS_TERMINATOR.bits();
        }
        if self.is_ret_target() {
            bits |= HbcOpFlags::IS_RET_TARGET.bits();
        }
        if meta.reads_frame_args {
            bits |= HbcOpFlags::READS_FRAME_ARGS.bits();
        }
        if !self.string_id_operands().is_empty() || matches!(self, Self::DefineOwnById) {
            bits |= HbcOpFlags::HAS_STRING_ID.bits();
        }
        if !self.function_id_operands().is_empty()
            || matches!(
                self,
                Self::CreateBaseClass
                    | Self::CreateBaseClassLongIndex
                    | Self::CreateDerivedClass
                    | Self::CreateDerivedClassLongIndex
            )
        {
            bits |= HbcOpFlags::HAS_FUNCTION_ID.bits();
        }
        if !self.bigint_id_operands().is_empty() {
            bits |= HbcOpFlags::HAS_BIGINT_ID.bits();
        }
        HbcOpFlags::from_bits_truncate(bits)
    }
}

impl HbcOp {
    /// Representative [`RawMnemonic`] sharing identical semantic `may_throw` and operand-role flags.
    #[must_use]
    pub const fn representative_mnemonic(&self) -> RawMnemonic {
        match self {
            Self::Unreachable => RawMnemonic::Unreachable,
            Self::NewObjectWithBuffer { .. } => RawMnemonic::NewObjectWithBuffer,
            Self::NewObject { .. } => RawMnemonic::NewObject,
            Self::NewObjectWithParent { .. } => RawMnemonic::NewObjectWithParent,
            Self::NewArrayWithBuffer { .. } => RawMnemonic::NewArrayWithBuffer,
            Self::NewArray { .. } => RawMnemonic::NewArray,
            Self::Mov { .. } => RawMnemonic::Mov,
            Self::Negate { .. } => RawMnemonic::Negate,
            Self::Not { .. } => RawMnemonic::Not,
            Self::BitNot { .. } => RawMnemonic::BitNot,
            Self::TypeOf { .. } => RawMnemonic::TypeOf,
            Self::Eq { .. } => RawMnemonic::Eq,
            Self::StrictEq { .. } => RawMnemonic::StrictEq,
            Self::Neq { .. } => RawMnemonic::Neq,
            Self::StrictNeq { .. } => RawMnemonic::StrictNeq,
            Self::Less { .. } => RawMnemonic::Less,
            Self::LessEq { .. } => RawMnemonic::LessEq,
            Self::Greater { .. } => RawMnemonic::Greater,
            Self::GreaterEq { .. } => RawMnemonic::GreaterEq,
            Self::Add { .. } => RawMnemonic::Add,
            Self::AddN { .. } => RawMnemonic::AddN,
            Self::Mul { .. } => RawMnemonic::Mul,
            Self::MulN { .. } => RawMnemonic::MulN,
            Self::Div { .. } => RawMnemonic::Div,
            Self::DivN { .. } => RawMnemonic::DivN,
            Self::Mod { .. } => RawMnemonic::Mod,
            Self::Sub { .. } => RawMnemonic::Sub,
            Self::SubN { .. } => RawMnemonic::SubN,
            Self::LShift { .. } => RawMnemonic::LShift,
            Self::RShift { .. } => RawMnemonic::RShift,
            Self::URshift { .. } => RawMnemonic::URshift,
            Self::BitAnd { .. } => RawMnemonic::BitAnd,
            Self::BitXor { .. } => RawMnemonic::BitXor,
            Self::BitOr { .. } => RawMnemonic::BitOr,
            Self::Inc { .. } => RawMnemonic::Inc,
            Self::Dec { .. } => RawMnemonic::Dec,
            Self::InstanceOf { .. } => RawMnemonic::InstanceOf,
            Self::IsIn { .. } => RawMnemonic::IsIn,
            Self::GetEnvironment { .. } => RawMnemonic::GetEnvironment,
            Self::StoreToEnvironment { .. } => RawMnemonic::StoreToEnvironment,
            Self::StoreNPToEnvironment { .. } => RawMnemonic::StoreNPToEnvironment,
            Self::LoadFromEnvironment { .. } => RawMnemonic::LoadFromEnvironment,
            Self::GetGlobalObject { .. } => RawMnemonic::GetGlobalObject,
            Self::GetNewTarget { .. } => RawMnemonic::GetNewTarget,
            Self::CreateEnvironment { .. } => RawMnemonic::CreateEnvironment,
            Self::CreateInnerEnvironment { .. } => RawMnemonic::CreateInnerEnvironment,
            Self::DeclareGlobalVar { .. } => RawMnemonic::DeclareGlobalVar,
            Self::ThrowIfHasRestrictedGlobalProperty { .. } => {
                RawMnemonic::ThrowIfHasRestrictedGlobalProperty
            }
            Self::GetById { .. } => RawMnemonic::GetById,
            Self::TryGetById { .. } => RawMnemonic::TryGetById,
            Self::PutById { .. } => RawMnemonic::PutById,
            Self::TryPutById { .. } => RawMnemonic::TryPutById,
            Self::PutNewOwnById { .. } => RawMnemonic::PutNewOwnById,
            Self::PutNewOwnNEById { .. } => RawMnemonic::PutNewOwnNEById,
            Self::PutOwnByIndex { .. } => RawMnemonic::PutOwnByIndex,
            Self::PutOwnByVal { .. } => RawMnemonic::PutOwnByVal,
            Self::DelById { .. } => RawMnemonic::DelById,
            Self::GetByVal { .. } => RawMnemonic::GetByVal,
            Self::PutByVal { .. } => RawMnemonic::PutByVal,
            Self::DelByVal { .. } => RawMnemonic::DelByVal,
            Self::PutOwnGetterSetterByVal { .. } => RawMnemonic::PutOwnGetterSetterByVal,
            Self::GetPNameList { .. } => RawMnemonic::GetPNameList,
            Self::GetNextPName { .. } => RawMnemonic::GetNextPName,
            Self::Call { .. } => RawMnemonic::Call,
            Self::Construct { .. } => RawMnemonic::Construct,
            Self::Call1 { .. } => RawMnemonic::Call1,
            Self::CallDirect { .. } => RawMnemonic::CallDirect,
            Self::Call2 { .. } => RawMnemonic::Call2,
            Self::Call3 { .. } => RawMnemonic::Call3,
            Self::Call4 { .. } => RawMnemonic::Call4,
            Self::CallBuiltin { .. } => RawMnemonic::CallBuiltin,
            Self::GetBuiltinClosure { .. } => RawMnemonic::GetBuiltinClosure,
            Self::Ret { .. } => RawMnemonic::Ret,
            Self::Catch { .. } => RawMnemonic::Catch,
            Self::DirectEval { .. } => RawMnemonic::DirectEval,
            Self::Throw { .. } => RawMnemonic::Throw,
            Self::ThrowIfEmpty { .. } => RawMnemonic::ThrowIfEmpty,
            Self::Debugger => RawMnemonic::Debugger,
            Self::AsyncBreakCheck => RawMnemonic::AsyncBreakCheck,
            Self::ProfilePoint { .. } => RawMnemonic::ProfilePoint,
            Self::CreateClosure { .. } => RawMnemonic::CreateClosure,
            Self::CreateGeneratorClosure { .. } => RawMnemonic::CreateGeneratorClosure,
            Self::CreateAsyncClosure { .. } => RawMnemonic::CreateAsyncClosure,
            Self::CreateThis { .. } => RawMnemonic::CreateThis,
            Self::SelectObject { .. } => RawMnemonic::SelectObject,
            Self::LoadParam { .. } => RawMnemonic::LoadParam,
            Self::LoadConstInt { .. } => RawMnemonic::LoadConstInt,
            Self::LoadConstDouble { .. } => RawMnemonic::LoadConstDouble,
            Self::LoadConstBigInt { .. } => RawMnemonic::LoadConstBigInt,
            Self::LoadConstString { .. } => RawMnemonic::LoadConstString,
            Self::LoadConstEmpty { .. } => RawMnemonic::LoadConstEmpty,
            Self::LoadConstUndefined { .. } => RawMnemonic::LoadConstUndefined,
            Self::LoadConstNull { .. } => RawMnemonic::LoadConstNull,
            Self::LoadConstTrue { .. } => RawMnemonic::LoadConstTrue,
            Self::LoadConstFalse { .. } => RawMnemonic::LoadConstFalse,
            Self::LoadConstZero { .. } => RawMnemonic::LoadConstZero,
            Self::CoerceThisNS { .. } => RawMnemonic::CoerceThisNS,
            Self::LoadThisNS { .. } => RawMnemonic::LoadThisNS,
            Self::ToNumber { .. } => RawMnemonic::ToNumber,
            Self::ToNumeric { .. } => RawMnemonic::ToNumeric,
            Self::ToInt32 { .. } => RawMnemonic::ToInt32,
            Self::AddEmptyString { .. } => RawMnemonic::AddEmptyString,
            Self::GetArgumentsPropByVal { .. } => RawMnemonic::GetArgumentsPropByVal,
            Self::GetArgumentsLength { .. } => RawMnemonic::GetArgumentsLength,
            Self::ReifyArguments { .. } => RawMnemonic::ReifyArguments,
            Self::CreateRegExp { .. } => RawMnemonic::CreateRegExp,
            Self::SwitchImm { .. } => RawMnemonic::SwitchImm,
            Self::StartGenerator => RawMnemonic::StartGenerator,
            Self::ResumeGenerator { .. } => RawMnemonic::ResumeGenerator,
            Self::CompleteGenerator => RawMnemonic::CompleteGenerator,
            Self::CreateGenerator { .. } => RawMnemonic::CreateGenerator,
            Self::IteratorBegin { .. } => RawMnemonic::IteratorBegin,
            Self::IteratorNext { .. } => RawMnemonic::IteratorNext,
            Self::IteratorClose { .. } => RawMnemonic::IteratorClose,
            Self::Jmp { .. } => RawMnemonic::Jmp,
            Self::JmpTrue { .. } => RawMnemonic::JmpTrue,
            Self::JmpFalse { .. } => RawMnemonic::JmpFalse,
            Self::JmpUndefined { .. } => RawMnemonic::JmpUndefined,
            Self::SaveGenerator { .. } => RawMnemonic::SaveGenerator,
            Self::JLess { .. } => RawMnemonic::JLess,
            Self::JNotLess { .. } => RawMnemonic::JNotLess,
            Self::JLessN { .. } => RawMnemonic::JLessN,
            Self::JNotLessN { .. } => RawMnemonic::JNotLessN,
            Self::JLessEqual { .. } => RawMnemonic::JLessEqual,
            Self::JNotLessEqual { .. } => RawMnemonic::JNotLessEqual,
            Self::JLessEqualN { .. } => RawMnemonic::JLessEqualN,
            Self::JNotLessEqualN { .. } => RawMnemonic::JNotLessEqualN,
            Self::JGreater { .. } => RawMnemonic::JGreater,
            Self::JNotGreater { .. } => RawMnemonic::JNotGreater,
            Self::JGreaterN { .. } => RawMnemonic::JGreaterN,
            Self::JNotGreaterN { .. } => RawMnemonic::JNotGreaterN,
            Self::JGreaterEqual { .. } => RawMnemonic::JGreaterEqual,
            Self::JNotGreaterEqual { .. } => RawMnemonic::JNotGreaterEqual,
            Self::JGreaterEqualN { .. } => RawMnemonic::JGreaterEqualN,
            Self::JNotGreaterEqualN { .. } => RawMnemonic::JNotGreaterEqualN,
            Self::JEqual { .. } => RawMnemonic::JEqual,
            Self::JNotEqual { .. } => RawMnemonic::JNotEqual,
            Self::JStrictEqual { .. } => RawMnemonic::JStrictEqual,
            Self::JStrictNotEqual { .. } => RawMnemonic::JStrictNotEqual,
            Self::NewObjectWithBufferV98 { .. } => RawMnemonic::NewObjectWithBuffer,
            Self::NewObjectWithBufferAndParent { .. } => RawMnemonic::NewObjectWithBufferAndParent,
            Self::NewTypedObjectWithBuffer { .. } => RawMnemonic::NewTypedObjectWithBuffer,
            Self::CacheNewObject { .. } => RawMnemonic::CacheNewObject,
            Self::NewFastArray { .. } => RawMnemonic::NewFastArray,
            Self::FastArrayLength { .. } => RawMnemonic::FastArrayLength,
            Self::FastArrayLoad { .. } => RawMnemonic::FastArrayLoad,
            Self::FastArrayStore { .. } => RawMnemonic::FastArrayStore,
            Self::FastArrayPush { .. } => RawMnemonic::FastArrayPush,
            Self::FastArrayAppend { .. } => RawMnemonic::FastArrayAppend,
            Self::AddS { .. } => RawMnemonic::AddS,
            Self::ToUint32 { .. } => RawMnemonic::ToUint32,
            Self::ToPropertyKey { .. } => RawMnemonic::ToPropertyKey,
            Self::TypeOfIs { .. } => RawMnemonic::TypeOfIs,
            Self::GetParentEnvironment { .. } => RawMnemonic::GetParentEnvironment,
            Self::GetEnvironmentV98 { .. } => RawMnemonic::GetEnvironment,
            Self::GetClosureEnvironment { .. } => RawMnemonic::GetClosureEnvironment,
            Self::CreateFunctionEnvironment { .. } => RawMnemonic::CreateFunctionEnvironment,
            Self::CreateTopLevelEnvironment { .. } => RawMnemonic::CreateTopLevelEnvironment,
            Self::CreateEnvironmentV98 { .. } => RawMnemonic::CreateEnvironment,
            Self::LoadParentNoTraps { .. } => RawMnemonic::LoadParentNoTraps,
            Self::TypedLoadParent { .. } => RawMnemonic::TypedLoadParent,
            Self::GetByIdWithReceiver { .. } => RawMnemonic::GetByIdWithReceiverLong,
            Self::PutByIdLoose { .. } => RawMnemonic::PutByIdLoose,
            Self::PutByIdStrict { .. } => RawMnemonic::PutByIdStrict,
            Self::TryPutByIdLoose { .. } => RawMnemonic::TryPutByIdLoose,
            Self::TryPutByIdStrict { .. } => RawMnemonic::TryPutByIdStrict,
            Self::PutOwnBySlotIdx { .. } => RawMnemonic::PutOwnBySlotIdx,
            Self::GetOwnBySlotIdx { .. } => RawMnemonic::GetOwnBySlotIdx,
            Self::DefineOwnById { .. } => RawMnemonic::DefineOwnById,
            Self::DefineOwnByIndex { .. } => RawMnemonic::DefineOwnByIndex,
            Self::DefineOwnInDenseArray { .. } => RawMnemonic::DefineOwnInDenseArray,
            Self::DefineOwnByVal { .. } => RawMnemonic::DefineOwnByVal,
            Self::GetByIndex { .. } => RawMnemonic::GetByIndex,
            Self::GetByValWithReceiver { .. } => RawMnemonic::GetByValWithReceiver,
            Self::PutByValLoose { .. } => RawMnemonic::PutByValLoose,
            Self::PutByValStrict { .. } => RawMnemonic::PutByValStrict,
            Self::PutByValWithReceiver { .. } => RawMnemonic::PutByValWithReceiver,
            Self::DelByValV98 { .. } => RawMnemonic::DelByVal,
            Self::CreatePrivateName { .. } => RawMnemonic::CreatePrivateName,
            Self::PrivateIsIn { .. } => RawMnemonic::PrivateIsIn,
            Self::AddOwnPrivateBySym { .. } => RawMnemonic::AddOwnPrivateBySym,
            Self::GetOwnPrivateBySym { .. } => RawMnemonic::GetOwnPrivateBySym,
            Self::PutOwnPrivateBySym { .. } => RawMnemonic::PutOwnPrivateBySym,
            Self::DefineOwnGetterSetterByVal { .. } => RawMnemonic::DefineOwnGetterSetterByVal,
            Self::CreateBaseClass { .. } => RawMnemonic::CreateBaseClass,
            Self::CreateDerivedClass { .. } => RawMnemonic::CreateDerivedClass,
            Self::CreateThisForNew { .. } => RawMnemonic::CreateThisForNew,
            Self::CreateThisForSuper { .. } => RawMnemonic::CreateThisForSuper,
            Self::CallWithNewTarget { .. } => RawMnemonic::CallWithNewTarget,
            Self::CallWithNewTargetLong { .. } => RawMnemonic::CallWithNewTargetLong,
            Self::CallRequire { .. } => RawMnemonic::CallRequire,
            Self::ThrowIfUndefined { .. } => RawMnemonic::ThrowIfUndefined,
            Self::ThrowIfThisInitialized { .. } => RawMnemonic::ThrowIfThisInitialized,
            Self::GetArgumentsPropByValLoose { .. } => RawMnemonic::GetArgumentsPropByValLoose,
            Self::GetArgumentsPropByValStrict { .. } => RawMnemonic::GetArgumentsPropByValStrict,
            Self::ReifyArgumentsStrict { .. } => RawMnemonic::ReifyArgumentsStrict,
            Self::ReifyArgumentsLoose { .. } => RawMnemonic::ReifyArgumentsLoose,
            Self::UIntSwitchImm { .. } => RawMnemonic::UIntSwitchImm,
            Self::StringSwitchImm { .. } => RawMnemonic::StringSwitchImm,
            Self::JmpTypeOfIs { .. } => RawMnemonic::JmpTypeOfIs,
            Self::JmpBuiltinIs { .. } => RawMnemonic::JmpBuiltinIs,
            Self::JmpBuiltinIsNot { .. } => RawMnemonic::JmpBuiltinIsNot,
        }
    }

    /// Classification [`HbcOpFlags`] for this semantic instruction.
    #[must_use]
    #[inline]
    pub const fn flags(&self) -> HbcOpFlags {
        self.representative_mnemonic().op_flags()
    }

    /// Whether this instruction can throw a JS-catchable exception in the Hermes VM.
    #[must_use]
    #[inline]
    pub const fn may_throw(&self) -> bool {
        self.representative_mnemonic().opcode_meta().may_throw
    }

    /// Resolve the version-specific [`HbcBuiltin`] referenced by `CallBuiltin`,
    /// `GetBuiltinClosure`, `JmpBuiltinIs`, or `JmpBuiltinIsNot`.
    #[must_use]
    #[inline]
    pub const fn resolved_builtin(&self, version: HbcVersion) -> Option<HbcBuiltin> {
        match *self {
            Self::CallBuiltin { builtin_idx, .. }
            | Self::GetBuiltinClosure { builtin_idx, .. }
            | Self::JmpBuiltinIs { builtin_idx, .. }
            | Self::JmpBuiltinIsNot { builtin_idx, .. } => {
                HbcBuiltin::from_index(version, builtin_idx)
            }
            _ => None,
        }
    }
}
