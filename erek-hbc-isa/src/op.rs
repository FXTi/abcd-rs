//! Width-erased semantic `HbcOp`, strongly-typed operand IDs, and `DecodedInst`.

use core::fmt;

use crate::generated::RawMnemonic;

/// Virtual register index (`Reg8` `0..=255`, or `Reg32` on `MovLong`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Reg(pub u32);

impl fmt::Display for Reg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "r{}", self.0)
    }
}

/// Global string table index (`UInt8`, `UInt16`, or `UInt32` on the wire).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StringId(pub u32);

impl fmt::Display for StringId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "s{}", self.0)
    }
}

/// Function table index (`UInt16` or `UInt32` on the wire).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FunctionId(pub u32);

impl fmt::Display for FunctionId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "fn{}", self.0)
    }
}

/// BigInt table index (`UInt16` or `UInt32` on the wire, `v89+`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BigIntId(pub u32);

impl fmt::Display for BigIntId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "bi{}", self.0)
    }
}

/// Compiled `RegExp` table index (`UInt32` on the wire).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RegExpId(pub u32);

impl fmt::Display for RegExpId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "re{}", self.0)
    }
}

/// Resolved target instruction index (`0..insns.len()`) within a decoded/encoded function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Label(pub u32);

impl fmt::Display for Label {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "L{}", self.0)
    }
}

macro_rules! define_hbc_op {
    (
        $(
            $(#[$vmeta:meta])*
            $variant:ident $( { $( $field:ident : $fty:ty = $fdoc:literal ),+ $(,)? } )?
        ),+ $(,)?
    ) => {
        /// Width-erased semantic Meta Hermes bytecode instruction across `v84`–`v96`.
        ///
        /// Register-width (`Mov`/`MovLong`), pool-index-width (`*Short`/`*`/`*Long`/`*L`/`*LongIndex`),
        /// integer-width (`LoadConstUInt8`/`LoadConstInt`), and branch-displacement (`Addr8`/`Addr32`)
        /// opcode pairs collapse into single variants while [`DecodedInst::raw_mnemonic`] preserves
        /// the exact wire mnemonic for lossless `.hasm` disassembly.
        #[derive(Clone, Debug, PartialEq, Eq, Hash)]
        pub enum HbcOp {
            $(
                $(#[$vmeta])*
                $variant $( {
                    $(
                        #[doc = $fdoc]
                        $field: $fty,
                    )+
                } )?,
            )+
        }

        impl HbcOp {
            /// Semantic variant name (width-erased).
            #[must_use]
            pub const fn op_name(&self) -> &'static str {
                match self {
                    $( Self::$variant { .. } => stringify!($variant), )+
                }
            }
        }
    };
}

define_hbc_op! {
    /// Unreachable trap stub (`0x00`).
    Unreachable,
    /// Allocate an object from static key/value literal buffers (`NewObjectWithBuffer[Long]`).
    NewObjectWithBuffer {
        dst: Reg = "Destination register.",
        size_hint: u16 = "Preallocation property count hint.",
        static_elements: u16 = "Number of static key/value pairs.",
        key_buf_idx: u32 = "Byte offset in the object key buffer.",
        val_buf_idx: u32 = "Byte offset in the object value buffer.",
    },
    /// Allocate a new empty plain `Object`.
    NewObject { dst: Reg = "Destination register." },
    /// Allocate a new empty `Object` with `parent` prototype (`null` -> null proto).
    NewObjectWithParent { dst: Reg = "Destination register.", parent: Reg = "Prototype register." },
    /// Allocate an array from the static array literal buffer (`NewArrayWithBuffer[Long]`).
    NewArrayWithBuffer {
        dst: Reg = "Destination register.",
        size_hint: u16 = "Preallocation element count hint.",
        static_elements: u16 = "Number of static elements to copy.",
        array_buf_idx: u32 = "Byte offset in the array literal buffer.",
    },
    /// Allocate a new JS `Array` of `size` length.
    NewArray { dst: Reg = "Destination register.", size: u16 = "Initial array length." },
    /// Copy `src` into `dst` (`Mov` / `MovLong`).
    Mov { dst: Reg = "Destination register.", src: Reg = "Source register." },
    /// Unary numeric negation (`dst = -src`).
    Negate { dst: Reg = "Destination register.", src: Reg = "Operand register." },
    /// Logical boolean negation (`dst = !src`).
    Not { dst: Reg = "Destination register.", src: Reg = "Operand register." },
    /// Bitwise complement (`dst = ~src`).
    BitNot { dst: Reg = "Destination register.", src: Reg = "Operand register." },
    /// JS `typeof` operator (`dst = typeof src`).
    TypeOf { dst: Reg = "Destination register.", src: Reg = "Operand register." },
    /// Abstract equality (`dst = lhs == rhs`).
    Eq { dst: Reg = "Destination register.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Strict equality (`dst = lhs === rhs`).
    StrictEq { dst: Reg = "Destination register.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Abstract inequality (`dst = lhs != rhs`).
    Neq { dst: Reg = "Destination register.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Strict inequality (`dst = lhs !== rhs`).
    StrictNeq { dst: Reg = "Destination register.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Relational less-than (`dst = lhs < rhs`).
    Less { dst: Reg = "Destination register.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Relational less-or-equal (`dst = lhs <= rhs`).
    LessEq { dst: Reg = "Destination register.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Relational greater-than (`dst = lhs > rhs`).
    Greater { dst: Reg = "Destination register.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Relational greater-or-equal (`dst = lhs >= rhs`).
    GreaterEq { dst: Reg = "Destination register.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Generic JS addition or string concatenation (`dst = lhs + rhs`).
    Add { dst: Reg = "Destination register.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Trusted `f64` addition (`dst = lhs + rhs`, skips number check).
    AddN { dst: Reg = "Destination register.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Generic JS multiplication (`dst = lhs * rhs`).
    Mul { dst: Reg = "Destination register.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Trusted `f64` multiplication (`dst = lhs * rhs`, skips number check).
    MulN { dst: Reg = "Destination register.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Generic JS division (`dst = lhs / rhs`).
    Div { dst: Reg = "Destination register.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Trusted `f64` division (`dst = lhs / rhs`, skips number check).
    DivN { dst: Reg = "Destination register.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Generic JS remainder (`dst = lhs % rhs`).
    Mod { dst: Reg = "Destination register.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Generic JS subtraction (`dst = lhs - rhs`).
    Sub { dst: Reg = "Destination register.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Trusted `f64` subtraction (`dst = lhs - rhs`, skips number check).
    SubN { dst: Reg = "Destination register.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Left bitwise shift (`dst = lhs << rhs`).
    LShift { dst: Reg = "Destination register.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Signed right bitwise shift (`dst = lhs >> rhs`).
    RShift { dst: Reg = "Destination register.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Unsigned right bitwise shift (`dst = lhs >>> rhs`).
    URshift { dst: Reg = "Destination register.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Bitwise AND (`dst = lhs & rhs`).
    BitAnd { dst: Reg = "Destination register.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Bitwise XOR (`dst = lhs ^ rhs`).
    BitXor { dst: Reg = "Destination register.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Bitwise OR (`dst = lhs | rhs`).
    BitOr { dst: Reg = "Destination register.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// JS numeric/BigInt increment (`dst = ToNumeric(src) + 1`, `v85+`).
    Inc { dst: Reg = "Destination register.", src: Reg = "Operand register." },
    /// JS numeric/BigInt decrement (`dst = ToNumeric(src) - 1`, `v85+`).
    Dec { dst: Reg = "Destination register.", src: Reg = "Operand register." },
    /// Prototype-chain `instanceof` check (`dst = lhs instanceof rhs`).
    InstanceOf { dst: Reg = "Destination register.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Relational `in` check (`dst = lhs in rhs`).
    IsIn { dst: Reg = "Destination register.", lhs: Reg = "Property key.", rhs: Reg = "Target object." },
    /// Fetch lexical environment `depth` levels up the scope chain (`0` = current).
    GetEnvironment { dst: Reg = "Destination register.", depth: u8 = "Scope chain depth." },
    /// Store `value` into lexical environment `env` at `slot` (`StoreToEnvironment[L]`).
    StoreToEnvironment { env: Reg = "Environment register.", slot: u16 = "Slot index.", value: Reg = "Value register." },
    /// Store non-pointer `value` into lexical environment `env` at `slot` (`StoreNPToEnvironment[L]`).
    StoreNPToEnvironment { env: Reg = "Environment register.", slot: u16 = "Slot index.", value: Reg = "Value register." },
    /// Load slot `slot` from lexical environment `env` (`LoadFromEnvironment[L]`).
    LoadFromEnvironment { dst: Reg = "Destination register.", env: Reg = "Environment register.", slot: u16 = "Slot index." },
    /// Load `globalThis` object into `dst`.
    GetGlobalObject { dst: Reg = "Destination register." },
    /// Load `new.target` from the current call frame into `dst`.
    GetNewTarget { dst: Reg = "Destination register." },
    /// Create a new function-level lexical environment in `dst`.
    CreateEnvironment { dst: Reg = "Destination register." },
    /// Create an inner block lexical environment (`v94+`).
    CreateInnerEnvironment { dst: Reg = "Destination register.", parent: Reg = "Parent environment.", size: u32 = "Number of slots." },
    /// Declare a global `var` property by string ID.
    DeclareGlobalVar { name_id: StringId = "Global identifier string ID." },
    /// Throw `SyntaxError` if `globalThis` has a restricted property named `name_id` (`v94+`).
    ThrowIfHasRestrictedGlobalProperty { name_id: StringId = "Global identifier string ID." },
    /// Named property read (`GetByIdShort` / `GetById` / `GetByIdLong`).
    GetById { dst: Reg = "Destination register.", obj: Reg = "Receiver object.", cache_idx: u8 = "Inline cache slot.", name_id: StringId = "Property name string ID." },
    /// Global/strict named property read throwing `ReferenceError` if missing (`TryGetById[Long]`).
    TryGetById { dst: Reg = "Destination register.", obj: Reg = "Global/receiver object.", cache_idx: u8 = "Inline cache slot.", name_id: StringId = "Property name string ID." },
    /// Named property write (`PutById[Long]`).
    PutById { obj: Reg = "Receiver object.", value: Reg = "Value to store.", cache_idx: u8 = "Inline cache slot.", name_id: StringId = "Property name string ID." },
    /// Global/strict named property write throwing `ReferenceError` if undeclared (`TryPutById[Long]`).
    TryPutById { obj: Reg = "Global/receiver object.", value: Reg = "Value to store.", cache_idx: u8 = "Inline cache slot.", name_id: StringId = "Property name string ID." },
    /// Define a new enumerable own named property (`PutNewOwnByIdShort` / `PutNewOwnById` / `PutNewOwnByIdLong`).
    PutNewOwnById { obj: Reg = "Target object.", value: Reg = "Property value.", name_id: StringId = "Property name string ID." },
    /// Define a new non-enumerable own named property (`PutNewOwnNEById[Long]`).
    PutNewOwnNEById { obj: Reg = "Target object.", value: Reg = "Property value.", name_id: StringId = "Property name string ID." },
    /// Define an enumerable own integer-indexed property (`PutOwnByIndex[L]`).
    PutOwnByIndex { obj: Reg = "Target object.", value: Reg = "Element value.", index: u32 = "Constant array/integer index." },
    /// Define an own computed property (`obj[key] = value`).
    PutOwnByVal { obj: Reg = "Target object.", value: Reg = "Property value.", key: Reg = "Property key.", is_enumerable: bool = "Whether created property is enumerable." },
    /// Delete a named property (`DelById[Long]`).
    DelById { dst: Reg = "Boolean result.", obj: Reg = "Target object.", name_id: StringId = "Property name string ID." },
    /// Computed property read (`dst = obj[key]`).
    GetByVal { dst: Reg = "Destination register.", obj: Reg = "Receiver object.", key: Reg = "Property key." },
    /// Computed property write (`obj[key] = value`).
    PutByVal { obj: Reg = "Receiver object.", key: Reg = "Property key.", value: Reg = "Value to store." },
    /// Computed property delete (`dst = delete obj[key]`).
    DelByVal { dst: Reg = "Boolean result.", obj: Reg = "Target object.", key: Reg = "Property key." },
    /// Define an own getter/setter pair by computed property key.
    PutOwnGetterSetterByVal {
        obj: Reg = "Target object.",
        key: Reg = "Property key.",
        getter: Reg = "Getter closure or undefined.",
        setter: Reg = "Setter closure or undefined.",
        is_enumerable: bool = "Whether created accessor is enumerable.",
    },
    /// Initialize `for..in` property name enumeration over `obj`.
    GetPNameList { prop_list: Reg = "Output property list (or undefined).", obj: Reg = "Enumerated object.", iter_idx: Reg = "Initialized iteration cursor.", list_size: Reg = "Initialized property count." },
    /// Advance `for..in` iterator and produce next property name (`or undefined`).
    GetNextPName { dst: Reg = "Next property name (or undefined).", prop_list: Reg = "Property list register.", obj: Reg = "Enumerated object.", iter_idx: Reg = "In/out iteration cursor.", list_size: Reg = "Property list length." },
    /// Call `callee` with `argc` frame-tail arguments including `this` (`Call[Long]`).
    Call { dst: Reg = "Return value register.", callee: Reg = "Callable register.", argc: u32 = "Argument count including `this`." },
    /// Construct `callee` with `argc` frame-tail arguments including `this` (`Construct[Long]`).
    Construct { dst: Reg = "Constructed return value.", callee: Reg = "Constructor register.", argc: u32 = "Argument count including `this`." },
    /// Call `callee` with 1 inline register argument (`arg0` = `this`).
    Call1 { dst: Reg = "Return value register.", callee: Reg = "Callable register.", arg0: Reg = "Receiver (`this`) argument." },
    /// Direct static call to `func_id` with `argc` frame-tail arguments (`CallDirect[LongIndex]`).
    CallDirect { dst: Reg = "Return value register.", argc: u8 = "Argument count including `this`.", func_id: FunctionId = "Target function ID." },
    /// Call `callee` with 2 inline register arguments (`arg0` = `this`, `arg1`).
    Call2 { dst: Reg = "Return value register.", callee: Reg = "Callable register.", arg0: Reg = "Receiver (`this`) argument.", arg1: Reg = "First explicit argument." },
    /// Call `callee` with 3 inline register arguments (`arg0` = `this`, `arg1`, `arg2`).
    Call3 { dst: Reg = "Return value register.", callee: Reg = "Callable register.", arg0: Reg = "Receiver (`this`) argument.", arg1: Reg = "First explicit argument.", arg2: Reg = "Second explicit argument." },
    /// Call `callee` with 4 inline register arguments (`arg0` = `this`, `arg1`, `arg2`, `arg3`).
    Call4 { dst: Reg = "Return value register.", callee: Reg = "Callable register.", arg0: Reg = "Receiver (`this`) argument.", arg1: Reg = "First explicit argument.", arg2: Reg = "Second explicit argument.", arg3: Reg = "Third explicit argument." },
    /// Call native Hermes builtin `builtin_idx` with `argc` frame-tail count (`CallBuiltin[Long]`).
    CallBuiltin { dst: Reg = "Return value register.", builtin_idx: u8 = "Version-specific builtin index.", argc: u32 = "Argument count including `this`." },
    /// Obtain JS closure for Hermes builtin `builtin_idx`.
    GetBuiltinClosure { dst: Reg = "Destination register.", builtin_idx: u8 = "Version-specific builtin index." },
    /// Return `value` from the current function.
    Ret { value: Reg = "Returned register." },
    /// Catch landing pad writing the active exception into `dst`.
    Catch { dst: Reg = "Caught exception register." },
    /// Direct `eval(eval_text)` (`is_strict` is `None` in `v84`–`v94` and `Some(bool)` in `v96`).
    DirectEval { dst: Reg = "Return value register.", eval_text: Reg = "Source text argument.", is_strict: Option<bool> = "Explicit strict-caller flag (`v96` only)." },
    /// Throw `value` as an exception.
    Throw { value: Reg = "Exception value register." },
    /// Throw `ReferenceError` if `src` is `Empty` (TDZ), else `dst = src`.
    ThrowIfEmpty { dst: Reg = "Destination register.", src: Reg = "Checked register." },
    /// Explicit `debugger;` statement hook.
    Debugger,
    /// Poll runtime async interrupt / timeout check.
    AsyncBreakCheck,
    /// Execution profiler counter point.
    ProfilePoint { point_idx: u16 = "Function-local profile point index." },
    /// Allocate an ordinary JS closure (`CreateClosure[LongIndex]`).
    CreateClosure { dst: Reg = "Destination register.", env: Reg = "Captured environment.", func_id: FunctionId = "Target function ID." },
    /// Allocate a `GeneratorFunction` closure (`CreateGeneratorClosure[LongIndex]`).
    CreateGeneratorClosure { dst: Reg = "Destination register.", env: Reg = "Captured environment.", func_id: FunctionId = "Target function ID." },
    /// Allocate an `AsyncFunction` closure (`CreateAsyncClosure[LongIndex]`).
    CreateAsyncClosure { dst: Reg = "Destination register.", env: Reg = "Captured environment.", func_id: FunctionId = "Target function ID." },
    /// Allocate uninitialized `this` object from `prototype` and `closure` before `Construct`.
    CreateThis { dst: Reg = "Destination register.", prototype: Reg = "Constructor `.prototype`.", closure: Reg = "Constructor callable." },
    /// Select constructor result (`constructed` if Object, else `this_obj`).
    SelectObject { dst: Reg = "Result object register.", this_obj: Reg = "Allocated `this` object.", constructed: Reg = "Constructor return value." },
    /// Load parameter `param_idx` (`0` = `this`, `1..` = explicit formals; `LoadParam[Long]`).
    LoadParam { dst: Reg = "Destination register.", param_idx: u32 = "Parameter slot (`0` = `this`)." },
    /// Load signed 32-bit integer constant (`LoadConstUInt8` / `LoadConstInt`).
    LoadConstInt { dst: Reg = "Destination register.", value: i32 = "Signed 32-bit integer constant." },
    /// Load IEEE-754 `f64` constant stored as exact bit pattern (`N20`).
    LoadConstDouble { dst: Reg = "Destination register.", raw_bits: u64 = "Exact IEEE-754 `f64::to_bits()` pattern." },
    /// Load `BigInt` constant from the `BigInt` pool (`LoadConstBigInt[LongIndex]`, `v89+`).
    LoadConstBigInt { dst: Reg = "Destination register.", bigint_id: BigIntId = "BigInt pool index." },
    /// Load string constant from the string pool (`LoadConstString[LongIndex]`).
    LoadConstString { dst: Reg = "Destination register.", str_id: StringId = "String pool index." },
    /// Load TDZ `Empty` sentinel into `dst`.
    LoadConstEmpty { dst: Reg = "Destination register." },
    /// Load `undefined` into `dst`.
    LoadConstUndefined { dst: Reg = "Destination register." },
    /// Load `null` into `dst`.
    LoadConstNull { dst: Reg = "Destination register." },
    /// Load boolean `true` into `dst`.
    LoadConstTrue { dst: Reg = "Destination register." },
    /// Load boolean `false` into `dst`.
    LoadConstFalse { dst: Reg = "Destination register." },
    /// Load numeric `+0.0` (`0`) into `dst`.
    LoadConstZero { dst: Reg = "Destination register." },
    /// Box primitive / nullish `src` into non-strict `this` object.
    CoerceThisNS { dst: Reg = "Destination register.", src: Reg = "Raw `this` register." },
    /// Load parameter `#0` (`this`) and coerce using non-strict rules.
    LoadThisNS { dst: Reg = "Destination register." },
    /// Convert `src` to `Number` (`dst = ToNumber(src)`).
    ToNumber { dst: Reg = "Destination register.", src: Reg = "Operand register." },
    /// Convert `src` to `Numeric` (`Number` or `BigInt`, `v89+`).
    ToNumeric { dst: Reg = "Destination register.", src: Reg = "Operand register." },
    /// Convert `src` to signed 32-bit integer (`dst = src | 0`).
    ToInt32 { dst: Reg = "Destination register.", src: Reg = "Operand register." },
    /// Convert `src` to `String` as `"" + src`.
    AddEmptyString { dst: Reg = "Destination register.", src: Reg = "Operand register." },
    /// Read `arguments[index]` via lazy arguments register `lazy_reg`.
    GetArgumentsPropByVal { dst: Reg = "Destination register.", index: Reg = "Element key/index.", lazy_reg: Reg = "In/out lazy `arguments` register." },
    /// Read `arguments.length` via lazy arguments register `lazy_reg`.
    GetArgumentsLength { dst: Reg = "Destination register.", lazy_reg: Reg = "Lazy `arguments` register." },
    /// Materialize lazy `arguments` object into `lazy_reg`.
    ReifyArguments { lazy_reg: Reg = "In/out lazy `arguments` register." },
    /// Instantiate a compiled `RegExp` object.
    CreateRegExp { dst: Reg = "Destination register.", pattern_id: StringId = "Pattern string ID.", flags_id: StringId = "Flags string ID.", regexp_id: RegExpId = "Compiled regexp bytecode ID." },
    /// Dense unsigned integer jump-table switch (`SwitchImm`).
    SwitchImm {
        val: Reg = "Discriminant value register.",
        table_offset: u32 = "Raw unaligned byte offset of the jump table from this instruction.",
        default_target: Label = "Resolved `default` target instruction label.",
        min: u32 = "Minimum dense unsigned case value.",
        max: u32 = "Maximum dense unsigned case value (`min <= max`).",
        cases: Vec<(u32, Label)> = "Dense `(case_value, target_label)` entries for `min..=max`.",
    },
    /// Generator entry prologue dispatching to saved resume IP if suspended.
    StartGenerator,
    /// Unpack `.next(v)` / `.return(v)` / `.throw(e)` generator resumption.
    ResumeGenerator { dst: Reg = "Resumed value register.", is_return: Reg = "Boolean `.return()` flag register." },
    /// Mark current generator state as completed.
    CompleteGenerator,
    /// Allocate inner `JSGenerator` instance (`CreateGenerator[LongIndex]`).
    CreateGenerator { dst: Reg = "Destination register.", env: Reg = "Captured environment.", func_id: FunctionId = "Inner generator function ID." },
    /// Open ES6 `for..of` iterator (`source_or_next` is `[in/out]`).
    IteratorBegin { iter_or_idx: Reg = "Output iterator or fast array index.", source_or_next: Reg = "In: iterable; Out: source array or `.next` method." },
    /// Advance ES6 `for..of` iterator (`iter_or_idx` is `[in/out]`).
    IteratorNext { dst: Reg = "Next element value (or undefined).", iter_or_idx: Reg = "In/out iterator or index (undefined when done).", source_or_next: Reg = "Source array or `.next` method." },
    /// Close ES6 iterator via `.return()`.
    IteratorClose { iter_or_idx: Reg = "Iterator or fast index.", ignore_inner_exception: bool = "Whether exceptions from `.return()` are suppressed." },
    /// Unconditional relative jump (`Jmp[Long]`).
    Jmp { target: Label = "Target instruction label." },
    /// Branch to `target` if `ToBoolean(cond)` is `true` (`JmpTrue[Long]`).
    JmpTrue { target: Label = "Target instruction label.", cond: Reg = "Condition register." },
    /// Branch to `target` if `ToBoolean(cond)` is `false` (`JmpFalse[Long]`).
    JmpFalse { target: Label = "Target instruction label.", cond: Reg = "Condition register." },
    /// Branch to `target` if `cond === undefined` (`JmpUndefined[Long]`).
    JmpUndefined { target: Label = "Target instruction label.", cond: Reg = "Tested register." },
    /// Save generator state with resume PC `target` and fall through to `Ret` (`SaveGenerator[Long]`).
    SaveGenerator { target: Label = "Resume target instruction label." },
    /// Branch to `target` if `lhs < rhs` (`JLess[Long]`).
    JLess { target: Label = "Target instruction label.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Branch to `target` if `!(lhs < rhs)` (`JNotLess[Long]`, `NaN`-aware).
    JNotLess { target: Label = "Target instruction label.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Trusted `f64` branch if `lhs < rhs` (`JLessN[Long]`).
    JLessN { target: Label = "Target instruction label.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Trusted `f64` branch if `!(lhs < rhs)` (`JNotLessN[Long]`).
    JNotLessN { target: Label = "Target instruction label.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Branch to `target` if `lhs <= rhs` (`JLessEqual[Long]`).
    JLessEqual { target: Label = "Target instruction label.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Branch to `target` if `!(lhs <= rhs)` (`JNotLessEqual[Long]`, `NaN`-aware).
    JNotLessEqual { target: Label = "Target instruction label.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Trusted `f64` branch if `lhs <= rhs` (`JLessEqualN[Long]`).
    JLessEqualN { target: Label = "Target instruction label.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Trusted `f64` branch if `!(lhs <= rhs)` (`JNotLessEqualN[Long]`).
    JNotLessEqualN { target: Label = "Target instruction label.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Branch to `target` if `lhs > rhs` (`JGreater[Long]`).
    JGreater { target: Label = "Target instruction label.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Branch to `target` if `!(lhs > rhs)` (`JNotGreater[Long]`, `NaN`-aware).
    JNotGreater { target: Label = "Target instruction label.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Trusted `f64` branch if `lhs > rhs` (`JGreaterN[Long]`).
    JGreaterN { target: Label = "Target instruction label.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Trusted `f64` branch if `!(lhs > rhs)` (`JNotGreaterN[Long]`).
    JNotGreaterN { target: Label = "Target instruction label.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Branch to `target` if `lhs >= rhs` (`JGreaterEqual[Long]`).
    JGreaterEqual { target: Label = "Target instruction label.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Branch to `target` if `!(lhs >= rhs)` (`JNotGreaterEqual[Long]`, `NaN`-aware).
    JNotGreaterEqual { target: Label = "Target instruction label.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Trusted `f64` branch if `lhs >= rhs` (`JGreaterEqualN[Long]`).
    JGreaterEqualN { target: Label = "Target instruction label.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Trusted `f64` branch if `!(lhs >= rhs)` (`JNotGreaterEqualN[Long]`).
    JNotGreaterEqualN { target: Label = "Target instruction label.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Branch to `target` if `lhs == rhs` (`JEqual[Long]`).
    JEqual { target: Label = "Target instruction label.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Branch to `target` if `lhs != rhs` (`JNotEqual[Long]`).
    JNotEqual { target: Label = "Target instruction label.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Branch to `target` if `lhs === rhs` (`JStrictEqual[Long]`).
    JStrictEqual { target: Label = "Target instruction label.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
    /// Branch to `target` if `lhs !== rhs` (`JStrictNotEqual[Long]`).
    JStrictNotEqual { target: Label = "Target instruction label.", lhs: Reg = "Left operand.", rhs: Reg = "Right operand." },
}

impl HbcOp {
    /// Construct [`HbcOp::LoadConstDouble`] preserving exact IEEE-754 bits (`-0.0` and `NaN` payloads).
    #[must_use]
    #[inline]
    pub const fn from_double(dst: Reg, value: f64) -> Self {
        Self::LoadConstDouble {
            dst,
            raw_bits: value.to_bits(),
        }
    }

    /// Extract the `f64` value when `self` is [`HbcOp::LoadConstDouble`].
    #[must_use]
    #[inline]
    pub const fn double_value(&self) -> Option<f64> {
        match *self {
            Self::LoadConstDouble { raw_bits, .. } => Some(f64::from_bits(raw_bits)),
            _ => None,
        }
    }

    /// Compare semantic equivalence, ignoring layout-assigned `SwitchImm::table_offset`.
    #[must_use]
    pub fn semantic_eq(&self, other: &Self) -> bool {
        match (self, other) {
            (
                Self::SwitchImm {
                    val: v1,
                    default_target: d1,
                    min: min1,
                    max: max1,
                    cases: c1,
                    ..
                },
                Self::SwitchImm {
                    val: v2,
                    default_target: d2,
                    min: min2,
                    max: max2,
                    cases: c2,
                    ..
                },
            ) => v1 == v2 && d1 == d2 && min1 == min2 && max1 == max2 && c1 == c2,
            _ => self == other,
        }
    }

    /// Visit every resolved [`Label`] referenced by this instruction (`Jmp*`, `SaveGenerator`, `SwitchImm`).
    pub fn for_each_label(&self, mut f: impl FnMut(Label)) {
        match self {
            Self::Jmp { target }
            | Self::JmpTrue { target, .. }
            | Self::JmpFalse { target, .. }
            | Self::JmpUndefined { target, .. }
            | Self::SaveGenerator { target }
            | Self::JLess { target, .. }
            | Self::JNotLess { target, .. }
            | Self::JLessN { target, .. }
            | Self::JNotLessN { target, .. }
            | Self::JLessEqual { target, .. }
            | Self::JNotLessEqual { target, .. }
            | Self::JLessEqualN { target, .. }
            | Self::JNotLessEqualN { target, .. }
            | Self::JGreater { target, .. }
            | Self::JNotGreater { target, .. }
            | Self::JGreaterN { target, .. }
            | Self::JNotGreaterN { target, .. }
            | Self::JGreaterEqual { target, .. }
            | Self::JNotGreaterEqual { target, .. }
            | Self::JGreaterEqualN { target, .. }
            | Self::JNotGreaterEqualN { target, .. }
            | Self::JEqual { target, .. }
            | Self::JNotEqual { target, .. }
            | Self::JStrictEqual { target, .. }
            | Self::JStrictNotEqual { target, .. } => f(*target),
            Self::SwitchImm {
                default_target,
                cases,
                ..
            } => {
                f(*default_target);
                for &(_, lbl) in cases {
                    f(lbl);
                }
            }
            _ => {}
        }
    }

    /// Whether this instruction ends straight-line fallthrough (`Unreachable`, `Ret`, `Throw`, `Jmp`, `SwitchImm`, or conditional `J*`).
    ///
    /// Note: `SaveGenerator` records a generator resume PC and falls through to `Ret`, so it is **not** a block terminator.
    #[must_use]
    pub const fn is_terminator(&self) -> bool {
        matches!(
            self,
            Self::Unreachable
                | Self::Ret { .. }
                | Self::Throw { .. }
                | Self::SwitchImm { .. }
                | Self::Jmp { .. }
                | Self::JmpTrue { .. }
                | Self::JmpFalse { .. }
                | Self::JmpUndefined { .. }
                | Self::JLess { .. }
                | Self::JNotLess { .. }
                | Self::JLessN { .. }
                | Self::JNotLessN { .. }
                | Self::JLessEqual { .. }
                | Self::JNotLessEqual { .. }
                | Self::JLessEqualN { .. }
                | Self::JNotLessEqualN { .. }
                | Self::JGreater { .. }
                | Self::JNotGreater { .. }
                | Self::JGreaterN { .. }
                | Self::JNotGreaterN { .. }
                | Self::JGreaterEqual { .. }
                | Self::JNotGreaterEqual { .. }
                | Self::JGreaterEqualN { .. }
                | Self::JNotGreaterEqualN { .. }
                | Self::JEqual { .. }
                | Self::JNotEqual { .. }
                | Self::JStrictEqual { .. }
                | Self::JStrictNotEqual { .. }
        )
    }
}

/// Decoded Meta Hermes bytecode instruction preserving both wire layout and width-erased [`HbcOp`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct DecodedInst {
    /// Byte offset of this instruction from the start of `CodeSlice::code`.
    pub byte_offset: u32,
    /// Encoded byte length of this instruction (`1 + sum(operand widths)`).
    pub byte_len: u8,
    /// Exact raw opcode byte on the wire (`0x00..=0xFF`).
    pub raw_opcode: u8,
    /// Raw upstream mnemonic (`GetByIdShort` vs `GetById` vs `GetByIdLong`, `Jmp` vs `JmpLong`).
    pub raw_mnemonic: RawMnemonic,
    /// Width-erased semantic instruction with jump targets resolved to instruction [`Label`]s.
    pub op: HbcOp,
}

impl DecodedInst {
    /// Compute the raw signed PC-relative byte displacement for single-target branch/resume
    /// instructions (or `default_target` on `SwitchImm`) against `insns`.
    #[must_use]
    pub fn primary_jump_displacement(&self, insns: &[DecodedInst]) -> Option<i32> {
        let mut first = None;
        self.op.for_each_label(|lbl| {
            if first.is_none() {
                first = Some(lbl);
            }
        });
        let target_inst = insns.get(first?.0 as usize)?;
        let diff = i64::from(target_inst.byte_offset) - i64::from(self.byte_offset);
        i32::try_from(diff).ok()
    }
}
