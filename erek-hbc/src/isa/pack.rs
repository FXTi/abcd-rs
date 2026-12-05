//! Narrowest-width `RawMnemonic` selection and operand packing for non-relaxable `HbcOp`s.

use super::error::IsaError;
use super::generated::{HbcVersion, RawMnemonic};
use super::op::{HbcOp, Label, Reg};
use super::switch::{validate_string_switch_cases, validate_switch_cases};

#[derive(Clone, Copy)]
pub(crate) enum PrepackedKind {
    Fixed {
        bytes: [u8; 16],
        len: u8,
    },
    Jump {
        site_idx: usize,
    },
    FixedAddr32Jump {
        opcode: u8,
        target: Label,
        cond_reg: u8,
        types_mask: u16,
    },
    DenseSwitch {
        opcode: u8,
        val: u8,
    },
    StringSwitch {
        opcode: u8,
        val: u8,
    },
}

#[inline]
pub(crate) fn check_reg8(
    op_name: &'static str,
    field: &'static str,
    reg: Reg,
) -> Result<u8, IsaError> {
    u8::try_from(reg.0).map_err(|_| IsaError::OperandOutOfRange {
        op_name,
        field,
        value: u64::from(reg.0),
        max: u64::from(u8::MAX),
    })
}

#[inline]
pub(crate) fn require_opcode(
    version: HbcVersion,
    mnem: RawMnemonic,
    op_name: &'static str,
) -> Result<u8, IsaError> {
    mnem.raw_opcode_in(version)
        .ok_or(IsaError::UnsupportedInVersion { version, op_name })
}

#[derive(Default)]
struct FixedBuf {
    bytes: [u8; 16],
    len: u8,
}

impl FixedBuf {
    #[inline]
    fn new(op: u8) -> Self {
        let mut b = Self::default();
        b.bytes[0] = op;
        b.len = 1;
        b
    }

    #[inline]
    fn push_u8(&mut self, v: u8) {
        self.bytes[usize::from(self.len)] = v;
        self.len += 1;
    }

    #[inline]
    fn push_u16(&mut self, v: u16) {
        let s = usize::from(self.len);
        self.bytes[s..s + 2].copy_from_slice(&v.to_le_bytes());
        self.len += 2;
    }

    #[inline]
    fn push_u32(&mut self, v: u32) {
        let s = usize::from(self.len);
        self.bytes[s..s + 4].copy_from_slice(&v.to_le_bytes());
        self.len += 4;
    }

    #[inline]
    fn push_u64(&mut self, v: u64) {
        let s = usize::from(self.len);
        self.bytes[s..s + 8].copy_from_slice(&v.to_le_bytes());
        self.len += 8;
    }
}

fn pack_env_store(
    ver: HbcVersion,
    name: &'static str,
    env: Reg,
    slot: u16,
    val: Reg,
    m8: RawMnemonic,
    m16: RawMnemonic,
) -> Result<FixedBuf, IsaError> {
    let (e, v) = (
        check_reg8(name, "env", env)?,
        check_reg8(name, "value", val)?,
    );
    if let Ok(s8) = u8::try_from(slot) {
        let mut b = FixedBuf::new(require_opcode(ver, m8, name)?);
        b.push_u8(e);
        b.push_u8(s8);
        b.push_u8(v);
        Ok(b)
    } else {
        let mut b = FixedBuf::new(require_opcode(ver, m16, name)?);
        b.push_u8(e);
        b.push_u16(slot);
        b.push_u8(v);
        Ok(b)
    }
}

fn pack_ic_id16_32(
    ver: HbcVersion,
    name: &'static str,
    regs: (Reg, Reg),
    cache_idx: u8,
    id: u32,
    mnems: (RawMnemonic, RawMnemonic),
) -> Result<FixedBuf, IsaError> {
    let (a, b_reg) = (
        check_reg8(name, "r0", regs.0)?,
        check_reg8(name, "r1", regs.1)?,
    );
    if let Ok(id16) = u16::try_from(id) {
        let mut b = FixedBuf::new(require_opcode(ver, mnems.0, name)?);
        b.push_u8(a);
        b.push_u8(b_reg);
        b.push_u8(cache_idx);
        b.push_u16(id16);
        Ok(b)
    } else {
        let mut b = FixedBuf::new(require_opcode(ver, mnems.1, name)?);
        b.push_u8(a);
        b.push_u8(b_reg);
        b.push_u8(cache_idx);
        b.push_u32(id);
        Ok(b)
    }
}

fn pack_r2_u16_u32(
    ver: HbcVersion,
    name: &'static str,
    regs: (Reg, Reg),
    id: u32,
    mnems: (RawMnemonic, RawMnemonic),
) -> Result<FixedBuf, IsaError> {
    let (a, b_reg) = (
        check_reg8(name, "r0", regs.0)?,
        check_reg8(name, "r1", regs.1)?,
    );
    if let Ok(id16) = u16::try_from(id) {
        let mut b = FixedBuf::new(require_opcode(ver, mnems.0, name)?);
        b.push_u8(a);
        b.push_u8(b_reg);
        b.push_u16(id16);
        Ok(b)
    } else {
        let mut b = FixedBuf::new(require_opcode(ver, mnems.1, name)?);
        b.push_u8(a);
        b.push_u8(b_reg);
        b.push_u32(id);
        Ok(b)
    }
}

fn pack_r2_u8_u32(
    ver: HbcVersion,
    name: &'static str,
    imm_field: &'static str,
    regs: (Reg, Reg),
    imm: u32,
    mnems: (RawMnemonic, RawMnemonic),
) -> Result<FixedBuf, IsaError> {
    let (a, b_reg) = (
        check_reg8(name, "r0", regs.0)?,
        check_reg8(name, "r1", regs.1)?,
    );
    if let Ok(v8) = u8::try_from(imm) {
        let mut b = FixedBuf::new(require_opcode(ver, mnems.0, name)?);
        b.push_u8(a);
        b.push_u8(b_reg);
        b.push_u8(v8);
        Ok(b)
    } else if let Some(op32) = mnems.1.raw_opcode_in(ver) {
        let mut b = FixedBuf::new(op32);
        b.push_u8(a);
        b.push_u8(b_reg);
        b.push_u32(imm);
        Ok(b)
    } else if mnems.0.raw_opcode_in(ver).is_some() {
        Err(IsaError::OperandOutOfRange {
            op_name: name,
            field: imm_field,
            value: u64::from(imm),
            max: u64::from(u8::MAX),
        })
    } else {
        Err(IsaError::UnsupportedInVersion {
            version: ver,
            op_name: name,
        })
    }
}

fn pack_r1_u16_u32(
    ver: HbcVersion,
    name: &'static str,
    dst: Reg,
    id: u32,
    m16: RawMnemonic,
    m32: RawMnemonic,
) -> Result<FixedBuf, IsaError> {
    let d = check_reg8(name, "dst", dst)?;
    if let Ok(id16) = u16::try_from(id) {
        let mut b = FixedBuf::new(require_opcode(ver, m16, name)?);
        b.push_u8(d);
        b.push_u16(id16);
        Ok(b)
    } else {
        let mut b = FixedBuf::new(require_opcode(ver, m32, name)?);
        b.push_u8(d);
        b.push_u32(id);
        Ok(b)
    }
}

#[inline]
fn require_legacy(ver: HbcVersion, op_name: &'static str) -> Result<(), IsaError> {
    if ver.is_v1() {
        Err(IsaError::UnsupportedInVersion {
            version: ver,
            op_name,
        })
    } else {
        Ok(())
    }
}

#[inline]
fn require_v1(ver: HbcVersion, op_name: &'static str) -> Result<(), IsaError> {
    if ver.is_v1() {
        Ok(())
    } else {
        Err(IsaError::UnsupportedInVersion {
            version: ver,
            op_name,
        })
    }
}

/// Pack a non-relaxable instruction at its narrowest valid width for `ver`.
pub(crate) fn pack_non_branch(
    ver: HbcVersion,
    op: &HbcOp,
    n: usize,
) -> Result<(PrepackedKind, u8), IsaError> {
    let name = op.op_name();
    macro_rules! r8 {
        ($f:literal, $r:expr) => {
            check_reg8(name, $f, *$r)?
        };
    }
    macro_rules! op_byte {
        ($m:ident) => {
            require_opcode(ver, RawMnemonic::$m, name)?
        };
    }
    macro_rules! f1 {
        ($m:ident, $r:expr) => {{
            let mut b = FixedBuf::new(op_byte!($m));
            b.push_u8(r8!("dst", $r));
            b
        }};
    }
    macro_rules! f2 {
        ($m:ident, $r1:expr, $r2:expr) => {{
            let mut b = FixedBuf::new(op_byte!($m));
            b.push_u8(r8!("r0", $r1));
            b.push_u8(r8!("r1", $r2));
            b
        }};
    }
    macro_rules! f3 {
        ($m:ident, $r1:expr, $r2:expr, $r3:expr) => {{
            let mut b = FixedBuf::new(op_byte!($m));
            b.push_u8(r8!("r0", $r1));
            b.push_u8(r8!("r1", $r2));
            b.push_u8(r8!("r2", $r3));
            b
        }};
    }
    macro_rules! ic_id {
        ($r0:expr, $r1:expr, $c:expr, $id:expr, $m16:ident, $m32:ident) => {
            pack_ic_id16_32(
                ver,
                name,
                (*$r0, *$r1),
                *$c,
                $id.0,
                (RawMnemonic::$m16, RawMnemonic::$m32),
            )?
        };
    }
    macro_rules! r2_id {
        ($r0:expr, $r1:expr, $id:expr, $m16:ident, $m32:ident) => {
            pack_r2_u16_u32(
                ver,
                name,
                (*$r0, *$r1),
                $id.0,
                (RawMnemonic::$m16, RawMnemonic::$m32),
            )?
        };
    }

    let buf = match op {
        HbcOp::Unreachable => FixedBuf::new(op_byte!(Unreachable)),
        HbcOp::NewObjectWithBuffer {
            dst,
            size_hint,
            static_elements,
            key_buf_idx,
            val_buf_idx,
        } => {
            require_legacy(ver, name)?;
            let d = r8!("dst", dst);
            if let (Ok(k16), Ok(v16)) = (u16::try_from(*key_buf_idx), u16::try_from(*val_buf_idx)) {
                let mut b = FixedBuf::new(op_byte!(NewObjectWithBuffer));
                b.push_u8(d);
                b.push_u16(*size_hint);
                b.push_u16(*static_elements);
                b.push_u16(k16);
                b.push_u16(v16);
                b
            } else {
                let mut b = FixedBuf::new(op_byte!(NewObjectWithBufferLong));
                b.push_u8(d);
                b.push_u16(*size_hint);
                b.push_u16(*static_elements);
                b.push_u32(*key_buf_idx);
                b.push_u32(*val_buf_idx);
                b
            }
        }
        HbcOp::NewObjectWithBufferV98 {
            dst,
            shape_id,
            val_buf_idx,
        } => {
            require_v1(ver, name)?;
            let d = r8!("dst", dst);
            if let (Ok(s16), Ok(v16)) = (u16::try_from(shape_id.0), u16::try_from(*val_buf_idx)) {
                let mut b = FixedBuf::new(op_byte!(NewObjectWithBuffer));
                b.push_u8(d);
                b.push_u16(s16);
                b.push_u16(v16);
                b
            } else {
                let mut b = FixedBuf::new(op_byte!(NewObjectWithBufferLong));
                b.push_u8(d);
                b.push_u32(shape_id.0);
                b.push_u32(*val_buf_idx);
                b
            }
        }
        HbcOp::NewObjectWithBufferAndParent {
            dst,
            parent,
            shape_id,
            val_buf_idx,
        } => {
            let mut b = f2!(NewObjectWithBufferAndParent, dst, parent);
            b.push_u32(shape_id.0);
            b.push_u32(*val_buf_idx);
            b
        }
        HbcOp::NewTypedObjectWithBuffer {
            dst,
            parent,
            shape_id,
            val_buf_idx,
            non_enumerable,
        } => {
            let mut b = f2!(NewTypedObjectWithBuffer, dst, parent);
            b.push_u32(shape_id.0);
            b.push_u32(*val_buf_idx);
            b.push_u8(*non_enumerable);
            b
        }
        HbcOp::CacheNewObject {
            dst,
            constructor,
            keys_shape_id,
            cache_idx,
        } => {
            let mut b = f2!(CacheNewObject, dst, constructor);
            b.push_u32(keys_shape_id.0);
            b.push_u8(*cache_idx);
            b
        }
        HbcOp::NewObject { dst } => f1!(NewObject, dst),
        HbcOp::NewObjectWithParent { dst, parent } => f2!(NewObjectWithParent, dst, parent),
        HbcOp::NewArrayWithBuffer {
            dst,
            size_hint,
            static_elements,
            array_buf_idx,
        } => {
            let d = r8!("dst", dst);
            if let Ok(a16) = u16::try_from(*array_buf_idx) {
                let mut b = FixedBuf::new(op_byte!(NewArrayWithBuffer));
                b.push_u8(d);
                b.push_u16(*size_hint);
                b.push_u16(*static_elements);
                b.push_u16(a16);
                b
            } else {
                let mut b = FixedBuf::new(op_byte!(NewArrayWithBufferLong));
                b.push_u8(d);
                b.push_u16(*size_hint);
                b.push_u16(*static_elements);
                b.push_u32(*array_buf_idx);
                b
            }
        }
        HbcOp::NewArray { dst, size } => {
            let mut b = f1!(NewArray, dst);
            b.push_u16(*size);
            b
        }
        HbcOp::NewFastArray { dst, size } => {
            let mut b = f1!(NewFastArray, dst);
            b.push_u16(*size);
            b
        }
        HbcOp::FastArrayLength { dst, array } => f2!(FastArrayLength, dst, array),
        HbcOp::FastArrayLoad { dst, array, index } => f3!(FastArrayLoad, dst, array, index),
        HbcOp::FastArrayStore {
            array,
            index,
            value,
        } => f3!(FastArrayStore, array, index, value),
        HbcOp::FastArrayPush { array, value } => f2!(FastArrayPush, array, value),
        HbcOp::FastArrayAppend {
            dst_array,
            src_array,
        } => f2!(FastArrayAppend, dst_array, src_array),
        HbcOp::Mov { dst, src } => {
            if let (Ok(d8), Ok(s8)) = (u8::try_from(dst.0), u8::try_from(src.0)) {
                let mut b = FixedBuf::new(op_byte!(Mov));
                b.push_u8(d8);
                b.push_u8(s8);
                b
            } else {
                let mut b = FixedBuf::new(op_byte!(MovLong));
                b.push_u32(dst.0);
                b.push_u32(src.0);
                b
            }
        }
        HbcOp::Negate { dst, src } => f2!(Negate, dst, src),
        HbcOp::Not { dst, src } => f2!(Not, dst, src),
        HbcOp::BitNot { dst, src } => f2!(BitNot, dst, src),
        HbcOp::TypeOf { dst, src } => f2!(TypeOf, dst, src),
        HbcOp::TypeOfIs {
            dst,
            src,
            types_mask,
        } => {
            let mut b = f2!(TypeOfIs, dst, src);
            b.push_u16(*types_mask);
            b
        }
        HbcOp::Eq { dst, lhs, rhs } => f3!(Eq, dst, lhs, rhs),
        HbcOp::StrictEq { dst, lhs, rhs } => f3!(StrictEq, dst, lhs, rhs),
        HbcOp::Neq { dst, lhs, rhs } => f3!(Neq, dst, lhs, rhs),
        HbcOp::StrictNeq { dst, lhs, rhs } => f3!(StrictNeq, dst, lhs, rhs),
        HbcOp::Less { dst, lhs, rhs } => f3!(Less, dst, lhs, rhs),
        HbcOp::LessEq { dst, lhs, rhs } => f3!(LessEq, dst, lhs, rhs),
        HbcOp::Greater { dst, lhs, rhs } => f3!(Greater, dst, lhs, rhs),
        HbcOp::GreaterEq { dst, lhs, rhs } => f3!(GreaterEq, dst, lhs, rhs),
        HbcOp::Add { dst, lhs, rhs } => f3!(Add, dst, lhs, rhs),
        HbcOp::AddN { dst, lhs, rhs } => f3!(AddN, dst, lhs, rhs),
        HbcOp::AddS { dst, lhs, rhs } => f3!(AddS, dst, lhs, rhs),
        HbcOp::Mul { dst, lhs, rhs } => f3!(Mul, dst, lhs, rhs),
        HbcOp::MulN { dst, lhs, rhs } => f3!(MulN, dst, lhs, rhs),
        HbcOp::Div { dst, lhs, rhs } => f3!(Div, dst, lhs, rhs),
        HbcOp::DivN { dst, lhs, rhs } => f3!(DivN, dst, lhs, rhs),
        HbcOp::Mod { dst, lhs, rhs } => f3!(Mod, dst, lhs, rhs),
        HbcOp::Sub { dst, lhs, rhs } => f3!(Sub, dst, lhs, rhs),
        HbcOp::SubN { dst, lhs, rhs } => f3!(SubN, dst, lhs, rhs),
        HbcOp::LShift { dst, lhs, rhs } => f3!(LShift, dst, lhs, rhs),
        HbcOp::RShift { dst, lhs, rhs } => f3!(RShift, dst, lhs, rhs),
        HbcOp::URshift { dst, lhs, rhs } => f3!(URshift, dst, lhs, rhs),
        HbcOp::BitAnd { dst, lhs, rhs } => f3!(BitAnd, dst, lhs, rhs),
        HbcOp::BitXor { dst, lhs, rhs } => f3!(BitXor, dst, lhs, rhs),
        HbcOp::BitOr { dst, lhs, rhs } => f3!(BitOr, dst, lhs, rhs),
        HbcOp::Inc { dst, src } => f2!(Inc, dst, src),
        HbcOp::Dec { dst, src } => f2!(Dec, dst, src),
        HbcOp::InstanceOf { dst, lhs, rhs } => f3!(InstanceOf, dst, lhs, rhs),
        HbcOp::IsIn { dst, lhs, rhs } => f3!(IsIn, dst, lhs, rhs),
        HbcOp::PrivateIsIn {
            dst,
            sym,
            obj,
            cache_idx,
        } => {
            let mut b = f3!(PrivateIsIn, dst, sym, obj);
            b.push_u8(*cache_idx);
            b
        }
        HbcOp::GetParentEnvironment { dst, level } => {
            let mut b = f1!(GetParentEnvironment, dst);
            b.push_u8(*level);
            b
        }
        HbcOp::GetEnvironment { dst, depth } => {
            require_legacy(ver, name)?;
            let mut b = f1!(GetEnvironment, dst);
            b.push_u8(*depth);
            b
        }
        HbcOp::GetEnvironmentV98 { dst, env, level } => {
            require_v1(ver, name)?;
            let mut b = f2!(GetEnvironment, dst, env);
            b.push_u8(*level);
            b
        }
        HbcOp::GetClosureEnvironment { dst, closure } => f2!(GetClosureEnvironment, dst, closure),
        HbcOp::StoreToEnvironment { env, slot, value } => pack_env_store(
            ver,
            name,
            *env,
            *slot,
            *value,
            RawMnemonic::StoreToEnvironment,
            RawMnemonic::StoreToEnvironmentL,
        )?,
        HbcOp::StoreNPToEnvironment { env, slot, value } => pack_env_store(
            ver,
            name,
            *env,
            *slot,
            *value,
            RawMnemonic::StoreNPToEnvironment,
            RawMnemonic::StoreNPToEnvironmentL,
        )?,
        HbcOp::LoadFromEnvironment { dst, env, slot } => {
            if let Ok(s8) = u8::try_from(*slot) {
                let mut b = f2!(LoadFromEnvironment, dst, env);
                b.push_u8(s8);
                b
            } else {
                let mut b = f2!(LoadFromEnvironmentL, dst, env);
                b.push_u16(*slot);
                b
            }
        }
        HbcOp::GetGlobalObject { dst } => f1!(GetGlobalObject, dst),
        HbcOp::GetNewTarget { dst } => f1!(GetNewTarget, dst),
        HbcOp::LoadParentNoTraps { dst, obj } => f2!(LoadParentNoTraps, dst, obj),
        HbcOp::TypedLoadParent { dst, obj } => f2!(TypedLoadParent, dst, obj),
        HbcOp::CreateFunctionEnvironment { dst, size } => {
            let mut b = f1!(CreateFunctionEnvironment, dst);
            b.push_u8(*size);
            b
        }
        HbcOp::CreateTopLevelEnvironment { dst, size } => {
            let mut b = f1!(CreateTopLevelEnvironment, dst);
            b.push_u32(*size);
            b
        }
        HbcOp::CreateEnvironment { dst } => {
            require_legacy(ver, name)?;
            f1!(CreateEnvironment, dst)
        }
        HbcOp::CreateEnvironmentV98 {
            dst,
            parent_env,
            size,
        } => {
            require_v1(ver, name)?;
            let mut b = f2!(CreateEnvironment, dst, parent_env);
            b.push_u32(*size);
            b
        }
        HbcOp::CreateInnerEnvironment { dst, parent, size } => {
            let mut b = f2!(CreateInnerEnvironment, dst, parent);
            b.push_u32(*size);
            b
        }
        HbcOp::DeclareGlobalVar { name_id } => {
            let mut b = FixedBuf::new(op_byte!(DeclareGlobalVar));
            b.push_u32(name_id.0);
            b
        }
        HbcOp::ThrowIfHasRestrictedGlobalProperty { name_id } => {
            let mut b = FixedBuf::new(op_byte!(ThrowIfHasRestrictedGlobalProperty));
            b.push_u32(name_id.0);
            b
        }
        HbcOp::GetById {
            dst,
            obj,
            cache_idx,
            name_id,
        } => {
            if let Ok(id8) = u8::try_from(name_id.0) {
                let mut b = f2!(GetByIdShort, dst, obj);
                b.push_u8(*cache_idx);
                b.push_u8(id8);
                b
            } else {
                ic_id!(dst, obj, cache_idx, name_id, GetById, GetByIdLong)
            }
        }
        HbcOp::GetByIdWithReceiver {
            dst,
            obj,
            cache_idx,
            receiver,
            name_id,
        } => {
            let mut b = f2!(GetByIdWithReceiverLong, dst, obj);
            b.push_u8(*cache_idx);
            b.push_u8(r8!("receiver", receiver));
            b.push_u32(name_id.0);
            b
        }
        HbcOp::TryGetById {
            dst,
            obj,
            cache_idx,
            name_id,
        } => ic_id!(dst, obj, cache_idx, name_id, TryGetById, TryGetByIdLong),
        HbcOp::PutById {
            obj,
            value,
            cache_idx,
            name_id,
        } => ic_id!(obj, value, cache_idx, name_id, PutById, PutByIdLong),
        HbcOp::PutByIdLoose {
            obj,
            value,
            cache_idx,
            name_id,
        } => ic_id!(
            obj,
            value,
            cache_idx,
            name_id,
            PutByIdLoose,
            PutByIdLooseLong
        ),
        HbcOp::PutByIdStrict {
            obj,
            value,
            cache_idx,
            name_id,
        } => ic_id!(
            obj,
            value,
            cache_idx,
            name_id,
            PutByIdStrict,
            PutByIdStrictLong
        ),
        HbcOp::TryPutById {
            obj,
            value,
            cache_idx,
            name_id,
        } => ic_id!(obj, value, cache_idx, name_id, TryPutById, TryPutByIdLong),
        HbcOp::TryPutByIdLoose {
            obj,
            value,
            cache_idx,
            name_id,
        } => ic_id!(
            obj,
            value,
            cache_idx,
            name_id,
            TryPutByIdLoose,
            TryPutByIdLooseLong
        ),
        HbcOp::TryPutByIdStrict {
            obj,
            value,
            cache_idx,
            name_id,
        } => ic_id!(
            obj,
            value,
            cache_idx,
            name_id,
            TryPutByIdStrict,
            TryPutByIdStrictLong
        ),
        HbcOp::PutOwnBySlotIdx {
            obj,
            value,
            slot_idx,
        } => pack_r2_u8_u32(
            ver,
            name,
            "slot_idx",
            (*obj, *value),
            *slot_idx,
            (
                RawMnemonic::PutOwnBySlotIdx,
                RawMnemonic::PutOwnBySlotIdxLong,
            ),
        )?,
        HbcOp::GetOwnBySlotIdx { dst, obj, slot_idx } => pack_r2_u8_u32(
            ver,
            name,
            "slot_idx",
            (*dst, *obj),
            *slot_idx,
            (
                RawMnemonic::GetOwnBySlotIdx,
                RawMnemonic::GetOwnBySlotIdxLong,
            ),
        )?,
        HbcOp::DefineOwnById {
            obj,
            value,
            cache_idx,
            name_id,
        } => ic_id!(
            obj,
            value,
            cache_idx,
            name_id,
            DefineOwnById,
            DefineOwnByIdLong
        ),
        HbcOp::DefineOwnByIndex { obj, value, index } => pack_r2_u8_u32(
            ver,
            name,
            "index",
            (*obj, *value),
            *index,
            (
                RawMnemonic::DefineOwnByIndex,
                RawMnemonic::DefineOwnByIndexL,
            ),
        )?,
        HbcOp::DefineOwnInDenseArray {
            array,
            value,
            index,
        } => {
            if let Ok(idx8) = u8::try_from(*index) {
                let mut b = f2!(DefineOwnInDenseArray, array, value);
                b.push_u8(idx8);
                b
            } else {
                let mut b = f2!(DefineOwnInDenseArrayL, array, value);
                b.push_u16(*index);
                b
            }
        }
        HbcOp::DefineOwnByVal {
            obj,
            value,
            key,
            enumerable,
        } => {
            let mut b = f3!(DefineOwnByVal, obj, value, key);
            b.push_u8(*enumerable);
            b
        }
        HbcOp::PutNewOwnById {
            obj,
            value,
            name_id,
        } => {
            if let Ok(id8) = u8::try_from(name_id.0) {
                let mut b = f2!(PutNewOwnByIdShort, obj, value);
                b.push_u8(id8);
                b
            } else {
                r2_id!(obj, value, name_id, PutNewOwnById, PutNewOwnByIdLong)
            }
        }
        HbcOp::PutNewOwnNEById {
            obj,
            value,
            name_id,
        } => r2_id!(obj, value, name_id, PutNewOwnNEById, PutNewOwnNEByIdLong),
        HbcOp::PutOwnByIndex { obj, value, index } => pack_r2_u8_u32(
            ver,
            name,
            "index",
            (*obj, *value),
            *index,
            (RawMnemonic::PutOwnByIndex, RawMnemonic::PutOwnByIndexL),
        )?,
        HbcOp::PutOwnByVal {
            obj,
            value,
            key,
            is_enumerable,
        } => {
            let mut b = f3!(PutOwnByVal, obj, value, key);
            b.push_u8(u8::from(*is_enumerable));
            b
        }
        HbcOp::DelById { dst, obj, name_id } => {
            r2_id!(dst, obj, name_id, DelById, DelByIdLong)
        }
        HbcOp::GetByVal { dst, obj, key } => f3!(GetByVal, dst, obj, key),
        HbcOp::GetByIndex { dst, obj, index } => {
            let mut b = f2!(GetByIndex, dst, obj);
            b.push_u8(*index);
            b
        }
        HbcOp::GetByValWithReceiver {
            dst,
            obj,
            key,
            receiver,
        } => {
            let mut b = f3!(GetByValWithReceiver, dst, obj, key);
            b.push_u8(r8!("receiver", receiver));
            b
        }
        HbcOp::PutByVal { obj, key, value } => f3!(PutByVal, obj, key, value),
        HbcOp::PutByValLoose { obj, key, value } => f3!(PutByValLoose, obj, key, value),
        HbcOp::PutByValStrict { obj, key, value } => f3!(PutByValStrict, obj, key, value),
        HbcOp::PutByValWithReceiver {
            obj,
            key,
            value,
            receiver,
            is_strict,
        } => {
            let mut b = f3!(PutByValWithReceiver, obj, key, value);
            b.push_u8(r8!("receiver", receiver));
            b.push_u8(*is_strict);
            b
        }
        HbcOp::DelByVal { dst, obj, key } => {
            require_legacy(ver, name)?;
            f3!(DelByVal, dst, obj, key)
        }
        HbcOp::DelByValV98 {
            dst,
            obj,
            key,
            is_strict,
        } => {
            require_v1(ver, name)?;
            let mut b = f3!(DelByVal, dst, obj, key);
            b.push_u8(*is_strict);
            b
        }
        HbcOp::AddOwnPrivateBySym { obj, value, sym } => f3!(AddOwnPrivateBySym, obj, value, sym),
        HbcOp::GetOwnPrivateBySym {
            dst,
            obj,
            cache_idx,
            sym,
        } => {
            let mut b = f2!(GetOwnPrivateBySym, dst, obj);
            b.push_u8(*cache_idx);
            b.push_u8(r8!("sym", sym));
            b
        }
        HbcOp::PutOwnPrivateBySym {
            obj,
            value,
            cache_idx,
            sym,
        } => {
            let mut b = f2!(PutOwnPrivateBySym, obj, value);
            b.push_u8(*cache_idx);
            b.push_u8(r8!("sym", sym));
            b
        }
        HbcOp::PutOwnGetterSetterByVal {
            obj,
            key,
            getter,
            setter,
            is_enumerable,
        } => {
            let mut b = f3!(PutOwnGetterSetterByVal, obj, key, getter);
            b.push_u8(r8!("setter", setter));
            b.push_u8(u8::from(*is_enumerable));
            b
        }
        HbcOp::DefineOwnGetterSetterByVal {
            obj,
            key,
            getter,
            setter,
            enumerable,
        } => {
            let mut b = f3!(DefineOwnGetterSetterByVal, obj, key, getter);
            b.push_u8(r8!("setter", setter));
            b.push_u8(*enumerable);
            b
        }
        HbcOp::GetPNameList {
            prop_list,
            obj,
            iter_idx,
            list_size,
        } => {
            let mut b = f3!(GetPNameList, prop_list, obj, iter_idx);
            b.push_u8(r8!("list_size", list_size));
            b
        }
        HbcOp::GetNextPName {
            dst,
            prop_list,
            obj,
            iter_idx,
            list_size,
        } => {
            let mut b = f3!(GetNextPName, dst, prop_list, obj);
            b.push_u8(r8!("iter_idx", iter_idx));
            b.push_u8(r8!("list_size", list_size));
            b
        }
        HbcOp::Call { dst, callee, argc } => pack_r2_u8_u32(
            ver,
            name,
            "argc",
            (*dst, *callee),
            *argc,
            (RawMnemonic::Call, RawMnemonic::CallLong),
        )?,
        HbcOp::Construct { dst, callee, argc } => pack_r2_u8_u32(
            ver,
            name,
            "argc",
            (*dst, *callee),
            *argc,
            (RawMnemonic::Construct, RawMnemonic::ConstructLong),
        )?,
        HbcOp::Call1 { dst, callee, arg0 } => f3!(Call1, dst, callee, arg0),
        HbcOp::CallWithNewTarget {
            dst,
            callee,
            new_target,
            argc,
        } => {
            let mut b = f3!(CallWithNewTarget, dst, callee, new_target);
            b.push_u8(*argc);
            b
        }
        HbcOp::CallWithNewTargetLong {
            dst,
            callee,
            new_target,
            argc_reg,
        } => {
            let mut b = f3!(CallWithNewTargetLong, dst, callee, new_target);
            b.push_u8(r8!("argc_reg", argc_reg));
            b
        }
        HbcOp::CallRequire {
            dst,
            callee,
            mod_idx,
        } => {
            let mut b = f2!(CallRequire, dst, callee);
            b.push_u32(*mod_idx);
            b
        }
        HbcOp::CallDirect { dst, argc, func_id } => {
            let d = r8!("dst", dst);
            if let Ok(f16) = u16::try_from(func_id.0) {
                let mut b = FixedBuf::new(op_byte!(CallDirect));
                b.push_u8(d);
                b.push_u8(*argc);
                b.push_u16(f16);
                b
            } else {
                let mut b = FixedBuf::new(op_byte!(CallDirectLongIndex));
                b.push_u8(d);
                b.push_u8(*argc);
                b.push_u32(func_id.0);
                b
            }
        }
        HbcOp::Call2 {
            dst,
            callee,
            arg0,
            arg1,
        } => {
            let mut b = f3!(Call2, dst, callee, arg0);
            b.push_u8(r8!("arg1", arg1));
            b
        }
        HbcOp::Call3 {
            dst,
            callee,
            arg0,
            arg1,
            arg2,
        } => {
            let mut b = f3!(Call3, dst, callee, arg0);
            b.push_u8(r8!("arg1", arg1));
            b.push_u8(r8!("arg2", arg2));
            b
        }
        HbcOp::Call4 {
            dst,
            callee,
            arg0,
            arg1,
            arg2,
            arg3,
        } => {
            let mut b = f3!(Call4, dst, callee, arg0);
            b.push_u8(r8!("arg1", arg1));
            b.push_u8(r8!("arg2", arg2));
            b.push_u8(r8!("arg3", arg3));
            b
        }
        HbcOp::CallBuiltin {
            dst,
            builtin_idx,
            argc,
        } => {
            let d = r8!("dst", dst);
            if let Ok(a8) = u8::try_from(*argc) {
                let mut b = FixedBuf::new(op_byte!(CallBuiltin));
                b.push_u8(d);
                b.push_u8(*builtin_idx);
                b.push_u8(a8);
                b
            } else {
                let mut b = FixedBuf::new(op_byte!(CallBuiltinLong));
                b.push_u8(d);
                b.push_u8(*builtin_idx);
                b.push_u32(*argc);
                b
            }
        }
        HbcOp::GetBuiltinClosure { dst, builtin_idx } => {
            let mut b = f1!(GetBuiltinClosure, dst);
            b.push_u8(*builtin_idx);
            b
        }
        HbcOp::Ret { value } => f1!(Ret, value),
        HbcOp::Catch { dst } => f1!(Catch, dst),
        HbcOp::DirectEval {
            dst,
            eval_text,
            is_strict,
        } => {
            let sig = RawMnemonic::DirectEval.operand_types(ver).ok_or(
                IsaError::UnsupportedInVersion {
                    version: ver,
                    op_name: name,
                },
            )?;
            let mut b = f2!(DirectEval, dst, eval_text);
            if sig.len() == 3 {
                let strict = is_strict.ok_or(IsaError::UnsupportedInVersion {
                    version: ver,
                    op_name: "DirectEval(missing is_strict for v96+)",
                })?;
                b.push_u8(u8::from(strict));
            } else if is_strict.is_some() {
                return Err(IsaError::UnsupportedInVersion {
                    version: ver,
                    op_name: "DirectEval(is_strict requires v96+)",
                });
            }
            b
        }
        HbcOp::Throw { value } => f1!(Throw, value),
        HbcOp::ThrowIfEmpty { dst, src } => f2!(ThrowIfEmpty, dst, src),
        HbcOp::ThrowIfUndefined { dst, src } => f2!(ThrowIfUndefined, dst, src),
        HbcOp::ThrowIfThisInitialized { checked_this } => f1!(ThrowIfThisInitialized, checked_this),
        HbcOp::Debugger => FixedBuf::new(op_byte!(Debugger)),
        HbcOp::AsyncBreakCheck => FixedBuf::new(op_byte!(AsyncBreakCheck)),
        HbcOp::ProfilePoint { point_idx } => {
            let mut b = FixedBuf::new(op_byte!(ProfilePoint));
            b.push_u16(*point_idx);
            b
        }
        HbcOp::CreateBaseClass {
            dst_closure,
            dst_home_obj,
            env,
            func_id,
        } => {
            if let Ok(f16) = u16::try_from(func_id.0) {
                let mut b = f3!(CreateBaseClass, dst_closure, dst_home_obj, env);
                b.push_u16(f16);
                b
            } else {
                let mut b = f3!(CreateBaseClassLongIndex, dst_closure, dst_home_obj, env);
                b.push_u32(func_id.0);
                b
            }
        }
        HbcOp::CreateDerivedClass {
            dst_closure,
            dst_home_obj,
            env,
            super_class,
            func_id,
        } => {
            let sc = r8!("super_class", super_class);
            if let Ok(f16) = u16::try_from(func_id.0) {
                let mut b = f3!(CreateDerivedClass, dst_closure, dst_home_obj, env);
                b.push_u8(sc);
                b.push_u16(f16);
                b
            } else {
                let mut b = f3!(CreateDerivedClassLongIndex, dst_closure, dst_home_obj, env);
                b.push_u8(sc);
                b.push_u32(func_id.0);
                b
            }
        }
        HbcOp::CreateClosure { dst, env, func_id } => {
            r2_id!(dst, env, func_id, CreateClosure, CreateClosureLongIndex)
        }
        HbcOp::CreateGeneratorClosure { dst, env, func_id } => r2_id!(
            dst,
            env,
            func_id,
            CreateGeneratorClosure,
            CreateGeneratorClosureLongIndex
        ),
        HbcOp::CreateAsyncClosure { dst, env, func_id } => r2_id!(
            dst,
            env,
            func_id,
            CreateAsyncClosure,
            CreateAsyncClosureLongIndex
        ),
        HbcOp::CreateThis {
            dst,
            prototype,
            closure,
        } => f3!(CreateThis, dst, prototype, closure),
        HbcOp::CreateThisForNew {
            dst,
            closure,
            cache_idx,
        } => {
            let mut b = f2!(CreateThisForNew, dst, closure);
            b.push_u8(*cache_idx);
            b
        }
        HbcOp::CreateThisForSuper {
            dst,
            super_ctor,
            new_target,
            cache_idx,
        } => {
            let mut b = f3!(CreateThisForSuper, dst, super_ctor, new_target);
            b.push_u8(*cache_idx);
            b
        }
        HbcOp::SelectObject {
            dst,
            this_obj,
            constructed,
        } => f3!(SelectObject, dst, this_obj, constructed),
        HbcOp::LoadParam { dst, param_idx } => {
            let d = r8!("dst", dst);
            if let Ok(p8) = u8::try_from(*param_idx) {
                let mut b = FixedBuf::new(op_byte!(LoadParam));
                b.push_u8(d);
                b.push_u8(p8);
                b
            } else {
                let mut b = FixedBuf::new(op_byte!(LoadParamLong));
                b.push_u8(d);
                b.push_u32(*param_idx);
                b
            }
        }
        HbcOp::LoadConstInt { dst, value } => {
            let d = r8!("dst", dst);
            if let Ok(v8) = u8::try_from(*value) {
                let mut b = FixedBuf::new(op_byte!(LoadConstUInt8));
                b.push_u8(d);
                b.push_u8(v8);
                b
            } else {
                let mut b = FixedBuf::new(op_byte!(LoadConstInt));
                b.push_u8(d);
                b.push_u32(*value as u32);
                b
            }
        }
        HbcOp::LoadConstDouble { dst, raw_bits } => {
            let mut b = f1!(LoadConstDouble, dst);
            b.push_u64(*raw_bits);
            b
        }
        HbcOp::LoadConstBigInt { dst, bigint_id } => pack_r1_u16_u32(
            ver,
            name,
            *dst,
            bigint_id.0,
            RawMnemonic::LoadConstBigInt,
            RawMnemonic::LoadConstBigIntLongIndex,
        )?,
        HbcOp::LoadConstString { dst, str_id } => pack_r1_u16_u32(
            ver,
            name,
            *dst,
            str_id.0,
            RawMnemonic::LoadConstString,
            RawMnemonic::LoadConstStringLongIndex,
        )?,
        HbcOp::LoadConstEmpty { dst } => f1!(LoadConstEmpty, dst),
        HbcOp::LoadConstUndefined { dst } => f1!(LoadConstUndefined, dst),
        HbcOp::LoadConstNull { dst } => f1!(LoadConstNull, dst),
        HbcOp::LoadConstTrue { dst } => f1!(LoadConstTrue, dst),
        HbcOp::LoadConstFalse { dst } => f1!(LoadConstFalse, dst),
        HbcOp::LoadConstZero { dst } => f1!(LoadConstZero, dst),
        HbcOp::CoerceThisNS { dst, src } => f2!(CoerceThisNS, dst, src),
        HbcOp::LoadThisNS { dst } => f1!(LoadThisNS, dst),
        HbcOp::ToNumber { dst, src } => f2!(ToNumber, dst, src),
        HbcOp::ToNumeric { dst, src } => f2!(ToNumeric, dst, src),
        HbcOp::ToInt32 { dst, src } => f2!(ToInt32, dst, src),
        HbcOp::ToUint32 { dst, src } => f2!(ToUint32, dst, src),
        HbcOp::ToPropertyKey { dst, src } => f2!(ToPropertyKey, dst, src),
        HbcOp::AddEmptyString { dst, src } => f2!(AddEmptyString, dst, src),
        HbcOp::CreatePrivateName { dst, desc_id } => {
            let mut b = f1!(CreatePrivateName, dst);
            b.push_u32(desc_id.0);
            b
        }
        HbcOp::GetArgumentsPropByVal {
            dst,
            index,
            lazy_reg,
        } => f3!(GetArgumentsPropByVal, dst, index, lazy_reg),
        HbcOp::GetArgumentsPropByValLoose {
            dst,
            index,
            lazy_reg,
        } => f3!(GetArgumentsPropByValLoose, dst, index, lazy_reg),
        HbcOp::GetArgumentsPropByValStrict {
            dst,
            index,
            lazy_reg,
        } => f3!(GetArgumentsPropByValStrict, dst, index, lazy_reg),
        HbcOp::GetArgumentsLength { dst, lazy_reg } => f2!(GetArgumentsLength, dst, lazy_reg),
        HbcOp::ReifyArguments { lazy_reg } => f1!(ReifyArguments, lazy_reg),
        HbcOp::ReifyArgumentsStrict { lazy_reg } => f1!(ReifyArgumentsStrict, lazy_reg),
        HbcOp::ReifyArgumentsLoose { lazy_reg } => f1!(ReifyArgumentsLoose, lazy_reg),
        HbcOp::CreateRegExp {
            dst,
            pattern_id,
            flags_id,
            regexp_id,
        } => {
            let mut b = f1!(CreateRegExp, dst);
            b.push_u32(pattern_id.0);
            b.push_u32(flags_id.0);
            b.push_u32(regexp_id.0);
            b
        }
        HbcOp::SwitchImm {
            val,
            default_target,
            min,
            max,
            cases,
            ..
        } => {
            let opcode = op_byte!(SwitchImm);
            let v8 = r8!("val", val);
            if (default_target.0 as usize) >= n {
                return Err(IsaError::LabelOutOfBounds {
                    label: *default_target,
                    inst_count: n,
                });
            }
            validate_switch_cases(*min, *max, cases, n)?;
            return Ok((PrepackedKind::DenseSwitch { opcode, val: v8 }, 18));
        }
        HbcOp::UIntSwitchImm {
            val,
            default_target,
            min,
            max,
            cases,
        } => {
            let opcode = op_byte!(UIntSwitchImm);
            let v8 = r8!("val", val);
            if (default_target.0 as usize) >= n {
                return Err(IsaError::LabelOutOfBounds {
                    label: *default_target,
                    inst_count: n,
                });
            }
            validate_switch_cases(*min, *max, cases, n)?;
            return Ok((PrepackedKind::DenseSwitch { opcode, val: v8 }, 18));
        }
        HbcOp::StringSwitchImm {
            val,
            default_target,
            cases,
            ..
        } => {
            let opcode = op_byte!(StringSwitchImm);
            let v8 = r8!("val", val);
            if (default_target.0 as usize) >= n {
                return Err(IsaError::LabelOutOfBounds {
                    label: *default_target,
                    inst_count: n,
                });
            }
            validate_string_switch_cases(cases, n)?;
            return Ok((PrepackedKind::StringSwitch { opcode, val: v8 }, 18));
        }
        HbcOp::JmpTypeOfIs {
            target,
            cond,
            types_mask,
        } => {
            let opcode = op_byte!(JmpTypeOfIs);
            let cond_reg = r8!("cond", cond);
            if (target.0 as usize) >= n {
                return Err(IsaError::LabelOutOfBounds {
                    label: *target,
                    inst_count: n,
                });
            }
            return Ok((
                PrepackedKind::FixedAddr32Jump {
                    opcode,
                    target: *target,
                    cond_reg,
                    types_mask: *types_mask,
                },
                8,
            ));
        }
        HbcOp::StartGenerator => FixedBuf::new(op_byte!(StartGenerator)),
        HbcOp::ResumeGenerator { dst, is_return } => f2!(ResumeGenerator, dst, is_return),
        HbcOp::CompleteGenerator => FixedBuf::new(op_byte!(CompleteGenerator)),
        HbcOp::CreateGenerator { dst, env, func_id } => {
            r2_id!(dst, env, func_id, CreateGenerator, CreateGeneratorLongIndex)
        }
        HbcOp::IteratorBegin {
            iter_or_idx,
            source_or_next,
        } => f2!(IteratorBegin, iter_or_idx, source_or_next),
        HbcOp::IteratorNext {
            dst,
            iter_or_idx,
            source_or_next,
        } => f3!(IteratorNext, dst, iter_or_idx, source_or_next),
        HbcOp::IteratorClose {
            iter_or_idx,
            ignore_inner_exception,
        } => {
            let mut b = f1!(IteratorClose, iter_or_idx);
            b.push_u8(u8::from(*ignore_inner_exception));
            b
        }
        HbcOp::Jmp { .. }
        | HbcOp::JmpTrue { .. }
        | HbcOp::JmpFalse { .. }
        | HbcOp::JmpUndefined { .. }
        | HbcOp::JmpBuiltinIs { .. }
        | HbcOp::JmpBuiltinIsNot { .. }
        | HbcOp::SaveGenerator { .. }
        | HbcOp::JLess { .. }
        | HbcOp::JNotLess { .. }
        | HbcOp::JLessN { .. }
        | HbcOp::JNotLessN { .. }
        | HbcOp::JLessEqual { .. }
        | HbcOp::JNotLessEqual { .. }
        | HbcOp::JLessEqualN { .. }
        | HbcOp::JNotLessEqualN { .. }
        | HbcOp::JGreater { .. }
        | HbcOp::JNotGreater { .. }
        | HbcOp::JGreaterN { .. }
        | HbcOp::JNotGreaterN { .. }
        | HbcOp::JGreaterEqual { .. }
        | HbcOp::JNotGreaterEqual { .. }
        | HbcOp::JGreaterEqualN { .. }
        | HbcOp::JNotGreaterEqualN { .. }
        | HbcOp::JEqual { .. }
        | HbcOp::JNotEqual { .. }
        | HbcOp::JStrictEqual { .. }
        | HbcOp::JStrictNotEqual { .. } => {
            // Relaxable jump variants are classified ahead of `pack_non_branch` by `classify_jump`.
            return Err(IsaError::OperandOutOfRange {
                op_name: name,
                field: "opcode",
                value: 0,
                max: 0,
            });
        }
    };

    let len = buf.len;
    Ok((
        PrepackedKind::Fixed {
            bytes: buf.bytes,
            len,
        },
        len,
    ))
}
