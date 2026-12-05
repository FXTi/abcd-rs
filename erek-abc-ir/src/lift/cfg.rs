//! Panda `.abc` adapter onto [`erek_ir::ssa_build`] CFG construction (`ADR-26` §2,
//! `#110`, `#125`).
//!
//! Wraps decoded [`Bytecode`] instructions and [`TryBlock`] ranges as
//! [`CfgInsn`] / [`RawTryBlock`] descriptors and delegates basic-block leader
//! partitioning, throwing-aware `try` boundary splitting (`R2-C2`), and
//! handler-liveness pre-write block splitting (`R2-C1`) to
//! [`erek_ir::ssa_build::build_raw_cfg`].

use erek_abc::TryBlock;
use erek_abc::isa::{Bytecode, BytecodeFlags};
pub use erek_ir::ssa_build::RawCfg;
use erek_ir::ssa_build::{
    CfgError, CfgInsn, InsnControl, RawCatch, RawTryBlock, RegOrAcc, build_raw_cfg,
};

use crate::lift::LiftError;

/// Zero-copy [`CfgInsn`] adapter over a decoded Panda [`Bytecode`].
struct AbcCfgInsn<'a>(&'a Bytecode);

impl CfgInsn for AbcCfgInsn<'_> {
    fn control(&self, _pc: usize) -> InsnControl {
        use Bytecode::*;
        match self.0 {
            Jmp(l) => InsnControl::Jump {
                target: l.0 as usize,
                conditional: false,
            },
            Jeqz(l)
            | Jnez(l)
            | Jstricteqz(l)
            | Jnstricteqz(l)
            | Jeqnull(l)
            | Jnenull(l)
            | Jstricteqnull(l)
            | Jnstricteqnull(l)
            | Jequndefined(l)
            | Jneundefined(l)
            | Jstrictequndefined(l)
            | Jnstrictequndefined(l)
            | Jeq(_, l)
            | Jne(_, l)
            | Jstricteq(_, l)
            | Jnstricteq(_, l) => InsnControl::Jump {
                target: l.0 as usize,
                conditional: true,
            },
            bc if bc.is_terminator() || bc.is_return_or_throw() => InsnControl::Terminal,
            _ => InsnControl::Fallthrough,
        }
    }

    #[inline]
    fn may_throw_ir(&self) -> bool {
        !cannot_throw_ir(self.0)
    }

    fn for_each_loc_read<F: FnMut(RegOrAcc)>(&self, mut f: F) {
        if self.0.has_flag(BytecodeFlags::ACC_READ) {
            f(RegOrAcc::Acc);
        }
        for_each_reg_read(self.0, |r| f(RegOrAcc::Reg(r)));
    }

    fn for_each_loc_write<F: FnMut(RegOrAcc)>(&self, mut f: F) {
        if self.0.has_flag(BytecodeFlags::ACC_WRITE) {
            f(RegOrAcc::Acc);
        }
        if let Some(r) = reg_written(self.0) {
            f(RegOrAcc::Reg(r));
        }
    }
}

/// Build a [`RawCfg`] from a decoded bytecode slice and `try_blocks`,
/// validating jump targets, terminal fall-throughs, and try/catch bounds
/// (`R3-M3`).
pub fn build_cfg(bytecodes: &[Bytecode], try_blocks: &[TryBlock]) -> Result<RawCfg, LiftError> {
    if bytecodes.is_empty() {
        return Err(LiftError::EmptyBytecode);
    }
    let cfg_insns: Vec<AbcCfgInsn<'_>> = bytecodes.iter().map(AbcCfgInsn).collect();
    let raw_tries: Vec<RawTryBlock> = try_blocks
        .iter()
        .map(|tb| RawTryBlock {
            start: tb.start,
            len: tb.len,
            catches: tb
                .catches
                .iter()
                .map(|c| RawCatch {
                    handler: c.handler,
                    len: Some(c.len),
                })
                .collect(),
        })
        .collect();

    build_raw_cfg(&cfg_insns, &raw_tries).map_err(|err| match err {
        CfgError::EmptyBytecode => LiftError::EmptyBytecode,
        CfgError::JumpTargetOutOfBounds { pc, target, len } => {
            LiftError::JumpTargetOutOfBounds { pc, target, len }
        }
        CfgError::FallthroughOutOfBounds { pc, len } => {
            LiftError::FallthroughOutOfBounds { pc, len }
        }
        CfgError::TryRangeOutOfBounds {
            start,
            len,
            bytecode_len,
        } => LiftError::TryRangeOutOfBounds {
            start,
            len,
            bytecode_len,
        },
        CfgError::CatchRangeOutOfBounds {
            handler,
            len,
            bytecode_len,
        } => LiftError::CatchRangeOutOfBounds {
            handler,
            len: len.unwrap_or(0),
            bytecode_len,
        },
    })
}

/// Conservative check returning `true` ONLY for bytecodes guaranteed to emit
/// zero `may_throw == true` IR ops (`R2-C1`, synchronized 1-for-1 with
/// `erek_ir::Op::effects`).
fn is_guaranteed_non_throwing(bc: &Bytecode) -> bool {
    use Bytecode::*;
    matches!(
        bc,
        Nop | Debugger
            | Mov(..)
            | Lda(..)
            | Sta(..)
            | Setgeneratorstate(..)
            | CallruntimeNotifyconcurrentresult
            | Ldundefined
            | Ldnull
            | Ldtrue
            | Ldfalse
            | Ldhole
            | Ldnan
            | Ldinfinity
            | Ldsymbol
            | Ldai(..)
            | Fldai(..)
            | LdaStr(..)
            | Ldbigint(..)
            | Ldthis
            | Ldfunction
            | Ldnewtarget
            | Ldglobal
            | DeprecatedLdlexenv
            | Istrue
            | Isfalse
            | CallruntimeIstrue(..)
            | CallruntimeIsfalse(..)
            | Typeof(..)
            | Stricteq(..)
            | Strictnoteq(..)
            | Createemptyobject
            | Createobjectwithbuffer(..)
            | Createemptyarray(..)
            | Createarraywithbuffer(..)
            | DeprecatedCreatearraywithbuffer(..)
            | DeprecatedCreateobjectwithbuffer(..)
            | DeprecatedCreateobjecthavingmethod(..)
            | Copyrestargs(..)
            | WideCopyrestargs(..)
            | Getunmappedargs
            | Definefunc(..)
            | Createiterresultobj(..)
            | Creategeneratorobj(..)
            | Createasyncgeneratorobj(..)
            | Getresumemode
            | DeprecatedGetresumemode(..)
            | Asyncfunctionenter
            | Asyncfunctionresolve(..)
            | Asyncfunctionreject(..)
            | Asyncgeneratorreject(..)
            | DeprecatedAsyncfunctionresolve(..)
            | DeprecatedAsyncfunctionreject(..)
            | DeprecatedAsyncgeneratorreject(..)
            | Newlexenv(..)
            | WideNewlexenv(..)
            | Newlexenvwithname(..)
            | WideNewlexenvwithname(..)
            | CallruntimeNewsendableenv(..)
            | CallruntimeWidenewsendableenv(..)
            | Poplexenv
            | DeprecatedPoplexenv
            | Ldlexvar(..)
            | WideLdlexvar(..)
            | Stlexvar(..)
            | WideStlexvar(..)
            | CallruntimeLdsendablevar(..)
            | CallruntimeWideldsendablevar(..)
            | CallruntimeStsendablevar(..)
            | CallruntimeWidestsendablevar(..)
            | WideLdpatchvar(..)
            | WideStpatchvar(..)
            | DeprecatedStlexvar(..)
            | CallruntimeCreateprivateproperty(..)
            | Ldlocalmodulevar(..)
            | WideLdlocalmodulevar(..)
            | CallruntimeLdsendablelocalmodulevar(..)
            | CallruntimeWideldsendablelocalmodulevar(..)
            | CallruntimeLdsendableclass(..)
            | Stmodulevar(..)
            | WideStmodulevar(..)
            | DeprecatedStmodulevar(..)
    )
}

/// Bytecodes guaranteed to emit zero `may_throw == true` IR ops, including
/// non-throwing control-flow transfers (`R2-C1` / `R2-C2`).
pub(crate) fn cannot_throw_ir(bc: &Bytecode) -> bool {
    use Bytecode::*;
    is_guaranteed_non_throwing(bc)
        || matches!(bc, Jmp(_) | Jeqz(_) | Jnez(_) | Return | Returnundefined)
}

#[inline]
fn reg_written(bc: &Bytecode) -> Option<u16> {
    match bc {
        Bytecode::Sta(r) => Some(r.0),
        Bytecode::Mov(dst, _) => Some(dst.0),
        _ => None,
    }
}

fn for_each_reg_read(bc: &Bytecode, mut f: impl FnMut(u16)) {
    use Bytecode::*;
    match bc {
        Sta(_) => {}
        Mov(_, src) => f(src.0),
        Createobjectwithexcludedkeys(num, obj_reg, start_reg)
        | WideCreateobjectwithexcludedkeys(num, obj_reg, start_reg) => {
            f(obj_reg.0);
            let count = (num.0 as u16).saturating_add(1);
            for i in 0..count {
                if let Some(r) = start_reg.0.checked_add(i) {
                    f(r);
                }
            }
        }
        Callrange(_, argc, start)
        | WideCallrange(argc, start)
        | Supercallthisrange(_, argc, start)
        | WideSupercallthisrange(argc, start)
        | Supercallarrowrange(_, argc, start)
        | WideSupercallarrowrange(argc, start)
        | Newobjrange(_, argc, start)
        | WideNewobjrange(argc, start) => {
            let count = argc.0 as u16;
            for i in 0..count {
                if let Some(r) = start.0.checked_add(i) {
                    f(r);
                }
            }
        }
        DeprecatedCallrange(argc, start) => {
            if let Ok(n) = u16::try_from(argc.0) {
                let count = n.saturating_add(1);
                for i in 0..count {
                    if let Some(r) = start.0.checked_add(i) {
                        f(r);
                    }
                }
            }
        }
        Callthisrange(_, argc, start)
        | WideCallthisrange(argc, start)
        | Callthisrangewithname(_, argc, _, start)
        | WideCallthisrangewithname(argc, _, start)
        | DeprecatedCallthisrange(argc, start) => {
            let count = (argc.0 as u16).saturating_add(2);
            for i in 0..count {
                if let Some(r) = start.0.checked_add(i) {
                    f(r);
                }
            }
        }
        _ => {
            for op in bc.operands() {
                if let erek_abc::isa::Operand::Reg(r) = op {
                    f(r);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests;
