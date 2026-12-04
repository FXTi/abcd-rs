//! Meta Hermes Bytecode (`.hbc`) multi-version ISA codec (`ADR-26` §2.1–§2.2, `#110`, `#111`).
//!
//! Operates in 100% pure Safe Rust (`#![forbid(unsafe_code)]`) with zero workspace,
//! C, or C++ dependencies across both library and test targets:
//!
//! - [`HbcVersion`] (`V84, V85, V89, V90, V94, V96, V98, V99`), [`RawMnemonic`] (`264` wire mnemonics),
//!   [`OperandType`], [`HbcBuiltin`], [`HbcBuiltinKind`], and [`HbcRegexOpcode`] generated from
//!   SHA-256-locked upstream Hermes `.def` headers via `python3 scripts/vendor-gen.py`.
//! - [`HbcOp`] — single width-erased semantic instruction enum (`202` variants) paired with
//!   side-band [`DecodedInst`] (`byte_offset`, `byte_len`, `raw_opcode`, `raw_mnemonic`) for
//!   lossless `.hasm` disassembly and SSA lifting.
//! - [`decode`] & [`CodeSlice`] — two-pass decoder resolving `Addr8`/`Addr32` branches and
//!   4-byte file-aligned `SwitchImm` / `UIntSwitchImm` / `StringSwitchImm` tables (`base_align_mod4`)
//!   without `.hbc` header coupling, plus [`decode_unlinked`] for raw forensic scanning.
//! - [`encode`] & [`EncodedCode`] — deterministic (`N20`) narrowest-width assembler with
//!   `O(N + P * J log N)` Fenwick-tree `Addr8 -> Addr32` branch relaxation and aligned
//!   jump/string-switch table layout.
//! - [`HbcOpFlags`], [`HbcOp::may_throw`], [`HbcOp::for_each_reg_read`],
//!   [`HbcOp::for_each_reg_read_with_frame`], [`HbcOp::for_each_reg_read_with_frame_for`],
//!   [`HbcOp::for_each_reg_write`], [`HbcOp::resolved_builtin`], and version-aware
//!   `StackFrameLayout` helpers ([`call_this_reg`], [`call_this_reg_for`], [`call_arg_reg`],
//!   [`call_arg_reg_for`], [`caller_extra_registers_at_end`]) verified against `spec/overlay.toml`.
//!
//! # Quick Start
//!
//! ```
//! use erek_hbc_isa::{
//!     CodeSlice, HbcOp, HbcVersion, Label, RawMnemonic, Reg, StringId, decode, encode,
//! };
//!
//! let ops = vec![
//!     HbcOp::LoadParam { dst: Reg(0), param_idx: 1 },
//!     HbcOp::JmpTrue { target: Label(3), cond: Reg(0) },
//!     HbcOp::LoadConstString { dst: Reg(0), str_id: StringId(7) },
//!     HbcOp::Ret { value: Reg(0) },
//! ];
//!
//! let enc = encode(HbcVersion::V96, &ops, 0).unwrap();
//! let dec = decode(
//!     HbcVersion::V96,
//!     CodeSlice::new(&enc.code, &enc.jump_tables, 0),
//! )
//! .unwrap();
//! assert_eq!(dec.len(), 4);
//! assert_eq!(dec[1].raw_mnemonic, RawMnemonic::JmpTrue);
//! assert_eq!(dec.iter().map(|i| i.op.clone()).collect::<Vec<_>>(), ops);
//! ```

#![forbid(unsafe_code)]
#![deny(missing_docs)]
#![cfg_attr(not(test), deny(clippy::unwrap_used))]

mod decode;
mod encode;
mod error;
#[allow(
    clippy::all,
    clippy::allow_attributes_without_reason,
    reason = "pre-generated pure-Rust Hermes ISA tables emitted by scripts/vendor-gen.py"
)]
mod generated;
mod meta;
mod op;
mod pack;
mod regs;
mod switch;
mod unlinked;

pub use decode::decode;
pub use encode::{EncodedCode, encode};
pub use error::IsaError;
pub use generated::{
    HbcBuiltin, HbcBuiltinKind, HbcRegexOpcode, HbcVersion, OperandType, RawMnemonic,
};
pub use meta::{HbcOpFlags, RawOpcodeMeta};
pub use op::{BigIntId, DecodedInst, FunctionId, HbcOp, Label, Reg, RegExpId, ShapeId, StringId};
pub use regs::{
    CALLEE_EXTRA_REGISTERS_AT_START, CALLER_EXTRA_REGISTERS_AT_END,
    CALLER_EXTRA_REGISTERS_AT_END_V98, call_arg_reg, call_arg_reg_for, call_this_reg,
    call_this_reg_for, caller_extra_registers_at_end,
};
pub use switch::{
    CodeSlice, MAX_FUNC_SWITCH_CASES, MAX_SWITCH_CASES, aligned_switch_table_offset,
    jump_table_padding_len,
};
pub use unlinked::{MAX_RAW_OPERANDS, RawOperand, UnlinkedInst, decode_unlinked};
