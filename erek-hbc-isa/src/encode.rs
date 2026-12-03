//! Deterministic Fenwick-tree branch relaxation and aligned `SwitchImm` emission (`N20`).

use crate::error::IsaError;
use crate::generated::{HbcVersion, RawMnemonic};
use crate::op::{HbcOp, Label};
use crate::pack::{PrepackedKind, check_reg8, pack_non_branch, require_opcode};
use crate::switch::jump_table_padding_len;

/// Assembled Hermes function bytecode, aligned `SwitchImm` jump tables, and starting byte offsets.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EncodedCode {
    /// Assembled function instruction bytes (`[0..bytecode_size_in_bytes)`).
    pub code: Vec<u8>,
    /// Trailing 4-byte-aligned `SwitchImm` jump tables (`tail` in [`CodeSlice`](crate::CodeSlice)).
    pub jump_tables: Vec<u8>,
    /// Exact starting byte offset of each input [`HbcOp`] inside `code` (`inst_offsets.len() == ops.len()`).
    pub inst_offsets: Vec<u32>,
}

#[derive(Clone, Copy)]
struct JumpSite {
    inst_idx: usize,
    short_mnem: RawMnemonic,
    long_mnem: RawMnemonic,
    target: Label,
    regs: [u8; 2],
    reg_count: u8,
    wide: bool,
}

/// Classify a single-target jump instruction into a relaxable [`JumpSite`], or `Ok(None)`.
fn classify_jump(inst_idx: usize, op: &HbcOp, n: usize) -> Result<Option<JumpSite>, IsaError> {
    let name = op.op_name();
    macro_rules! j1 {
        ($s:ident, $l:ident, $t:expr) => {
            Some((RawMnemonic::$s, RawMnemonic::$l, *$t, [0, 0], 0u8))
        };
    }
    macro_rules! j2 {
        ($s:ident, $l:ident, $t:expr, $r1:expr) => {
            Some((
                RawMnemonic::$s,
                RawMnemonic::$l,
                *$t,
                [check_reg8(name, "cond", *$r1)?, 0],
                1u8,
            ))
        };
    }
    macro_rules! j3 {
        ($s:ident, $l:ident, $t:expr, $r1:expr, $r2:expr) => {
            Some((
                RawMnemonic::$s,
                RawMnemonic::$l,
                *$t,
                [
                    check_reg8(name, "lhs", *$r1)?,
                    check_reg8(name, "rhs", *$r2)?,
                ],
                2u8,
            ))
        };
    }

    let spec = match op {
        HbcOp::Jmp { target } => j1!(Jmp, JmpLong, target),
        HbcOp::JmpTrue { target, cond } => j2!(JmpTrue, JmpTrueLong, target, cond),
        HbcOp::JmpFalse { target, cond } => j2!(JmpFalse, JmpFalseLong, target, cond),
        HbcOp::JmpUndefined { target, cond } => j2!(JmpUndefined, JmpUndefinedLong, target, cond),
        HbcOp::SaveGenerator { target } => j1!(SaveGenerator, SaveGeneratorLong, target),
        HbcOp::JLess { target, lhs, rhs } => j3!(JLess, JLessLong, target, lhs, rhs),
        HbcOp::JNotLess { target, lhs, rhs } => j3!(JNotLess, JNotLessLong, target, lhs, rhs),
        HbcOp::JLessN { target, lhs, rhs } => j3!(JLessN, JLessNLong, target, lhs, rhs),
        HbcOp::JNotLessN { target, lhs, rhs } => j3!(JNotLessN, JNotLessNLong, target, lhs, rhs),
        HbcOp::JLessEqual { target, lhs, rhs } => {
            j3!(JLessEqual, JLessEqualLong, target, lhs, rhs)
        }
        HbcOp::JNotLessEqual { target, lhs, rhs } => {
            j3!(JNotLessEqual, JNotLessEqualLong, target, lhs, rhs)
        }
        HbcOp::JLessEqualN { target, lhs, rhs } => {
            j3!(JLessEqualN, JLessEqualNLong, target, lhs, rhs)
        }
        HbcOp::JNotLessEqualN { target, lhs, rhs } => {
            j3!(JNotLessEqualN, JNotLessEqualNLong, target, lhs, rhs)
        }
        HbcOp::JGreater { target, lhs, rhs } => j3!(JGreater, JGreaterLong, target, lhs, rhs),
        HbcOp::JNotGreater { target, lhs, rhs } => {
            j3!(JNotGreater, JNotGreaterLong, target, lhs, rhs)
        }
        HbcOp::JGreaterN { target, lhs, rhs } => j3!(JGreaterN, JGreaterNLong, target, lhs, rhs),
        HbcOp::JNotGreaterN { target, lhs, rhs } => {
            j3!(JNotGreaterN, JNotGreaterNLong, target, lhs, rhs)
        }
        HbcOp::JGreaterEqual { target, lhs, rhs } => {
            j3!(JGreaterEqual, JGreaterEqualLong, target, lhs, rhs)
        }
        HbcOp::JNotGreaterEqual { target, lhs, rhs } => {
            j3!(JNotGreaterEqual, JNotGreaterEqualLong, target, lhs, rhs)
        }
        HbcOp::JGreaterEqualN { target, lhs, rhs } => {
            j3!(JGreaterEqualN, JGreaterEqualNLong, target, lhs, rhs)
        }
        HbcOp::JNotGreaterEqualN { target, lhs, rhs } => {
            j3!(JNotGreaterEqualN, JNotGreaterEqualNLong, target, lhs, rhs)
        }
        HbcOp::JEqual { target, lhs, rhs } => j3!(JEqual, JEqualLong, target, lhs, rhs),
        HbcOp::JNotEqual { target, lhs, rhs } => j3!(JNotEqual, JNotEqualLong, target, lhs, rhs),
        HbcOp::JStrictEqual { target, lhs, rhs } => {
            j3!(JStrictEqual, JStrictEqualLong, target, lhs, rhs)
        }
        HbcOp::JStrictNotEqual { target, lhs, rhs } => {
            j3!(JStrictNotEqual, JStrictNotEqualLong, target, lhs, rhs)
        }
        _ => None,
    };

    let Some((short_mnem, long_mnem, target, regs, reg_count)) = spec else {
        return Ok(None);
    };
    if (target.0 as usize) >= n {
        return Err(IsaError::LabelOutOfBounds {
            label: target,
            inst_count: n,
        });
    }
    Ok(Some(JumpSite {
        inst_idx,
        short_mnem,
        long_mnem,
        target,
        regs,
        reg_count,
        wide: false,
    }))
}

#[inline]
fn fenwick_sum(bit: &[u64], k: usize) -> u64 {
    let mut sum = 0u64;
    let mut idx = k;
    while idx > 0 {
        sum += bit[idx];
        idx &= idx - 1;
    }
    sum
}

#[inline]
fn fenwick_add(bit: &mut [u64], i: usize, delta: u64) {
    let mut idx = i + 1;
    while idx < bit.len() {
        bit[idx] += delta;
        idx += idx & idx.wrapping_neg();
    }
}

/// Assemble `ops` for `version` using narrowest-width selection, `O(N + P * J log N)` Fenwick
/// `Addr8 -> Addr32` branch relaxation, and 4-byte file-aligned `SwitchImm` jump-table layout.
pub fn encode(
    version: HbcVersion,
    ops: &[HbcOp],
    base_align_mod4: u8,
) -> Result<EncodedCode, IsaError> {
    let n = ops.len();
    if n == 0 {
        return Ok(EncodedCode {
            code: Vec::new(),
            jump_tables: Vec::new(),
            inst_offsets: Vec::new(),
        });
    }
    if n > u32::MAX as usize {
        return Err(IsaError::TooManyInstructions { count: n });
    }

    let mut kinds = Vec::with_capacity(n);
    let mut sizes = Vec::with_capacity(n);
    let mut jumps = Vec::new();
    let mut total_switch_entries = 0usize;

    for (idx, op) in ops.iter().enumerate() {
        if let Some(site) = classify_jump(idx, op, n)? {
            let short_sz = 2 + site.reg_count;
            let site_idx = jumps.len();
            jumps.push(site);
            sizes.push(short_sz);
            kinds.push(PrepackedKind::Jump { site_idx });
        } else {
            let (kind, sz) = pack_non_branch(version, op, n)?;
            if let HbcOp::SwitchImm { cases, .. } = op {
                total_switch_entries = total_switch_entries
                    .checked_add(cases.len())
                    .ok_or(IsaError::TooManyInstructions { count: usize::MAX })?;
            }
            sizes.push(sz);
            kinds.push(kind);
        }
    }

    // Monotone Szymanski branch relaxation backed by a 1-indexed Fenwick tree (`O(N + P * J log N)`).
    if !jumps.is_empty() {
        let mut bit = vec![0u64; n + 1];
        for (i, &sz) in sizes.iter().enumerate() {
            let idx1 = i + 1;
            bit[idx1] += u64::from(sz);
            let parent = idx1 + (idx1 & idx1.wrapping_neg());
            if parent <= n {
                bit[parent] += bit[idx1];
            }
        }

        loop {
            let mut changed = false;
            for site in jumps.iter_mut().rev() {
                if !site.wide {
                    let disp = (fenwick_sum(&bit, site.target.0 as usize) as i64)
                        - (fenwick_sum(&bit, site.inst_idx) as i64);
                    if !(i8::MIN as i64..=i8::MAX as i64).contains(&disp) {
                        site.wide = true;
                        sizes[site.inst_idx] += 3;
                        fenwick_add(&mut bit, site.inst_idx, 3);
                        changed = true;
                    }
                }
            }
            for site in &mut jumps {
                if !site.wide {
                    let disp = (fenwick_sum(&bit, site.target.0 as usize) as i64)
                        - (fenwick_sum(&bit, site.inst_idx) as i64);
                    if !(i8::MIN as i64..=i8::MAX as i64).contains(&disp) {
                        site.wide = true;
                        sizes[site.inst_idx] += 3;
                        fenwick_add(&mut bit, site.inst_idx, 3);
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
    }

    let mut inst_offsets = Vec::with_capacity(n);
    let mut cur_off = 0u64;
    for &sz in &sizes {
        let off32 = u32::try_from(cur_off).map_err(|_| IsaError::TooManyInstructions {
            count: usize::try_from(cur_off).unwrap_or(usize::MAX),
        })?;
        inst_offsets.push(off32);
        cur_off += u64::from(sz);
    }
    let code_len = usize::try_from(cur_off)
        .map_err(|_| IsaError::TooManyInstructions { count: usize::MAX })?;

    let mut code = Vec::with_capacity(code_len);
    let mut jump_tables = if total_switch_entries > 0 {
        let pad = jump_table_padding_len(code_len, base_align_mod4);
        let mut jt = Vec::with_capacity(pad.saturating_add(total_switch_entries.saturating_mul(4)));
        jt.resize(pad, 0u8);
        jt
    } else {
        Vec::new()
    };
    let mut unaligned_switch_cursor = cur_off;

    for (idx, kind) in kinds.iter().enumerate() {
        match *kind {
            PrepackedKind::Fixed { ref bytes, len } => {
                code.extend_from_slice(&bytes[..usize::from(len)]);
            }
            PrepackedKind::Jump { site_idx } => {
                let site = &jumps[site_idx];
                let disp =
                    i64::from(inst_offsets[site.target.0 as usize]) - i64::from(inst_offsets[idx]);
                if site.wide {
                    let op_byte = require_opcode(version, site.long_mnem, site.long_mnem.name())?;
                    let disp32 = i32::try_from(disp).map_err(|_| IsaError::OperandOutOfRange {
                        op_name: site.long_mnem.name(),
                        field: "target",
                        value: disp.unsigned_abs(),
                        max: i32::MAX as u64,
                    })?;
                    code.push(op_byte);
                    code.extend_from_slice(&disp32.to_le_bytes());
                } else {
                    code.push(require_opcode(
                        version,
                        site.short_mnem,
                        site.short_mnem.name(),
                    )?);
                    code.push((disp as i8) as u8);
                }
                code.extend_from_slice(&site.regs[..usize::from(site.reg_count)]);
            }
            PrepackedKind::Switch { val } => {
                let HbcOp::SwitchImm {
                    default_target,
                    min,
                    max,
                    cases,
                    ..
                } = &ops[idx]
                else {
                    unreachable!("PrepackedKind::Switch always corresponds to HbcOp::SwitchImm");
                };
                let inst_off = inst_offsets[idx];
                let table_off_u64 = unaligned_switch_cursor - u64::from(inst_off);
                let table_off_u32 =
                    u32::try_from(table_off_u64).map_err(|_| IsaError::OperandOutOfRange {
                        op_name: "SwitchImm",
                        field: "table_offset",
                        value: table_off_u64,
                        max: u64::from(u32::MAX),
                    })?;
                let def_disp_i64 =
                    i64::from(inst_offsets[default_target.0 as usize]) - i64::from(inst_off);
                let def_disp_i32 =
                    i32::try_from(def_disp_i64).map_err(|_| IsaError::OperandOutOfRange {
                        op_name: "SwitchImm",
                        field: "default_target",
                        value: def_disp_i64.unsigned_abs(),
                        max: i32::MAX as u64,
                    })?;

                code.push(require_opcode(
                    version,
                    RawMnemonic::SwitchImm,
                    "SwitchImm",
                )?);
                code.push(val);
                code.extend_from_slice(&table_off_u32.to_le_bytes());
                code.extend_from_slice(&def_disp_i32.to_le_bytes());
                code.extend_from_slice(&min.to_le_bytes());
                code.extend_from_slice(&max.to_le_bytes());

                for &(_, case_lbl) in cases {
                    let case_disp_i64 =
                        i64::from(inst_offsets[case_lbl.0 as usize]) - i64::from(inst_off);
                    let case_disp_i32 =
                        i32::try_from(case_disp_i64).map_err(|_| IsaError::OperandOutOfRange {
                            op_name: "SwitchImm",
                            field: "case_target",
                            value: case_disp_i64.unsigned_abs(),
                            max: i32::MAX as u64,
                        })?;
                    jump_tables.extend_from_slice(&case_disp_i32.to_le_bytes());
                }
                unaligned_switch_cursor += (cases.len() as u64) * 4;
            }
        }
    }

    Ok(EncodedCode {
        code,
        jump_tables,
        inst_offsets,
    })
}
