//! Deterministic Fenwick-tree branch relaxation and aligned switch-table emission (`N20`).

use crate::error::IsaError;
use crate::generated::{HbcVersion, RawMnemonic};
use crate::op::{HbcOp, Label};
use crate::pack::{PrepackedKind, check_reg8, pack_non_branch, require_opcode};
use crate::switch::jump_table_padding_len;

/// Assembled Hermes function bytecode, aligned switch tables, and starting byte offsets.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EncodedCode {
    /// Assembled function instruction bytes (`[0..bytecode_size_in_bytes)`).
    pub code: Vec<u8>,
    /// Trailing 4-byte-aligned `SwitchImm`/`UIntSwitchImm` jump tables followed by
    /// `StringSwitchImm` tables (`tail` in [`CodeSlice`](crate::CodeSlice)).
    pub jump_tables: Vec<u8>,
    /// Exact starting byte offset of each input [`HbcOp`] inside `code` (`inst_offsets.len() == ops.len()`).
    pub inst_offsets: Vec<u32>,
}

#[derive(Clone, Copy)]
struct JumpSite {
    inst_idx: usize,
    short_op: u8,
    long_op: u8,
    long_mnem: RawMnemonic,
    target: Label,
    tail_bytes: [u8; 2],
    tail_len: u8,
    wide: bool,
}

/// Classify a relaxable `Addr8` / `Addr32` jump instruction into a [`JumpSite`], or `Ok(None)`.
fn classify_jump(
    version: HbcVersion,
    inst_idx: usize,
    op: &HbcOp,
    n: usize,
) -> Result<Option<JumpSite>, IsaError> {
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
        HbcOp::JmpBuiltinIs {
            target,
            builtin_idx,
            cond,
        } => Some((
            RawMnemonic::JmpBuiltinIs,
            RawMnemonic::JmpBuiltinIsLong,
            *target,
            [*builtin_idx, check_reg8(name, "cond", *cond)?],
            2u8,
        )),
        HbcOp::JmpBuiltinIsNot {
            target,
            builtin_idx,
            cond,
        } => Some((
            RawMnemonic::JmpBuiltinIsNot,
            RawMnemonic::JmpBuiltinIsNotLong,
            *target,
            [*builtin_idx, check_reg8(name, "cond", *cond)?],
            2u8,
        )),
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

    let Some((short_mnem, long_mnem, target, tail_bytes, tail_len)) = spec else {
        return Ok(None);
    };
    let short_op = require_opcode(version, short_mnem, name)?;
    let long_op = require_opcode(version, long_mnem, name)?;
    if (target.0 as usize) >= n {
        return Err(IsaError::LabelOutOfBounds {
            label: target,
            inst_count: n,
        });
    }
    Ok(Some(JumpSite {
        inst_idx,
        short_op,
        long_op,
        long_mnem,
        target,
        tail_bytes,
        tail_len,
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

#[inline]
fn checked_rel32(
    inst_offsets: &[u32],
    from_off: u32,
    target: Label,
    op_name: &'static str,
    field: &'static str,
) -> Result<i32, IsaError> {
    let disp_i64 = i64::from(inst_offsets[target.0 as usize]) - i64::from(from_off);
    i32::try_from(disp_i64).map_err(|_| IsaError::OperandOutOfRange {
        op_name,
        field,
        value: disp_i64.unsigned_abs(),
        max: i32::MAX as u64,
    })
}

/// Assemble `ops` for `version` using narrowest-width selection, `O(N + P * J log N)` Fenwick
/// `Addr8 -> Addr32` branch relaxation, and 4-byte file-aligned switch-table layout.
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
    let mut has_any_switch = false;
    let mut total_uint_switch_cases = 0usize;
    let mut total_string_switch_cases = 0usize;

    for (idx, op) in ops.iter().enumerate() {
        if let Some(site) = classify_jump(version, idx, op, n)? {
            let short_sz = 2 + site.tail_len;
            let site_idx = jumps.len();
            jumps.push(site);
            sizes.push(short_sz);
            kinds.push(PrepackedKind::Jump { site_idx });
        } else {
            let (kind, sz) = pack_non_branch(version, op, n)?;
            match op {
                HbcOp::SwitchImm { cases, .. } | HbcOp::UIntSwitchImm { cases, .. } => {
                    has_any_switch = true;
                    total_uint_switch_cases = total_uint_switch_cases
                        .checked_add(cases.len())
                        .ok_or(IsaError::TooManyInstructions { count: usize::MAX })?;
                }
                HbcOp::StringSwitchImm { cases, .. } => {
                    has_any_switch = true;
                    total_string_switch_cases = total_string_switch_cases
                        .checked_add(cases.len())
                        .ok_or(IsaError::TooManyInstructions { count: usize::MAX })?;
                }
                _ => {}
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

    let uint_table_bytes = total_uint_switch_cases
        .checked_mul(4)
        .ok_or(IsaError::TooManyInstructions { count: usize::MAX })?;
    let string_table_bytes = total_string_switch_cases
        .checked_mul(8)
        .ok_or(IsaError::TooManyInstructions { count: usize::MAX })?;

    let mut code = Vec::with_capacity(code_len);
    let mut jump_tables = if has_any_switch {
        let pad = jump_table_padding_len(code_len, base_align_mod4);
        let total_jt_bytes = pad
            .saturating_add(uint_table_bytes)
            .saturating_add(string_table_bytes);
        let mut jt = Vec::with_capacity(total_jt_bytes);
        jt.resize(pad, 0u8);
        jt
    } else {
        Vec::new()
    };
    let mut string_tables_buf = if string_table_bytes > 0 {
        Vec::with_capacity(string_table_bytes)
    } else {
        Vec::new()
    };

    // Per `BytecodeFileFormat.h:444-448`: all `SwitchImm`/`UIntSwitchImm` jump tables come first,
    // and all `StringSwitchImm` tables come immediately after!
    let mut uint_switch_cursor = cur_off;
    let mut string_switch_cursor = cur_off
        .checked_add(uint_table_bytes as u64)
        .ok_or(IsaError::TooManyInstructions { count: usize::MAX })?;

    for (idx, kind) in kinds.iter().enumerate() {
        match *kind {
            PrepackedKind::Fixed { ref bytes, len } => {
                code.extend_from_slice(&bytes[..usize::from(len)]);
            }
            PrepackedKind::Jump { site_idx } => {
                let site = &jumps[site_idx];
                let from_off = inst_offsets[idx];
                let disp = i64::from(inst_offsets[site.target.0 as usize]) - i64::from(from_off);
                if site.wide {
                    let disp32 = checked_rel32(
                        &inst_offsets,
                        from_off,
                        site.target,
                        site.long_mnem.name(),
                        "target",
                    )?;
                    code.push(site.long_op);
                    code.extend_from_slice(&disp32.to_le_bytes());
                } else {
                    code.push(site.short_op);
                    code.push((disp as i8) as u8);
                }
                code.extend_from_slice(&site.tail_bytes[..usize::from(site.tail_len)]);
            }
            PrepackedKind::FixedAddr32Jump {
                opcode,
                target,
                cond_reg,
                types_mask,
            } => {
                let disp32 = checked_rel32(
                    &inst_offsets,
                    inst_offsets[idx],
                    target,
                    "JmpTypeOfIs",
                    "target",
                )?;
                code.push(opcode);
                code.extend_from_slice(&disp32.to_le_bytes());
                code.push(cond_reg);
                code.extend_from_slice(&types_mask.to_le_bytes());
            }
            PrepackedKind::DenseSwitch { opcode, val } => {
                let (op_name, default_target, min, max, cases) = match &ops[idx] {
                    HbcOp::SwitchImm {
                        default_target,
                        min,
                        max,
                        cases,
                        ..
                    } => ("SwitchImm", *default_target, *min, *max, cases.as_slice()),
                    HbcOp::UIntSwitchImm {
                        default_target,
                        min,
                        max,
                        cases,
                        ..
                    } => (
                        "UIntSwitchImm",
                        *default_target,
                        *min,
                        *max,
                        cases.as_slice(),
                    ),
                    _ => {
                        return Err(IsaError::OperandOutOfRange {
                            op_name: ops[idx].op_name(),
                            field: "opcode",
                            value: u64::from(opcode),
                            max: 0,
                        });
                    }
                };
                let inst_off = inst_offsets[idx];
                let table_off_u64 = uint_switch_cursor - u64::from(inst_off);
                let table_off_u32 =
                    u32::try_from(table_off_u64).map_err(|_| IsaError::OperandOutOfRange {
                        op_name,
                        field: "table_offset",
                        value: table_off_u64,
                        max: u64::from(u32::MAX),
                    })?;
                let def_disp_i32 = checked_rel32(
                    &inst_offsets,
                    inst_off,
                    default_target,
                    op_name,
                    "default_target",
                )?;

                code.push(opcode);
                code.push(val);
                code.extend_from_slice(&table_off_u32.to_le_bytes());
                code.extend_from_slice(&def_disp_i32.to_le_bytes());
                code.extend_from_slice(&min.to_le_bytes());
                code.extend_from_slice(&max.to_le_bytes());

                for &(_, case_lbl) in cases {
                    let case_disp_i32 =
                        checked_rel32(&inst_offsets, inst_off, case_lbl, op_name, "case_target")?;
                    jump_tables.extend_from_slice(&case_disp_i32.to_le_bytes());
                }
                uint_switch_cursor += (cases.len() as u64) * 4;
            }
            PrepackedKind::StringSwitch { opcode, val } => {
                let HbcOp::StringSwitchImm {
                    table_id,
                    default_target,
                    ref cases,
                    ..
                } = ops[idx]
                else {
                    return Err(IsaError::OperandOutOfRange {
                        op_name: ops[idx].op_name(),
                        field: "opcode",
                        value: u64::from(opcode),
                        max: 0,
                    });
                };
                let inst_off = inst_offsets[idx];
                let table_off_u64 = string_switch_cursor - u64::from(inst_off);
                let table_off_u32 =
                    u32::try_from(table_off_u64).map_err(|_| IsaError::OperandOutOfRange {
                        op_name: "StringSwitchImm",
                        field: "table_offset",
                        value: table_off_u64,
                        max: u64::from(u32::MAX),
                    })?;
                let def_disp_i32 = checked_rel32(
                    &inst_offsets,
                    inst_off,
                    default_target,
                    "StringSwitchImm",
                    "default_target",
                )?;
                let num_cases_u32 = cases.len() as u32;

                code.push(opcode);
                code.push(val);
                code.extend_from_slice(&table_id.to_le_bytes());
                code.extend_from_slice(&table_off_u32.to_le_bytes());
                code.extend_from_slice(&def_disp_i32.to_le_bytes());
                code.extend_from_slice(&num_cases_u32.to_le_bytes());

                for &(case_str_id, case_lbl) in cases {
                    let case_disp_i32 = checked_rel32(
                        &inst_offsets,
                        inst_off,
                        case_lbl,
                        "StringSwitchImm",
                        "case_target",
                    )?;
                    string_tables_buf.extend_from_slice(&case_str_id.0.to_le_bytes());
                    string_tables_buf.extend_from_slice(&case_disp_i32.to_le_bytes());
                }
                string_switch_cursor += (cases.len() as u64) * 8;
            }
        }
    }

    if !string_tables_buf.is_empty() {
        jump_tables.extend_from_slice(&string_tables_buf);
    }

    Ok(EncodedCode {
        code,
        jump_tables,
        inst_offsets,
    })
}
