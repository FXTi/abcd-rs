//! `SwitchImm` 4-byte file alignment (`0..=3`) and Fenwick `Addr8 -> Addr32` relaxation tests.

use erek_hbc::isa::{
    CodeSlice, HbcOp, HbcVersion, IsaError, Label, MAX_FUNC_SWITCH_CASES, MAX_SWITCH_CASES,
    RawMnemonic, Reg, aligned_switch_table_offset, decode, encode, jump_table_padding_len,
};

fn decode_hex(hex: &str) -> Vec<u8> {
    let bytes = hex.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    let mut i = 0usize;
    while i < bytes.len() {
        let hi = (bytes[i] as char).to_digit(16).expect("hex hi") as u8;
        let lo = (bytes[i + 1] as char).to_digit(16).expect("hex lo") as u8;
        out.push((hi << 4) | lo);
        i += 2;
    }
    out
}

#[test]
fn matches_real_hermesc_v96_switch_imm_with_mod4_eq_3_byte_for_byte() {
    // Official `hermesc -O` output for `foo(x, y, z)` (`file_offset = 243`, `243 & 3 == 3`):
    let code = decode_hex(
        "6c07016c0002850786000000800000000a000000130000006c0603760e6e0b036e0a046e09056e0806080d07080c004f0106075c016e0109160100015c016e0108160100015c016e0107160100015c016e0106160100015c016e0105160100015c016e0104160100015c016e0103160100015c016e0102160100015c016e0101160100015c015e0000005c00",
    );
    let tail = decode_hex(
        "00770000006e000000650000005c000000530000004a00000041000000380000002f00000012000000",
    );
    assert_eq!(code.len(), 140);
    assert_eq!(tail.len(), 41); // 1 pad byte + 10 * 4-byte i32 entries
    assert_eq!(aligned_switch_table_offset(6, 134, 3), Some(141));

    let dec = decode(HbcVersion::V96, CodeSlice::new(&code, &tail, 3)).expect("decode SwitchImm");
    let HbcOp::SwitchImm {
        val,
        table_offset,
        default_target,
        min,
        max,
        ref cases,
    } = dec[2].op
    else {
        panic!("expected SwitchImm at index 2");
    };
    assert_eq!(val, Reg(7));
    assert_eq!(table_offset, 134);
    assert_eq!((min, max), (10, 19));
    assert_eq!(cases.len(), 10);
    assert_eq!(dec[default_target.0 as usize].byte_offset, 134);
    assert_eq!(dec[cases[0].1.0 as usize].byte_offset, 125); // case 10 -> L1
    assert_eq!(dec[cases[9].1.0 as usize].byte_offset, 24); // case 19 -> L10

    // Re-encoding with `base_align_mod4 = 3` reproduces `hermesc`'s exact `code` AND `jump_tables`!
    let ops: Vec<HbcOp> = dec.iter().map(|i| i.op.clone()).collect();
    let enc = encode(HbcVersion::V96, &ops, 3).expect("re-encode SwitchImm");
    assert_eq!(enc.code, code);
    assert_eq!(enc.jump_tables, tail);
}

#[test]
fn switch_imm_roundtrips_all_16_combinations_of_base_align_and_code_len_mod4() {
    for base_align in 0u8..=3 {
        for pad_nops in 0usize..=3 {
            let mut ops = Vec::new();
            for _ in 0..pad_nops {
                ops.push(HbcOp::Debugger); // 1-byte instruction shifts `code.len() % 4`!
            }
            let sw1_idx = ops.len();
            // Place placeholders; we know exact target indices below.
            ops.push(HbcOp::LoadParam {
                dst: Reg(0),
                param_idx: 1,
            });
            let arm0 = (ops.len() + 1) as u32;
            let arm1 = arm0 + 2;
            let arm2 = arm1 + 2;
            let sw2_target = arm2 + 2;
            ops.push(HbcOp::SwitchImm {
                val: Reg(0),
                table_offset: 0,
                default_target: Label(sw2_target),
                min: 5,
                max: 7,
                cases: vec![(5, Label(arm0)), (6, Label(arm1)), (7, Label(arm2))],
            });
            for c in [10, 20, 30] {
                ops.push(HbcOp::LoadConstInt {
                    dst: Reg(1),
                    value: c,
                });
                ops.push(HbcOp::Jmp {
                    target: Label(sw2_target),
                });
            }
            assert_eq!(ops.len() as u32, sw2_target);
            let end_lbl = Label((ops.len() + 1) as u32);
            ops.push(HbcOp::SwitchImm {
                val: Reg(1),
                table_offset: 0,
                default_target: end_lbl,
                min: 100,
                max: 101,
                cases: vec![(100, Label(sw1_idx as u32)), (101, end_lbl)],
            });
            ops.push(HbcOp::Ret { value: Reg(1) });

            let enc = encode(HbcVersion::V96, &ops, base_align).expect("encode multi-switch");
            let expected_pad = jump_table_padding_len(enc.code.len(), base_align);
            assert_eq!(enc.jump_tables.len(), expected_pad + (3 + 2) * 4);
            assert!(
                ((usize::from(base_align) + enc.code.len() + expected_pad) & 3) == 0,
                "jump table start must be 4-byte file-aligned"
            );

            let dec = decode(
                HbcVersion::V96,
                CodeSlice::new(&enc.code, &enc.jump_tables, base_align),
            )
            .expect("decode multi-switch");
            assert_eq!(dec.len(), ops.len());
            for (got, want) in dec.iter().zip(ops.iter()) {
                assert!(got.op.semantic_eq(want));
            }

            // Also verify straddling `CodeSlice` where 2 bytes of `jump_tables` sit at the end of
            // virtual `code || tail` split boundary (no instruction in `jump_tables`, so test
            // `CodeSlice::read_i32_le_virtual` directly!).
            let mut combined = enc.code.clone();
            combined.extend_from_slice(&enc.jump_tables);
            let split_at = enc.code.len() + expected_pad + 2; // mid-i32 boundary!
            let straddle = CodeSlice::new(&combined[..split_at], &combined[split_at..], base_align);
            let first_entry_pos = enc.code.len() + expected_pad;
            assert!(straddle.read_i32_le_virtual(first_entry_pos).is_some());
        }
    }
}

#[test]
fn fenwick_branch_relaxation_widens_past_200_bytes_and_handles_cascading_jumps() {
    // 1. Span > 200 bytes forward and backward across `Jmp` and conditional `JLess`:
    let mut ops = Vec::new();
    ops.push(HbcOp::Jmp { target: Label(0) }); // patched below to skip body (`> 200` bytes)
    let loop_head = Label(1);
    for i in 0..80 {
        // Each `LoadConstInt` with value > 255 is 6 bytes -> 80 * 6 = 480 bytes (> 200 bytes!)
        ops.push(HbcOp::LoadConstInt {
            dst: Reg((i % 8) as u32),
            value: 1_000 + i,
        });
    }
    let after_body = Label((ops.len() + 1) as u32);
    ops[0] = HbcOp::Jmp { target: after_body };
    ops.push(HbcOp::JLess {
        target: loop_head, // backward jump `-482` bytes -> must widen to `JLessLong`!
        lhs: Reg(0),
        rhs: Reg(1),
    });
    ops.push(HbcOp::Ret { value: Reg(0) });

    let enc = encode(HbcVersion::V96, &ops, 0).expect("encode >200B jumps");
    let dec = decode(HbcVersion::V96, CodeSlice::from_code(&enc.code)).expect("decode >200B jumps");
    assert_eq!(dec[0].raw_mnemonic, RawMnemonic::JmpLong);
    assert_eq!(dec[0].byte_len, 5);
    assert_eq!(
        dec[0].primary_jump_displacement(&dec),
        Some((dec[after_body.0 as usize].byte_offset as i32) - (dec[0].byte_offset as i32))
    );
    assert_eq!(dec[81].raw_mnemonic, RawMnemonic::JLessLong);
    assert_eq!(dec[81].byte_len, 7);
    assert!(dec[81].primary_jump_displacement(&dec).unwrap() < -400);

    // 2. Cascading Szymanski chain reaction:
    // Outer jump A initially spans `2 (A) + 2 (B) + 123 (123 * 1B Debugger) = 127` bytes (`Addr8` max!).
    // Inner jump B jumps over both the 123 `Debugger`s AND a trailing 10-byte block (`2 + 123 + 10 = 135 > 127`),
    // so B widens from 2B (`Jmp`) -> 5B (`JmpLong`, +3 bytes), pushing outer jump A's span from `127` -> `130`,
    // forcing outer jump A to ALSO widen to `JmpLong` on the next sweep!
    let mut cascade = Vec::new();
    cascade.push(HbcOp::Jmp { target: Label(0) }); // A at idx 0
    cascade.push(HbcOp::Jmp { target: Label(0) }); // B at idx 1
    for _ in 0..123 {
        cascade.push(HbcOp::Debugger); // 1 byte each
    }
    let a_target = Label(cascade.len() as u32); // initially at offset 2 + 2 + 123 = 127!
    for _ in 0..10 {
        cascade.push(HbcOp::Debugger);
    }
    let b_target = Label(cascade.len() as u32);
    cascade.push(HbcOp::Ret { value: Reg(0) });
    cascade[0] = HbcOp::Jmp { target: a_target };
    cascade[1] = HbcOp::Jmp { target: b_target };

    let c_enc = encode(HbcVersion::V96, &cascade, 0).expect("encode cascading jumps");
    let c_dec =
        decode(HbcVersion::V96, CodeSlice::from_code(&c_enc.code)).expect("decode cascading jumps");
    assert_eq!(c_dec[1].raw_mnemonic, RawMnemonic::JmpLong);
    assert_eq!(
        c_dec[0].raw_mnemonic,
        RawMnemonic::JmpLong,
        "outer jump A must cascade-widen once inner jump B widens by +3 bytes"
    );
    assert_eq!(c_dec[0].op, HbcOp::Jmp { target: a_target });
    assert_eq!(c_dec[1].op, HbcOp::Jmp { target: b_target });

    // 3. Exact `i8::MAX` (`+127`) stays short (`Jmp`, 2 bytes):
    let mut exact127 = Vec::new();
    exact127.push(HbcOp::Jmp { target: Label(126) }); // 2B Jmp + 125 * 1B Debugger = +127!
    for _ in 0..125 {
        exact127.push(HbcOp::Debugger);
    }
    exact127.push(HbcOp::Ret { value: Reg(0) });
    let e_enc = encode(HbcVersion::V96, &exact127, 0).expect("encode +127");
    let e_dec = decode(HbcVersion::V96, CodeSlice::from_code(&e_enc.code)).expect("decode +127");
    assert_eq!(e_dec[0].raw_mnemonic, RawMnemonic::Jmp);
    assert_eq!(e_dec[0].primary_jump_displacement(&e_dec), Some(127));
}

fn build_shared_table_switches(ranges: &[(u32, u32)]) -> (Vec<u8>, usize) {
    let sw_op = RawMnemonic::SwitchImm
        .raw_opcode_in(HbcVersion::V96)
        .expect("SwitchImm in V96");
    let ret_op = RawMnemonic::Ret
        .raw_opcode_in(HbcVersion::V96)
        .expect("Ret in V96");
    let code_len = ranges.len() * 18 + 2;
    let pad = jump_table_padding_len(code_len, 0);
    let shared_table_pos = code_len + pad;

    let mut code = Vec::with_capacity(code_len);
    for (k, &(min, max)) in ranges.iter().enumerate() {
        let inst_off = k * 18;
        let table_offset = (shared_table_pos - inst_off) as u32;
        code.push(sw_op);
        code.push(0); // val = r0
        code.extend_from_slice(&table_offset.to_le_bytes());
        code.extend_from_slice(&0i32.to_le_bytes()); // default_rel = 0 -> self boundary
        code.extend_from_slice(&min.to_le_bytes());
        code.extend_from_slice(&max.to_le_bytes());
    }
    code.extend_from_slice(&[ret_op, 0]);
    assert_eq!(code.len(), code_len);
    (code, pad)
}

#[test]
fn enforces_per_switch_and_per_function_switch_case_budgets() {
    assert_eq!(MAX_SWITCH_CASES, 65_536);
    assert_eq!(MAX_FUNC_SWITCH_CASES, 262_144);

    // 1. Per-SwitchImm exact ceiling (`MAX_SWITCH_CASES == 65_536`) succeeds:
    let (code_ok1, pad_ok1) = build_shared_table_switches(&[(0, MAX_SWITCH_CASES - 1)]);
    let tail_ok1 = vec![0u8; pad_ok1 + (MAX_SWITCH_CASES as usize) * 4];
    let dec_ok1 = decode(HbcVersion::V96, CodeSlice::new(&code_ok1, &tail_ok1, 0))
        .expect("exact MAX_SWITCH_CASES allowed");
    let HbcOp::SwitchImm { ref cases, .. } = dec_ok1[0].op else {
        panic!("expected SwitchImm");
    };
    assert_eq!(cases.len(), MAX_SWITCH_CASES as usize);

    // 2. Per-SwitchImm `> MAX_SWITCH_CASES` (`65_537`) fails in O(1) before touching `tail` or allocating:
    let (code_over1, pad_over1) = build_shared_table_switches(&[(0, MAX_SWITCH_CASES)]);
    assert_eq!(
        decode(HbcVersion::V96, CodeSlice::from_code(&code_over1)),
        Err(IsaError::InvalidSwitchBounds {
            offset: 0,
            min: 0,
            max: MAX_SWITCH_CASES,
        })
    );
    let full_tail_over1 = vec![0u8; pad_over1 + ((MAX_SWITCH_CASES as usize) + 1) * 4];
    assert_eq!(
        decode(
            HbcVersion::V96,
            CodeSlice::new(&code_over1, &full_tail_over1, 0)
        ),
        Err(IsaError::InvalidSwitchBounds {
            offset: 0,
            min: 0,
            max: MAX_SWITCH_CASES,
        })
    );
    let high_min = u32::MAX - MAX_SWITCH_CASES;
    let (code_high, _) = build_shared_table_switches(&[(high_min, u32::MAX)]);
    assert_eq!(
        decode(HbcVersion::V96, CodeSlice::from_code(&code_high)),
        Err(IsaError::InvalidSwitchBounds {
            offset: 0,
            min: high_min,
            max: u32::MAX,
        })
    );

    // 3. Per-function shared-table exact ceiling (`4 * 65_536 == 262_144 == MAX_FUNC_SWITCH_CASES`) succeeds:
    let four_full = [(0, MAX_SWITCH_CASES - 1); 4];
    let (code_ok4, pad_ok4) = build_shared_table_switches(&four_full);
    let shared_tail4 = vec![0u8; pad_ok4 + (MAX_SWITCH_CASES as usize) * 4];
    let dec_ok4 = decode(HbcVersion::V96, CodeSlice::new(&code_ok4, &shared_tail4, 0))
        .expect("exact MAX_FUNC_SWITCH_CASES allowed");
    assert_eq!(dec_ok4.len(), 5);

    // 4. Shared-table multi-SwitchImm exceeding `MAX_FUNC_SWITCH_CASES` (`262_144 + 1` and `5 * 65_536`) is rejected:
    let four_plus_one = [
        (0, MAX_SWITCH_CASES - 1),
        (0, MAX_SWITCH_CASES - 1),
        (0, MAX_SWITCH_CASES - 1),
        (0, MAX_SWITCH_CASES - 1),
        (0, 0),
    ];
    let (code_over_fn1, pad_over_fn1) = build_shared_table_switches(&four_plus_one);
    let shared_tail5 = vec![0u8; pad_over_fn1 + (MAX_SWITCH_CASES as usize) * 4];
    assert_eq!(
        decode(
            HbcVersion::V96,
            CodeSlice::new(&code_over_fn1, &shared_tail5, 0)
        ),
        Err(IsaError::SwitchBudgetExceeded {
            offset: 4 * 18,
            accumulated: MAX_FUNC_SWITCH_CASES + 1,
            limit: MAX_FUNC_SWITCH_CASES,
        })
    );

    let six_full = [(0, MAX_SWITCH_CASES - 1); 6];
    let (code_over_fn6, pad_over_fn6) = build_shared_table_switches(&six_full);
    let shared_tail6 = vec![0u8; pad_over_fn6 + (MAX_SWITCH_CASES as usize) * 4];
    assert_eq!(
        decode(
            HbcVersion::V96,
            CodeSlice::new(&code_over_fn6, &shared_tail6, 0)
        ),
        Err(IsaError::SwitchBudgetExceeded {
            offset: 4 * 18,
            accumulated: 5 * (MAX_SWITCH_CASES as usize),
            limit: MAX_FUNC_SWITCH_CASES,
        })
    );
}
