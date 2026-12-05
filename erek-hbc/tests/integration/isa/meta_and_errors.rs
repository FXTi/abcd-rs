//! Metadata overlay parity, `HbcBuiltin` version-shift, malformed-input error, and `256 KiB`-stack tests.

use std::collections::BTreeMap;

use erek_hbc::isa::{
    CodeSlice, HbcBuiltin, HbcBuiltinKind, HbcOp, HbcOpFlags, HbcRegexOpcode, HbcVersion, IsaError,
    Label, OperandType, RawMnemonic, Reg, call_arg_reg, call_this_reg, decode, encode,
};

#[derive(Debug, PartialEq, Eq)]
struct OverlayEntry {
    may_throw: bool,
    reads: Vec<u8>,
    writes: Vec<u8>,
    reads_frame_args: bool,
    doc_sha256: String,
}

fn parse_u8_list(raw: &str) -> Vec<u8> {
    let inner = raw.trim().trim_start_matches('[').trim_end_matches(']');
    if inner.trim().is_empty() {
        return Vec::new();
    }
    inner
        .split(',')
        .map(|s| s.trim().parse::<u8>().expect("valid u8 index"))
        .collect()
}

fn load_overlay_toml() -> BTreeMap<String, OverlayEntry> {
    let text = include_str!("../../../spec/overlay.toml");
    let mut map = BTreeMap::new();
    let mut current_name: Option<String> = None;
    let mut may_throw = None;
    let mut reads = None;
    let mut writes = None;
    let mut reads_frame_args = false;
    let mut doc_sha256 = None;

    let flush = |map: &mut BTreeMap<String, OverlayEntry>,
                 name: Option<String>,
                 mt: Option<bool>,
                 r: Option<Vec<u8>>,
                 w: Option<Vec<u8>>,
                 rfa: bool,
                 doc: Option<String>| {
        if let Some(n) = name {
            map.insert(
                n,
                OverlayEntry {
                    may_throw: mt.expect("may_throw"),
                    reads: r.expect("reads"),
                    writes: w.expect("writes"),
                    reads_frame_args: rfa,
                    doc_sha256: doc.expect("doc_sha256"),
                },
            );
        }
    };

    for raw_line in text.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if let Some(sec) = line
            .strip_prefix("[opcodes.")
            .and_then(|s| s.strip_suffix(']'))
        {
            flush(
                &mut map,
                current_name.take(),
                may_throw.take(),
                reads.take(),
                writes.take(),
                reads_frame_args,
                doc_sha256.take(),
            );
            current_name = Some(sec.to_owned());
            reads_frame_args = false;
            continue;
        }
        let (k, v) = line.split_once('=').expect("key = val");
        let k = k.trim();
        let v = v.trim();
        match k {
            "may_throw" => may_throw = Some(v == "true"),
            "reads" => reads = Some(parse_u8_list(v)),
            "writes" => writes = Some(parse_u8_list(v)),
            "reads_frame_args" => reads_frame_args = v == "true",
            "doc_sha256" => doc_sha256 = Some(v.trim_matches('"').to_owned()),
            other => panic!("unexpected overlay key: {other}"),
        }
    }
    flush(
        &mut map,
        current_name,
        may_throw,
        reads,
        writes,
        reads_frame_args,
        doc_sha256,
    );
    map
}

#[test]
fn overlay_toml_and_hbc_op_reg_visitors_match_across_all_264_mnemonics() {
    use std::collections::BTreeSet;

    let overlay = load_overlay_toml();
    assert_eq!(overlay.len(), RawMnemonic::COUNT);
    assert_eq!(RawMnemonic::COUNT, 264);

    let mut decoded_mnems = BTreeSet::new();

    for &mnem in RawMnemonic::ALL {
        let ov = overlay.get(mnem.name()).expect("overlay entry exists");
        let meta = mnem.opcode_meta();
        assert_eq!(ov.may_throw, meta.may_throw, "may_throw on {}", mnem.name());
        assert_eq!(ov.reads, meta.reads, "reads on {}", mnem.name());
        assert_eq!(ov.writes, meta.writes, "writes on {}", mnem.name());
        assert_eq!(
            ov.reads_frame_args,
            meta.reads_frame_args,
            "reads_frame_args on {}",
            mnem.name()
        );
        assert_eq!(
            ov.doc_sha256,
            mnem.doc_sha256(),
            "doc_sha256 on {}",
            mnem.name()
        );

        // Synthesize a single-instruction slice in every representative version (`V96, V98, V99`)
        // supporting `mnem` with distinct register numbers `10 + idx` for every operand position,
        // decode into `HbcOp`, and verify `for_each_reg_read` and `for_each_reg_write` match!
        for ver in [HbcVersion::V96, HbcVersion::V98, HbcVersion::V99] {
            let Some(opcode) = mnem.raw_opcode_in(ver) else {
                continue;
            };
            decoded_mnems.insert(mnem);
            let sig = mnem.operand_types(ver).expect("operands in version");
            let mut code = vec![opcode];
            let mut tail = Vec::new();
            for (idx, &ot) in sig.iter().enumerate() {
                let distinct_reg = (10 + idx) as u8;
                match ot {
                    OperandType::Reg8 => code.push(distinct_reg),
                    OperandType::Reg32 => {
                        code.extend_from_slice(&u32::from(distinct_reg).to_le_bytes())
                    }
                    OperandType::UInt8 | OperandType::Addr8 => code.push(0),
                    OperandType::UInt16 => code.extend_from_slice(&0u16.to_le_bytes()),
                    OperandType::UInt32 | OperandType::Addr32 | OperandType::Imm32 => {
                        code.extend_from_slice(&0u32.to_le_bytes());
                    }
                    OperandType::Double => code.extend_from_slice(&0u64.to_le_bytes()),
                }
            }
            if matches!(mnem, RawMnemonic::SwitchImm | RawMnemonic::UIntSwitchImm) {
                // Point `table_offset` (`code[2..6]`) into `tail` (`20`), where `0i32` targets offset `0`!
                code[2..6].copy_from_slice(&20u32.to_le_bytes());
                tail.extend_from_slice(&[0u8; 8]);
            } else if mnem == RawMnemonic::StringSwitchImm {
                // Point `table_offset` (`code[6..10]`) into `tail` (`20`), `num_cases = 1` (`code[14..18]`).
                code[6..10].copy_from_slice(&20u32.to_le_bytes());
                code[14..18].copy_from_slice(&1u32.to_le_bytes());
                tail.extend_from_slice(&[0u8; 16]);
            }

            let dec = decode(ver, CodeSlice::new(&code, &tail, 0)).unwrap_or_else(|e| {
                panic!("decode synthetic {} in {ver:?} failed: {e}", mnem.name())
            });
            assert_eq!(dec.len(), 1);
            let op = &dec[0].op;
            assert_eq!(
                op.may_throw(),
                ov.may_throw,
                "HbcOp::may_throw on {mnem:?} ({ver:?})"
            );
            assert_eq!(
                op.flags().contains(HbcOpFlags::MAY_THROW),
                ov.may_throw,
                "HbcOpFlags::MAY_THROW on {mnem:?} ({ver:?})"
            );
            assert_eq!(
                op.is_terminator(),
                mnem.op_flags().contains(HbcOpFlags::IS_TERMINATOR),
                "is_terminator on {mnem:?} ({ver:?})"
            );

            let mut got_reads = Vec::new();
            op.for_each_reg_read(|r| got_reads.push(r));
            let want_reads: Vec<Reg> = mnem
                .reads_in(ver)
                .iter()
                .map(|&pos| Reg(u32::from(9 + pos)))
                .collect();
            assert_eq!(
                got_reads,
                want_reads,
                "for_each_reg_read mismatch on {} in {ver:?}",
                mnem.name()
            );

            let mut got_writes = Vec::new();
            op.for_each_reg_write(|r| got_writes.push(r));
            let want_writes: Vec<Reg> = ov
                .writes
                .iter()
                .map(|&pos| Reg(u32::from(9 + pos)))
                .collect();
            assert_eq!(
                got_writes,
                want_writes,
                "for_each_reg_write mismatch on {} in {ver:?}",
                mnem.name()
            );
        }
    }

    assert_eq!(decoded_mnems.len(), RawMnemonic::COUNT);
}

#[test]
fn frame_tail_call_argument_registers_match_hermes_stack_frame_layout() {
    // Matches `Function<foo>1(4 params, 21 registers)` from `hermesc`:
    // `Call r1, r6, 7` reads `callee = r6`, `this = r14`, `arg0..arg5 = r13..=r8`.
    assert_eq!(call_this_reg(21), Some(Reg(14)));
    assert_eq!(call_arg_reg(21, 0), Some(Reg(14)));
    assert_eq!(call_arg_reg(21, 6), Some(Reg(8)));
    assert_eq!(call_this_reg(6), None);

    let call_op = HbcOp::Call {
        dst: Reg(1),
        callee: Reg(6),
        argc: 7,
    };
    let mut reads = Vec::new();
    call_op.for_each_reg_read_with_frame(21, |r| reads.push(r));
    assert_eq!(
        reads,
        vec![
            Reg(6),
            Reg(14),
            Reg(13),
            Reg(12),
            Reg(11),
            Reg(10),
            Reg(9),
            Reg(8)
        ]
    );

    // Matches `Function<checkOps>1(7 params, 17 registers)` from `hermesc`:
    // `CallBuiltin r0, "Math.pow", 3` sets `thisArg` (`r10`) to `undefined` and reads `r9, r8`!
    let builtin_call = HbcOp::CallBuiltin {
        dst: Reg(0),
        builtin_idx: 19,
        argc: 3,
    };
    let mut b_reads = Vec::new();
    builtin_call.for_each_reg_read_with_frame(17, |r| b_reads.push(r));
    assert_eq!(b_reads, vec![Reg(9), Reg(8)]);
}

#[test]
fn resolves_hbc_builtin_version_index_shifts_across_v84_v89_v90_v94_v96() {
    // `ArrayBuffer.isView` (1), `Date.now` (3), and `Math.random` (22) exist in v84/v85, removed in v89+:
    assert_eq!(
        HbcBuiltin::from_index(HbcVersion::V84, 1),
        Some(HbcBuiltin::ArrayBufferIsView)
    );
    assert_eq!(
        HbcBuiltin::from_index(HbcVersion::V85, 22),
        Some(HbcBuiltin::MathRandom)
    );
    assert_eq!(HbcBuiltin::MathRandom.to_index(HbcVersion::V89), None);

    // `Math.pow` shifted from 21 (v84/v85) -> 19 (v89..v96):
    assert_eq!(HbcBuiltin::MathPow.to_index(HbcVersion::V84), Some(21));
    assert_eq!(HbcBuiltin::MathPow.to_index(HbcVersion::V89), Some(19));
    assert_eq!(HbcBuiltin::MathPow.to_index(HbcVersion::V96), Some(19));

    // `HermesBuiltin.requireFast` shifted from 41 (v84/v85) -> 38 (v89..v96):
    assert_eq!(
        HbcBuiltin::HermesBuiltinRequireFast.to_index(HbcVersion::V84),
        Some(41)
    );
    assert_eq!(
        HbcBuiltin::HermesBuiltinRequireFast.to_index(HbcVersion::V89),
        Some(38)
    );

    // `initRegexNamedGroups` added in v90; `getOriginalNativeErrorConstructor` added in v94:
    assert_eq!(
        HbcBuiltin::HermesBuiltinInitRegexNamedGroups.to_index(HbcVersion::V89),
        None
    );
    assert!(
        HbcBuiltin::HermesBuiltinInitRegexNamedGroups
            .to_index(HbcVersion::V90)
            .is_some()
    );
    assert_eq!(
        HbcBuiltin::HermesBuiltinGetOriginalNativeErrorConstructor.to_index(HbcVersion::V90),
        None
    );
    assert!(
        HbcBuiltin::HermesBuiltinGetOriginalNativeErrorConstructor
            .to_index(HbcVersion::V94)
            .is_some()
    );

    // `GetBuiltinClosure` resolves JS builtin `HermesBuiltin.spawnAsync`:
    let spawn_idx = HbcBuiltin::HermesBuiltinSpawnAsync
        .to_index(HbcVersion::V96)
        .unwrap();
    let get_closure = HbcOp::GetBuiltinClosure {
        dst: Reg(0),
        builtin_idx: spawn_idx,
    };
    let resolved = get_closure.resolved_builtin(HbcVersion::V96).unwrap();
    assert_eq!(resolved, HbcBuiltin::HermesBuiltinSpawnAsync);
    assert_eq!(resolved.kind(), HbcBuiltinKind::PrivateJs("spawnAsync"));

    // Regex opcodes `0..=28` round-trip cleanly:
    for raw in 0u8..=28 {
        let re_op = HbcRegexOpcode::from_u8(raw).expect("valid regex opcode");
        assert!(!re_op.name().is_empty());
    }
    assert_eq!(HbcRegexOpcode::from_u8(29), None);
}

#[test]
fn rejects_malformed_truncated_and_adversarial_inputs_without_panicking() {
    // 1. InvalidOpcode
    assert_eq!(
        decode(HbcVersion::V96, CodeSlice::from_code(&[0xFF])),
        Err(IsaError::InvalidOpcode {
            version: HbcVersion::V96,
            offset: 0,
            opcode: 0xFF,
        })
    );

    // 2. TruncatedInstruction (e.g. `LoadConstDouble` missing bytes)
    let ld_double_op = RawMnemonic::LoadConstDouble
        .raw_opcode_in(HbcVersion::V96)
        .unwrap();
    assert_eq!(
        decode(
            HbcVersion::V96,
            CodeSlice::from_code(&[ld_double_op, 0, 1, 2, 3])
        ),
        Err(IsaError::TruncatedInstruction {
            offset: 0,
            mnemonic: RawMnemonic::LoadConstDouble,
            expected_len: 10,
            remaining: 5,
        })
    );

    // 3. InvalidJumpTarget: negative, past-EOF, and mid-instruction
    let jmp_op = RawMnemonic::Jmp.raw_opcode_in(HbcVersion::V96).unwrap();
    assert_eq!(
        decode(
            HbcVersion::V96,
            CodeSlice::from_code(&[jmp_op, (-4i8) as u8])
        ),
        Err(IsaError::InvalidJumpTarget {
            offset: 0,
            target: -4,
        })
    );
    assert_eq!(
        decode(HbcVersion::V96, CodeSlice::from_code(&[jmp_op, 10])),
        Err(IsaError::InvalidJumpTarget {
            offset: 0,
            target: 10,
        })
    );
    // Mid-instruction jump landing at byte 3 inside a 6-byte `LoadConstInt`:
    let ld_int_op = RawMnemonic::LoadConstInt
        .raw_opcode_in(HbcVersion::V96)
        .unwrap();
    let mid_jump = [jmp_op, 3, ld_int_op, 0, 1, 0, 0, 0];
    assert_eq!(
        decode(HbcVersion::V96, CodeSlice::from_code(&mid_jump)),
        Err(IsaError::InvalidJumpTarget {
            offset: 0,
            target: 3,
        })
    );

    // 4. InvalidSwitchBounds (`min > max`)
    let sw_op = RawMnemonic::SwitchImm
        .raw_opcode_in(HbcVersion::V96)
        .unwrap();
    let mut bad_bounds = vec![sw_op, 0];
    bad_bounds.extend_from_slice(&18u32.to_le_bytes()); // table_offset
    bad_bounds.extend_from_slice(&0i32.to_le_bytes()); // default_rel -> self
    bad_bounds.extend_from_slice(&20u32.to_le_bytes()); // min = 20
    bad_bounds.extend_from_slice(&10u32.to_le_bytes()); // max = 10 (< min!)
    assert_eq!(
        decode(HbcVersion::V96, CodeSlice::from_code(&bad_bounds)),
        Err(IsaError::InvalidSwitchBounds {
            offset: 0,
            min: 20,
            max: 10,
        })
    );

    // 5. Adversarial `min = 0, max = u32::MAX` (16 GiB table claim) fails in O(1) with zero allocation!
    let mut huge_switch = vec![sw_op, 0];
    huge_switch.extend_from_slice(&20u32.to_le_bytes());
    huge_switch.extend_from_slice(&0i32.to_le_bytes());
    huge_switch.extend_from_slice(&0u32.to_le_bytes());
    huge_switch.extend_from_slice(&u32::MAX.to_le_bytes());
    assert_eq!(
        decode(HbcVersion::V96, CodeSlice::new(&huge_switch, &[0u8; 16], 0)),
        Err(IsaError::InvalidSwitchBounds {
            offset: 0,
            min: 0,
            max: u32::MAX,
        })
    );

    // 5b. TruncatedSwitchTable when `count <= MAX_SWITCH_CASES` but `tail` is too short:
    let mut trunc_switch = vec![sw_op, 0];
    trunc_switch.extend_from_slice(&20u32.to_le_bytes());
    trunc_switch.extend_from_slice(&0i32.to_le_bytes());
    trunc_switch.extend_from_slice(&0u32.to_le_bytes());
    trunc_switch.extend_from_slice(&10u32.to_le_bytes()); // 11 cases * 4B = 44B > 16B tail
    assert!(matches!(
        decode(
            HbcVersion::V96,
            CodeSlice::new(&trunc_switch, &[0u8; 16], 0)
        ),
        Err(IsaError::TruncatedSwitchTable { offset: 0, .. })
    ));

    // 6. Encoder validation errors (`LabelOutOfBounds`, `OperandOutOfRange`, `InvalidSwitchCases`)
    assert!(matches!(
        encode(HbcVersion::V96, &[HbcOp::Jmp { target: Label(5) }], 0),
        Err(IsaError::LabelOutOfBounds {
            label: Label(5),
            inst_count: 1
        })
    ));
    assert!(matches!(
        encode(
            HbcVersion::V96,
            &[HbcOp::Add {
                dst: Reg(256),
                lhs: Reg(0),
                rhs: Reg(1)
            }],
            0
        ),
        Err(IsaError::OperandOutOfRange { op_name: "Add", .. })
    ));
    assert!(matches!(
        encode(
            HbcVersion::V96,
            &[HbcOp::SwitchImm {
                val: Reg(0),
                table_offset: 0,
                default_target: Label(0),
                min: 0,
                max: 2,
                cases: vec![(0, Label(0)), (2, Label(0))],
            }],
            0
        ),
        Err(IsaError::InvalidSwitchCases {
            min: 0,
            max: 2,
            cases_len: 2
        })
    ));
}

#[test]
fn runs_large_encode_and_decode_within_256_kib_stack_budget() {
    let handle = std::thread::Builder::new()
        .name("hbc-isa-256k".to_owned())
        .stack_size(256 * 1024)
        .spawn(|| {
            let mut ops = Vec::with_capacity(2_002);
            ops.push(HbcOp::Jmp {
                target: Label(2_001),
            });
            for i in 0..2_000 {
                ops.push(HbcOp::LoadConstInt {
                    dst: Reg((i % 16) as u32),
                    value: i * 10,
                });
            }
            ops.push(HbcOp::Ret { value: Reg(0) });
            let enc = encode(HbcVersion::V96, &ops, 2).expect("encode on 256 KiB stack");
            let dec = decode(
                HbcVersion::V96,
                CodeSlice::new(&enc.code, &enc.jump_tables, 2),
            )
            .expect("decode on 256 KiB stack");
            assert_eq!(dec.len(), 2_002);
        })
        .expect("spawn 256 KiB thread");
    handle.join().expect("256 KiB thread succeeded");
}
