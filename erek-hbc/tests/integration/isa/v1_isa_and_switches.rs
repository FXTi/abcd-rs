//! Hermes V1 (`v98`–`v99`) ISA tests: signature-split `*V98` ops, `UIntSwitchImm` +
//! `StringSwitchImm` table ordering, `JmpTypeOfIs` & `JmpBuiltinIs[Not]` relaxation,
//! `PrivateIsIn` / `AddOwnPrivateBySym` / `Create*Class` reg visitors, and `V98` frame layout.

use erek_hbc::isa::{
    CALLER_EXTRA_REGISTERS_AT_END, CALLER_EXTRA_REGISTERS_AT_END_V98, CodeSlice, FunctionId,
    HbcBuiltin, HbcOp, HbcOpFlags, HbcVersion, IsaError, Label, MAX_FUNC_SWITCH_CASES,
    MAX_SWITCH_CASES, RawMnemonic, Reg, ShapeId, StringId, call_arg_reg, call_arg_reg_for,
    call_this_reg, call_this_reg_for, caller_extra_registers_at_end, decode, encode,
    jump_table_padding_len,
};

#[test]
fn shape_id_and_version_suffixed_v98_families_enforce_strict_version_boundaries() {
    assert_eq!(ShapeId(0).to_string(), "sh0");
    assert_eq!(ShapeId(42).to_string(), "sh42");
    assert!(ShapeId(1) < ShapeId(2));

    let legacy_variants = [
        (
            "CreateEnvironment",
            HbcOp::CreateEnvironment { dst: Reg(0) },
        ),
        (
            "GetEnvironment",
            HbcOp::GetEnvironment {
                dst: Reg(0),
                depth: 1,
            },
        ),
        (
            "DelByVal",
            HbcOp::DelByVal {
                dst: Reg(0),
                obj: Reg(1),
                key: Reg(2),
            },
        ),
        (
            "NewObjectWithBuffer",
            HbcOp::NewObjectWithBuffer {
                dst: Reg(0),
                size_hint: 2,
                static_elements: 2,
                key_buf_idx: 0,
                val_buf_idx: 4,
            },
        ),
    ];

    let v98_variants = [
        (
            "CreateEnvironmentV98",
            HbcOp::CreateEnvironmentV98 {
                dst: Reg(0),
                parent_env: Reg(1),
                size: 16,
            },
        ),
        (
            "GetEnvironmentV98",
            HbcOp::GetEnvironmentV98 {
                dst: Reg(0),
                env: Reg(1),
                level: 2,
            },
        ),
        (
            "DelByValV98",
            HbcOp::DelByValV98 {
                dst: Reg(0),
                obj: Reg(1),
                key: Reg(2),
                is_strict: 1,
            },
        ),
        (
            "NewObjectWithBufferV98",
            HbcOp::NewObjectWithBufferV98 {
                dst: Reg(0),
                shape_id: ShapeId(7),
                val_buf_idx: 12,
            },
        ),
    ];

    for (expected_name, op) in &legacy_variants {
        assert!(encode(HbcVersion::V96, std::slice::from_ref(op), 0).is_ok());
        for v1 in [HbcVersion::V98, HbcVersion::V99] {
            assert_eq!(
                encode(v1, std::slice::from_ref(op), 0),
                Err(IsaError::UnsupportedInVersion {
                    version: v1,
                    op_name: expected_name,
                })
            );
        }
    }

    for (expected_name, op) in &v98_variants {
        for legacy in [HbcVersion::V84, HbcVersion::V96] {
            assert_eq!(
                encode(legacy, std::slice::from_ref(op), 0),
                Err(IsaError::UnsupportedInVersion {
                    version: legacy,
                    op_name: expected_name,
                })
            );
        }
        for v1 in [HbcVersion::V98, HbcVersion::V99] {
            let enc = encode(v1, std::slice::from_ref(op), 0).expect("encode *V98 in V1");
            let dec = decode(v1, CodeSlice::from_code(&enc.code)).expect("decode *V98 in V1");
            assert_eq!(&dec[0].op, op);
        }
    }

    // `NewObjectWithBufferV98` selects `NewObjectWithBuffer` (`u16, u16`) vs `NewObjectWithBufferLong` (`u32, u32`):
    let narrow_and_wide = [
        HbcOp::NewObjectWithBufferV98 {
            dst: Reg(0),
            shape_id: ShapeId(u32::from(u16::MAX)),
            val_buf_idx: u32::from(u16::MAX),
        },
        HbcOp::NewObjectWithBufferV98 {
            dst: Reg(1),
            shape_id: ShapeId(u32::from(u16::MAX) + 1),
            val_buf_idx: 4,
        },
        HbcOp::NewObjectWithBufferV98 {
            dst: Reg(2),
            shape_id: ShapeId(3),
            val_buf_idx: u32::from(u16::MAX) + 1,
        },
    ];
    let enc_obj = encode(HbcVersion::V99, &narrow_and_wide, 0).unwrap();
    let dec_obj = decode(HbcVersion::V99, CodeSlice::from_code(&enc_obj.code)).unwrap();
    assert_eq!(dec_obj[0].raw_mnemonic, RawMnemonic::NewObjectWithBuffer);
    assert_eq!(dec_obj[0].byte_len, 6);
    assert_eq!(
        dec_obj[1].raw_mnemonic,
        RawMnemonic::NewObjectWithBufferLong
    );
    assert_eq!(dec_obj[1].byte_len, 10);
    assert_eq!(
        dec_obj[2].raw_mnemonic,
        RawMnemonic::NewObjectWithBufferLong
    );

    // `CacheNewObject` is `v98` only; `NewTypedObjectWithBuffer` and `ToUint32` are `v99+`:
    let cache_new = [HbcOp::CacheNewObject {
        dst: Reg(0),
        constructor: Reg(1),
        keys_shape_id: ShapeId(5),
        cache_idx: 0,
    }];
    assert!(encode(HbcVersion::V98, &cache_new, 0).is_ok());
    assert_eq!(
        encode(HbcVersion::V99, &cache_new, 0),
        Err(IsaError::UnsupportedInVersion {
            version: HbcVersion::V99,
            op_name: "CacheNewObject",
        })
    );

    let typed_obj = [HbcOp::NewTypedObjectWithBuffer {
        dst: Reg(0),
        parent: Reg(1),
        shape_id: ShapeId(3),
        val_buf_idx: 8,
        non_enumerable: 1,
    }];
    let to_u32 = [HbcOp::ToUint32 {
        dst: Reg(0),
        src: Reg(1),
    }];
    assert_eq!(
        encode(HbcVersion::V98, &typed_obj, 0),
        Err(IsaError::UnsupportedInVersion {
            version: HbcVersion::V98,
            op_name: "NewTypedObjectWithBuffer",
        })
    );
    assert_eq!(
        encode(HbcVersion::V98, &to_u32, 0),
        Err(IsaError::UnsupportedInVersion {
            version: HbcVersion::V98,
            op_name: "ToUint32",
        })
    );
    assert!(encode(HbcVersion::V99, &typed_obj, 0).is_ok());
    assert!(encode(HbcVersion::V99, &to_u32, 0).is_ok());

    // `CallLong` was removed in `v98+`, so `Call { argc: 300 }` reports `OperandOutOfRange`:
    assert_eq!(
        encode(
            HbcVersion::V99,
            &[HbcOp::Call {
                dst: Reg(0),
                callee: Reg(1),
                argc: 300,
            }],
            0
        ),
        Err(IsaError::OperandOutOfRange {
            op_name: "Call",
            field: "argc",
            value: 300,
            max: 255,
        })
    );
}

#[test]
fn verifies_interpreter_grounded_private_sym_class_and_flag_semantics() {
    // 1. `PrivateIsIn`: wire `op4` is `Reg8`, but `Interpreter.cpp` reads it as a `u8` cache index!
    let priv_in = HbcOp::PrivateIsIn {
        dst: Reg(4),
        sym: Reg(7),
        obj: Reg(9),
        cache_idx: 250,
    };
    let enc = encode(HbcVersion::V99, std::slice::from_ref(&priv_in), 0).unwrap();
    assert_eq!(enc.code.len(), 5);
    assert_eq!(enc.code[4], 250);
    let dec = decode(HbcVersion::V99, CodeSlice::from_code(&enc.code)).unwrap();
    assert_eq!(dec[0].op, priv_in);

    let mut reads = Vec::new();
    let mut writes = Vec::new();
    priv_in.for_each_reg_read(|r| reads.push(r));
    priv_in.for_each_reg_write(|r| writes.push(r));
    assert_eq!(
        reads,
        vec![Reg(7), Reg(9)],
        "cache_idx must NOT be treated as a read register"
    );
    assert_eq!(writes, vec![Reg(4)]);
    assert!(priv_in.may_throw());

    // 2. `AddOwnPrivateBySym`: `obj = o[0], value = o[1], sym = o[2]`
    let add_priv = HbcOp::AddOwnPrivateBySym {
        obj: Reg(2),
        value: Reg(5),
        sym: Reg(8),
    };
    reads.clear();
    writes.clear();
    add_priv.for_each_reg_read(|r| reads.push(r));
    add_priv.for_each_reg_write(|r| writes.push(r));
    assert_eq!(reads, vec![Reg(2), Reg(5), Reg(8)]);
    assert!(writes.is_empty());
    assert!(add_priv.may_throw());

    // 3. `CreateBaseClass` & `CreateDerivedClass`: dual output registers `[dst_closure, dst_home_obj]` + `HAS_FUNCTION_ID`:
    let base_cls = HbcOp::CreateBaseClass {
        dst_closure: Reg(1),
        dst_home_obj: Reg(2),
        env: Reg(6),
        func_id: FunctionId(42),
    };
    reads.clear();
    writes.clear();
    base_cls.for_each_reg_read(|r| reads.push(r));
    base_cls.for_each_reg_write(|r| writes.push(r));
    assert_eq!(reads, vec![Reg(6)]);
    assert_eq!(writes, vec![Reg(1), Reg(2)]);
    assert!(
        base_cls
            .flags()
            .contains(HbcOpFlags::HAS_FUNCTION_ID | HbcOpFlags::MAY_THROW)
    );

    let derived_cls = HbcOp::CreateDerivedClass {
        dst_closure: Reg(3),
        dst_home_obj: Reg(4),
        env: Reg(6),
        super_class: Reg(10),
        func_id: FunctionId(90_000),
    };
    reads.clear();
    writes.clear();
    derived_cls.for_each_reg_read(|r| reads.push(r));
    derived_cls.for_each_reg_write(|r| writes.push(r));
    assert_eq!(reads, vec![Reg(6), Reg(10)]);
    assert_eq!(writes, vec![Reg(3), Reg(4)]);
    assert!(
        derived_cls
            .flags()
            .contains(HbcOpFlags::HAS_FUNCTION_ID | HbcOpFlags::MAY_THROW)
    );

    // 4. `DefineOwnById` carries `HAS_STRING_ID` on both narrow (`u16`) and wide (`u32`) forms:
    assert!(
        RawMnemonic::DefineOwnById
            .op_flags()
            .contains(HbcOpFlags::HAS_STRING_ID)
    );
    assert!(
        RawMnemonic::DefineOwnByIdLong
            .op_flags()
            .contains(HbcOpFlags::HAS_STRING_ID)
    );
    let def_own = HbcOp::DefineOwnById {
        obj: Reg(0),
        value: Reg(1),
        cache_idx: 0,
        name_id: StringId(12),
    };
    assert!(def_own.flags().contains(HbcOpFlags::HAS_STRING_ID));
}

#[test]
fn uint_switch_and_string_switch_coexist_with_canonical_table_ordering_across_all_alignments() {
    // Place `StringSwitchImm` BEFORE `UIntSwitchImm` in the instruction stream to prove
    // `encode` still emits all `UIntSwitchImm` jump tables FIRST and all `StringSwitchImm`
    // `(u32, i32)` tables IMMEDIATELY AFTER per `BytecodeFileFormat.h:444-448`!
    for ver in [HbcVersion::V98, HbcVersion::V99] {
        for base_align in 0u8..=3 {
            for pad_nops in 0usize..=3 {
                let mut ops = Vec::new();
                for _ in 0..pad_nops {
                    ops.push(HbcOp::Debugger);
                }
                let str_sw_idx = ops.len();
                let arm_a = (str_sw_idx + 1) as u32;
                let arm_b = arm_a + 2;
                let uint_sw_idx = arm_b + 2;
                let arm_u0 = uint_sw_idx + 1;
                let arm_u1 = arm_u0 + 2;
                let str_sw2_idx = arm_u1 + 2;
                let end_idx = str_sw2_idx + 1;

                ops.push(HbcOp::StringSwitchImm {
                    val: Reg(0),
                    table_id: 0,
                    default_target: Label(uint_sw_idx),
                    cases: vec![(StringId(11), Label(arm_a)), (StringId(22), Label(arm_b))],
                });
                ops.push(HbcOp::LoadConstInt {
                    dst: Reg(1),
                    value: 1,
                });
                ops.push(HbcOp::Jmp {
                    target: Label(uint_sw_idx),
                });
                ops.push(HbcOp::LoadConstInt {
                    dst: Reg(1),
                    value: 2,
                });
                ops.push(HbcOp::Jmp {
                    target: Label(uint_sw_idx),
                });
                assert_eq!(ops.len() as u32, uint_sw_idx);

                ops.push(HbcOp::UIntSwitchImm {
                    val: Reg(1),
                    default_target: Label(str_sw2_idx),
                    min: 100,
                    max: 101,
                    cases: vec![(100, Label(arm_u0)), (101, Label(arm_u1))],
                });
                ops.push(HbcOp::LoadConstInt {
                    dst: Reg(2),
                    value: 10,
                });
                ops.push(HbcOp::Jmp {
                    target: Label(str_sw2_idx),
                });
                ops.push(HbcOp::LoadConstInt {
                    dst: Reg(2),
                    value: 20,
                });
                ops.push(HbcOp::Jmp {
                    target: Label(str_sw2_idx),
                });
                assert_eq!(ops.len() as u32, str_sw2_idx);

                ops.push(HbcOp::StringSwitchImm {
                    val: Reg(0),
                    table_id: 1,
                    default_target: Label(end_idx),
                    cases: vec![(StringId(999), Label(arm_a))],
                });
                assert_eq!(ops.len() as u32, end_idx);
                ops.push(HbcOp::Ret { value: Reg(2) });

                let enc = encode(ver, &ops, base_align).expect("encode coexisting switches");
                let pad = jump_table_padding_len(enc.code.len(), base_align);
                // 2 UIntSwitchImm cases (8B) + 3 StringSwitchImm cases (24B) = 32B:
                assert_eq!(enc.jump_tables.len(), pad + 8 + 24);
                assert_eq!((usize::from(base_align) + enc.code.len() + pad) & 3, 0);

                // Verify `UIntSwitchImm` jump table is at `jump_tables[pad..pad + 8]`,
                // and `StringSwitchImm #0` (`StringId(11), StringId(22)`) starts at `jump_tables[pad + 8]`:
                let s0_pos = pad + 8;
                assert_eq!(
                    u32::from_le_bytes(enc.jump_tables[s0_pos..s0_pos + 4].try_into().unwrap()),
                    11
                );
                assert_eq!(
                    u32::from_le_bytes(
                        enc.jump_tables[s0_pos + 8..s0_pos + 12].try_into().unwrap()
                    ),
                    22
                );
                let s1_pos = pad + 8 + 16;
                assert_eq!(
                    u32::from_le_bytes(enc.jump_tables[s1_pos..s1_pos + 4].try_into().unwrap()),
                    999
                );

                // Decode and check bit-exact fixpoint:
                let dec = decode(ver, CodeSlice::new(&enc.code, &enc.jump_tables, base_align))
                    .expect("decode coexisting switches");
                let got_ops: Vec<HbcOp> = dec.iter().map(|i| i.op.clone()).collect();
                assert_eq!(got_ops, ops);
                let enc2 = encode(ver, &got_ops, base_align).expect("re-encode fixpoint");
                assert_eq!(enc, enc2);

                // Also verify `CodeSlice::read_u32_le_virtual` straddling the `code`/`tail` boundary:
                let mut combined = enc.code.clone();
                combined.extend_from_slice(&enc.jump_tables);
                let split_mid_u32 = enc.code.len() + s0_pos + 1;
                let straddle = CodeSlice::new(
                    &combined[..split_mid_u32],
                    &combined[split_mid_u32..],
                    base_align,
                );
                assert_eq!(
                    straddle.read_u32_le_virtual(enc.code.len() + s0_pos),
                    Some(11)
                );
            }
        }
    }
}

#[test]
fn string_switch_rejects_adversarial_bounds_truncation_and_budget_overflow() {
    let ssw_op = RawMnemonic::StringSwitchImm
        .raw_opcode_in(HbcVersion::V99)
        .unwrap();

    // 1. `num_cases = u32::MAX` fails in O(1) before allocation:
    let mut huge = vec![ssw_op, 0];
    huge.extend_from_slice(&0u32.to_le_bytes()); // table_id
    huge.extend_from_slice(&20u32.to_le_bytes()); // table_offset
    huge.extend_from_slice(&0i32.to_le_bytes()); // default_rel
    huge.extend_from_slice(&u32::MAX.to_le_bytes()); // num_cases
    assert_eq!(
        decode(HbcVersion::V99, CodeSlice::new(&huge, &[0u8; 32], 0)),
        Err(IsaError::InvalidSwitchBounds {
            offset: 0,
            min: 0,
            max: u32::MAX,
        })
    );

    // 2. `num_cases = 4` (`32` bytes needed) with truncated `16`-byte tail:
    let mut trunc = vec![ssw_op, 0];
    trunc.extend_from_slice(&0u32.to_le_bytes());
    trunc.extend_from_slice(&20u32.to_le_bytes());
    trunc.extend_from_slice(&0i32.to_le_bytes());
    trunc.extend_from_slice(&4u32.to_le_bytes());
    assert!(matches!(
        decode(HbcVersion::V99, CodeSlice::new(&trunc, &[0u8; 16], 0)),
        Err(IsaError::TruncatedSwitchTable { offset: 0, .. })
    ));

    // 3. Cumulative `UIntSwitchImm` + `StringSwitchImm` exceeding `MAX_FUNC_SWITCH_CASES`:
    let usw_op = RawMnemonic::UIntSwitchImm
        .raw_opcode_in(HbcVersion::V99)
        .unwrap();
    let ret_op = RawMnemonic::Ret.raw_opcode_in(HbcVersion::V99).unwrap();
    // 4 `UIntSwitchImm` of 65,536 cases (`262,144`) + 1 `StringSwitchImm` of 1 case (`262,145`) sharing tail:
    let code_len = 5 * 18 + 2;
    let pad = jump_table_padding_len(code_len, 0);
    let shared_pos = code_len + pad;
    let mut code = Vec::with_capacity(code_len);
    for k in 0..4 {
        let inst_off = k * 18;
        code.push(usw_op);
        code.push(0);
        code.extend_from_slice(&((shared_pos - inst_off) as u32).to_le_bytes());
        code.extend_from_slice(&0i32.to_le_bytes());
        code.extend_from_slice(&0u32.to_le_bytes());
        code.extend_from_slice(&(MAX_SWITCH_CASES - 1).to_le_bytes());
    }
    let ssw_inst_off = 4 * 18;
    code.push(ssw_op);
    code.push(0);
    code.extend_from_slice(&0u32.to_le_bytes());
    code.extend_from_slice(&((shared_pos - ssw_inst_off) as u32).to_le_bytes());
    code.extend_from_slice(&0i32.to_le_bytes());
    code.extend_from_slice(&1u32.to_le_bytes());
    code.extend_from_slice(&[ret_op, 0]);
    let shared_tail = vec![0u8; pad + (MAX_SWITCH_CASES as usize) * 4];
    assert_eq!(
        decode(HbcVersion::V99, CodeSlice::new(&code, &shared_tail, 0)),
        Err(IsaError::SwitchBudgetExceeded {
            offset: ssw_inst_off as u32,
            accumulated: MAX_FUNC_SWITCH_CASES + 1,
            limit: MAX_FUNC_SWITCH_CASES,
        })
    );
}

#[test]
fn jmp_builtin_is_fenwick_relaxation_and_jmp_typeof_is_fixed_addr32_resolution() {
    let sym_idx = HbcBuiltin::GlobalThisSymbol
        .to_index(HbcVersion::V98)
        .expect("globalThis.Symbol in V98");
    let await_ag_idx = HbcBuiltin::HermesBuiltinAwaitAsyncGenerator
        .to_index(HbcVersion::V99)
        .expect("HermesBuiltin.awaitAsyncGenerator in V99");

    let mut ops = Vec::new();
    // 0: `JmpBuiltinIs` jumping forward > 250 bytes -> must widen to `JmpBuiltinIsLong` (7B)!
    ops.push(HbcOp::JmpBuiltinIs {
        target: Label(0),
        builtin_idx: sym_idx,
        cond: Reg(1),
    });
    // 1: `JmpTypeOfIs` fixed 8-byte `Addr32` branch over the body!
    ops.push(HbcOp::JmpTypeOfIs {
        target: Label(0),
        cond: Reg(2),
        types_mask: 0x0012,
    });
    // 2: short `JmpBuiltinIsNot` jumping +4 bytes to instruction 3 (`Addr8` 4B)!
    ops.push(HbcOp::JmpBuiltinIsNot {
        target: Label(3),
        builtin_idx: await_ag_idx,
        cond: Reg(3),
    });
    for i in 0..50 {
        ops.push(HbcOp::LoadConstInt {
            dst: Reg((i % 8) as u32),
            value: 1_000 + i,
        });
    }
    let tail_lbl = Label((ops.len() + 1) as u32);
    ops[0] = HbcOp::JmpBuiltinIs {
        target: tail_lbl,
        builtin_idx: sym_idx,
        cond: Reg(1),
    };
    ops[1] = HbcOp::JmpTypeOfIs {
        target: tail_lbl,
        cond: Reg(2),
        types_mask: 0x0012,
    };
    // Backward `JmpBuiltinIsNot` jumping > 300 bytes to `Label(2)` -> widens to `JmpBuiltinIsNotLong`!
    ops.push(HbcOp::JmpBuiltinIsNot {
        target: Label(2),
        builtin_idx: await_ag_idx,
        cond: Reg(3),
    });
    ops.push(HbcOp::Ret { value: Reg(0) });

    let enc = encode(HbcVersion::V99, &ops, 1).expect("encode V99 builtin/typeof jumps");
    let dec = decode(HbcVersion::V99, CodeSlice::from_code(&enc.code)).expect("decode V99 jumps");

    assert_eq!(dec[0].raw_mnemonic, RawMnemonic::JmpBuiltinIsLong);
    assert_eq!(dec[0].byte_len, 7);
    assert_eq!(
        dec[0].op.resolved_builtin(HbcVersion::V99),
        Some(HbcBuiltin::GlobalThisSymbol)
    );

    assert_eq!(dec[1].raw_mnemonic, RawMnemonic::JmpTypeOfIs);
    assert_eq!(dec[1].byte_len, 8);
    assert!(
        dec[1]
            .op
            .flags()
            .contains(HbcOpFlags::IS_JUMP | HbcOpFlags::IS_TERMINATOR)
    );
    assert!(dec[1].op.is_terminator());

    assert_eq!(dec[2].raw_mnemonic, RawMnemonic::JmpBuiltinIsNot);
    assert_eq!(dec[2].byte_len, 4);
    assert_eq!(
        dec[2].op.resolved_builtin(HbcVersion::V99),
        Some(HbcBuiltin::HermesBuiltinAwaitAsyncGenerator)
    );

    let back_idx = ops.len() - 2;
    assert_eq!(dec[back_idx].raw_mnemonic, RawMnemonic::JmpBuiltinIsNotLong);
    assert_eq!(dec[back_idx].byte_len, 7);

    let got_ops: Vec<HbcOp> = dec.iter().map(|d| d.op.clone()).collect();
    assert_eq!(got_ops, ops);
}

#[test]
fn v98_v99_stack_frame_layout_accounts_for_sh_locals_slot() {
    assert_eq!(CALLER_EXTRA_REGISTERS_AT_END, 6);
    assert_eq!(CALLER_EXTRA_REGISTERS_AT_END_V98, 7);
    assert_eq!(caller_extra_registers_at_end(HbcVersion::V96), 6);
    assert_eq!(caller_extra_registers_at_end(HbcVersion::V98), 7);
    assert_eq!(caller_extra_registers_at_end(HbcVersion::V99), 7);

    // Frame size 21:
    // - V96: `this` = r14 (`21 - 7`), `arg0` = r13, `arg1` = r12
    // - V98/V99: `this` = r13 (`21 - 8`, due to `SHLocals` at `-4`), `arg0` = r12, `arg1` = r11
    assert_eq!(call_this_reg(21), Some(Reg(14)));
    assert_eq!(call_this_reg_for(HbcVersion::V96, 21), Some(Reg(14)));
    assert_eq!(call_this_reg_for(HbcVersion::V98, 21), Some(Reg(13)));
    assert_eq!(call_this_reg_for(HbcVersion::V99, 21), Some(Reg(13)));
    assert_eq!(call_this_reg_for(HbcVersion::V98, 7), None);
    assert_eq!(call_this_reg_for(HbcVersion::V98, 8), Some(Reg(0)));

    assert_eq!(call_arg_reg(21, 1), Some(Reg(13)));
    assert_eq!(call_arg_reg_for(HbcVersion::V98, 21, 0), Some(Reg(13)));
    assert_eq!(call_arg_reg_for(HbcVersion::V98, 21, 1), Some(Reg(12)));
    assert_eq!(call_arg_reg_for(HbcVersion::V99, 21, 2), Some(Reg(11)));

    // `CallWithNewTarget` reads `[callee, new_target]` + `argc` frame-tail args (`this, arg0, arg1`):
    let call_nt = HbcOp::CallWithNewTarget {
        dst: Reg(0),
        callee: Reg(2),
        new_target: Reg(3),
        argc: 3,
    };
    let mut v99_reads = Vec::new();
    call_nt.for_each_reg_read_with_frame_for(HbcVersion::V99, 21, |r| v99_reads.push(r));
    assert_eq!(v99_reads, vec![Reg(2), Reg(3), Reg(13), Reg(12), Reg(11)]);

    // `CallBuiltin` in V99 skips `this` (`r13`) and reads `arg0..` (`r12, r11`):
    let call_bi = HbcOp::CallBuiltin {
        dst: Reg(0),
        builtin_idx: 0,
        argc: 3,
    };
    let mut bi_v99_reads = Vec::new();
    call_bi.for_each_reg_read_with_frame_for(HbcVersion::V99, 21, |r| bi_v99_reads.push(r));
    assert_eq!(bi_v99_reads, vec![Reg(12), Reg(11)]);
}
