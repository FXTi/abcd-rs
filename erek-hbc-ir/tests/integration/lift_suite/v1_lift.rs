//! Hermetic L1 unit & integration tests for Hermes V1 (`.hbc` `v98`–`v99`)
//! bytecode-to-SSA lifting (`#111`, `ADR-26`).

use erek_hbc::{
    CjsModuleEntry, FuncKind, FunctionId, FunctionSpec, HbcBuilder, HbcBuiltin, HbcFile, HbcOp,
    HbcVersion, Label, LabelExceptionHandler, ProhibitInvoke, Reg, ShapeId, SldValue,
    V1_PROPERTY_CACHING_DISABLED, call_arg_reg_for, call_this_reg_for,
};
use erek_hbc_ir::lift::{LiftError, LiftOptions, lift_hbc, lift_hbc_with_options};
use erek_ir::{
    CallKind, Const, ConstId, FuncId, Module, Op, OwnStoreKind, modules_structurally_eq,
    verify_module,
};

fn lift_both_and_verify(file: &HbcFile) -> Module {
    let par = lift_hbc_with_options(
        file,
        LiftOptions {
            retain_tail_capacity: false,
            parallel: true,
            ..Default::default()
        },
    )
    .expect("parallel lift_hbc must succeed");
    let rep_par = verify_module(&par);
    assert!(
        rep_par.is_ok(),
        "parallel verify_module failed: {:?}",
        rep_par.errors
    );

    let seq = lift_hbc_with_options(
        file,
        LiftOptions {
            retain_tail_capacity: false,
            parallel: false,
            ..Default::default()
        },
    )
    .expect("sequential lift_hbc must succeed");
    let rep_seq = verify_module(&seq);
    assert!(
        rep_seq.is_ok(),
        "sequential verify_module failed: {:?}",
        rep_seq.errors
    );

    if let Err(diff) = modules_structurally_eq(&par, &seq) {
        panic!("N20 parallel vs sequential structural mismatch: {diff}");
    }
    par
}

fn collect_func_ops(m: &Module, fid: FuncId) -> Vec<&Op> {
    m.func(fid)
        .expect("valid FuncId")
        .blocks
        .iter()
        .flat_map(|&bb| &m.block(bb).expect("valid BlockId").insts)
        .map(|&iid| &m.inst(iid).expect("valid InstId").op)
        .collect()
}

#[test]
fn v1_shlocals_frame_tail_layout_reads_offset_8_and_rejects_v96_tight_frames() {
    for ver in [HbcVersion::V98, HbcVersion::V99] {
        // Frame size 12 in V1 (`CallerExtraRegistersAtEnd = 7`):
        // `this` = r4 (`12 - 8`), `arg1` = r3 (`12 - 9`), `arg2` = r2 (`12 - 10`).
        assert_eq!(call_this_reg_for(ver, 12), Some(Reg(4)));
        assert_eq!(call_arg_reg_for(ver, 12, 1), Some(Reg(3)));
        assert_eq!(call_arg_reg_for(ver, 12, 2), Some(Reg(2)));

        let mut b = HbcBuilder::new(ver);
        let g = b.add_identifier("global");
        let helper = b.add_identifier("pair");
        let s_first = b.add_string("first_v1");
        let s_second = b.add_string("second_v1");

        b.add_function(FunctionSpec::new(
            g,
            1,
            12,
            vec![
                HbcOp::LoadConstUndefined { dst: Reg(4) }, // this = r4
                HbcOp::CreateClosure {
                    dst: Reg(1),
                    env: Reg(4),
                    func_id: FunctionId(1),
                },
                HbcOp::LoadConstString {
                    dst: Reg(3),
                    str_id: s_first,
                }, // arg1 = r3
                HbcOp::LoadConstString {
                    dst: Reg(2),
                    str_id: s_second,
                }, // arg2 = r2
                HbcOp::Call {
                    dst: Reg(0),
                    callee: Reg(1),
                    argc: 3,
                },
                HbcOp::Ret { value: Reg(0) },
            ],
        ));
        b.add_function(FunctionSpec::new(
            helper,
            3,
            4,
            vec![
                HbcOp::LoadParam {
                    dst: Reg(0),
                    param_idx: 1,
                },
                HbcOp::LoadParam {
                    dst: Reg(1),
                    param_idx: 2,
                },
                HbcOp::AddS {
                    dst: Reg(0),
                    lhs: Reg(0),
                    rhs: Reg(1),
                },
                HbcOp::Ret { value: Reg(0) },
            ],
        ));

        let hbc = HbcFile::decode(&b.build().unwrap()).unwrap();
        let m = lift_both_and_verify(&hbc);
        let ops = collect_func_ops(&m, FuncId::new(0));
        let call_args = ops
            .iter()
            .find_map(|op| match op {
                Op::Call {
                    this: None,
                    args,
                    kind: CallKind::Dynamic,
                    ..
                } => Some(args.as_slice()),
                _ => None,
            })
            .expect("Call lifted");
        assert_eq!(call_args.len(), 2);

        // A frame_size of 8 with `argc = 2` is valid in Legacy `v96` (`this=r1, arg1=r0`),
        // MUST fail with `InvalidCallFrameSlot` in `v98`/`v99` (`8 < 7 + 2 = 9`)!
        let mut bad = HbcBuilder::new(ver);
        let g_bad = bad.add_identifier("global");
        bad.add_function(FunctionSpec::new(
            g_bad,
            1,
            8,
            vec![
                HbcOp::LoadConstUndefined { dst: Reg(0) },
                HbcOp::Call {
                    dst: Reg(0),
                    callee: Reg(0),
                    argc: 2,
                },
                HbcOp::Ret { value: Reg(0) },
            ],
        ));
        let mut bad_hbc = HbcFile::decode(&b.build().unwrap()).unwrap();
        bad_hbc.functions[0].frame_size = 8;
        bad_hbc.functions[0].instructions = vec![
            erek_hbc::isa::DecodedInst {
                byte_offset: 0,
                byte_len: 2,
                raw_opcode: 0,
                raw_mnemonic: erek_hbc::isa::RawMnemonic::LoadConstUndefined,
                op: HbcOp::LoadConstUndefined { dst: Reg(0) },
            },
            erek_hbc::isa::DecodedInst {
                byte_offset: 2,
                byte_len: 4,
                raw_opcode: 0,
                raw_mnemonic: erek_hbc::isa::RawMnemonic::Call,
                op: HbcOp::Call {
                    dst: Reg(0),
                    callee: Reg(0),
                    argc: 2,
                },
            },
            erek_hbc::isa::DecodedInst {
                byte_offset: 6,
                byte_len: 2,
                raw_opcode: 0,
                raw_mnemonic: erek_hbc::isa::RawMnemonic::Ret,
                op: HbcOp::Ret { value: Reg(0) },
            },
        ];
        assert_eq!(
            lift_hbc(&bad_hbc).unwrap_err(),
            LiftError::InvalidCallFrameSlot {
                func_id: FunctionId(0),
                pc: 1,
                argc: 2,
                frame_size: 8,
            }
        );

        // Also verify `CallWithNewTarget` frame validation in `cfg.rs`.
        bad_hbc.functions[0].instructions[1].op = HbcOp::CallWithNewTarget {
            dst: Reg(0),
            callee: Reg(0),
            new_target: Reg(0),
            argc: 2,
        };
        assert_eq!(
            lift_hbc(&bad_hbc).unwrap_err(),
            LiftError::InvalidCallFrameSlot {
                func_id: FunctionId(0),
                pc: 1,
                argc: 2,
                frame_size: 8,
            }
        );
    }
}

#[test]
fn v1_lexical_environments_and_closure_env_recovery_verify() {
    let mut b = HbcBuilder::new(HbcVersion::V99);
    let g = b.add_identifier("global");
    let inner = b.add_identifier("inner");

    // fn0: exercises `CreateTopLevelEnvironment`, `CreateEnvironmentV98`,
    // `GetEnvironmentV98`, `CreateClosure`, and `GetClosureEnvironment`.
    b.add_function(FunctionSpec::new(
        g,
        1,
        8,
        vec![
            HbcOp::CreateTopLevelEnvironment {
                dst: Reg(0),
                size: 2,
            },
            HbcOp::LoadConstInt {
                dst: Reg(1),
                value: 41,
            },
            HbcOp::StoreToEnvironment {
                env: Reg(0),
                slot: 0,
                value: Reg(1),
            },
            HbcOp::CreateEnvironmentV98 {
                dst: Reg(2),
                parent_env: Reg(0),
                size: 1,
            },
            HbcOp::GetEnvironmentV98 {
                dst: Reg(3),
                env: Reg(2),
                level: 1,
            },
            HbcOp::CreateClosure {
                dst: Reg(4),
                env: Reg(2),
                func_id: FunctionId(1),
            },
            HbcOp::Mov {
                dst: Reg(5),
                src: Reg(4),
            },
            HbcOp::GetClosureEnvironment {
                dst: Reg(6),
                closure: Reg(5),
            },
            HbcOp::LoadConstUndefined { dst: Reg(1) },
            HbcOp::Call1 {
                dst: Reg(7),
                callee: Reg(5),
                arg0: Reg(1),
            },
            HbcOp::LoadFromEnvironment {
                dst: Reg(1),
                env: Reg(3),
                slot: 0,
            },
            HbcOp::Add {
                dst: Reg(7),
                lhs: Reg(7),
                rhs: Reg(1),
            },
            HbcOp::Ret { value: Reg(7) },
        ],
    ));

    // fn1: exercises `CreateFunctionEnvironment` + `GetParentEnvironment` (level 0 & 1)
    // plus reified generator-style `CreateTopLevelEnvironment` stored in outer slot 0.
    b.add_function(FunctionSpec::new(
        inner,
        1,
        6,
        vec![
            HbcOp::CreateFunctionEnvironment {
                dst: Reg(0),
                size: 2,
            },
            HbcOp::GetParentEnvironment {
                dst: Reg(1),
                level: 1,
            },
            HbcOp::LoadFromEnvironment {
                dst: Reg(2),
                env: Reg(1),
                slot: 0,
            },
            HbcOp::CreateTopLevelEnvironment {
                dst: Reg(3),
                size: 1,
            },
            HbcOp::StoreToEnvironment {
                env: Reg(0),
                slot: 0,
                value: Reg(3),
            },
            HbcOp::LoadFromEnvironment {
                dst: Reg(4),
                env: Reg(0),
                slot: 0,
            },
            HbcOp::StoreNPToEnvironment {
                env: Reg(4),
                slot: 0,
                value: Reg(2),
            },
            HbcOp::LoadFromEnvironment {
                dst: Reg(5),
                env: Reg(4),
                slot: 0,
            },
            HbcOp::Ret { value: Reg(5) },
        ],
    ));

    let hbc = HbcFile::decode(&b.build().unwrap()).unwrap();
    let m = lift_both_and_verify(&hbc);
    // Decompile both functions cleanly (`0` Fallback ops on reified inner env!).
    let dec = erek_decompile::decompile_module(&m, &erek_decompile::EmitOptions::default());
    assert!(
        dec.stats.fallback_comments.is_empty(),
        "unexpected fallback comments {:?} in decompiled V1 lexical envs:\n{}",
        dec.stats.fallback_comments,
        dec.text
    );
}

#[test]
fn v1_shape_table_slot_recovery_across_mov_diamond_phi_loop_phi_and_cache_new_object() {
    let mut b = HbcBuilder::new(HbcVersion::V99);
    let g = b.add_identifier("global");
    let loop_fn = b.add_identifier("loopSlot");
    let id_alpha = b.add_identifier("alpha");
    let id_beta = b.add_identifier("beta");
    let id_priv_pub = b.add_identifier("pubField");

    let (shape_ab, off_ab1) = b
        .add_v1_object_literal(
            &[SldValue::String(id_alpha), SldValue::String(id_beta)],
            &[SldValue::Undefined, SldValue::Integer(10)],
        )
        .unwrap();
    let (shape_ab2, off_ab2) = b
        .add_v1_object_literal(
            &[SldValue::String(id_alpha), SldValue::String(id_beta)],
            &[SldValue::Integer(1), SldValue::Integer(20)],
        )
        .unwrap();
    assert_eq!(shape_ab, shape_ab2);

    // Shape with `PrivateName` placeholder at slot 0 + public key `"pubField"` at slot 1.
    let (shape_typed, off_typed) = b
        .add_v1_object_literal(
            &[SldValue::PrivateName, SldValue::String(id_priv_pub)],
            &[SldValue::Undefined, SldValue::Integer(99)],
        )
        .unwrap();

    // fn0: diamond `Phi` merging two `NewObjectWithBufferV98(shape_ab)` -> `Mov` -> `PutOwnBySlotIdx(0)` + `GetOwnBySlotIdx(1)`,
    // plus `NewTypedObjectWithBuffer` (`non_enumerable = 1`) and `NewObjectWithBufferAndParent`.
    b.add_function(FunctionSpec::new(
        g,
        2,
        8,
        vec![
            HbcOp::LoadParam {
                dst: Reg(0),
                param_idx: 1,
            }, // 0
            HbcOp::JmpFalse {
                target: Label(4),
                cond: Reg(0),
            }, // 1
            HbcOp::NewObjectWithBufferV98 {
                dst: Reg(1),
                shape_id: shape_ab,
                val_buf_idx: off_ab1,
            }, // 2
            HbcOp::Jmp { target: Label(5) }, // 3
            HbcOp::NewObjectWithBufferV98 {
                dst: Reg(1),
                shape_id: shape_ab,
                val_buf_idx: off_ab2,
            }, // 4
            HbcOp::Mov {
                dst: Reg(2),
                src: Reg(1),
            }, // 5 (join Phi -> Mov)
            HbcOp::LoadConstInt {
                dst: Reg(3),
                value: 777,
            }, // 6
            HbcOp::PutOwnBySlotIdx {
                obj: Reg(2),
                value: Reg(3),
                slot_idx: 0,
            }, // 7 -> `alpha`!
            HbcOp::GetOwnBySlotIdx {
                dst: Reg(4),
                obj: Reg(2),
                slot_idx: 1,
            }, // 8 -> `beta`!
            HbcOp::LoadConstNull { dst: Reg(5) }, // 9
            HbcOp::NewTypedObjectWithBuffer {
                dst: Reg(6),
                parent: Reg(5),
                shape_id: shape_typed,
                val_buf_idx: off_typed,
                non_enumerable: 1,
            }, // 10
            HbcOp::GetOwnBySlotIdx {
                dst: Reg(7),
                obj: Reg(6),
                slot_idx: 1,
            }, // 11 -> `pubField`!
            HbcOp::NewObjectWithBufferAndParent {
                dst: Reg(5),
                parent: Reg(2),
                shape_id: shape_ab,
                val_buf_idx: off_ab1,
            }, // 12
            HbcOp::Add {
                dst: Reg(4),
                lhs: Reg(4),
                rhs: Reg(7),
            }, // 13
            HbcOp::Ret { value: Reg(4) },    // 14
        ],
    ));

    // fn1: loop-header unsealed `Phi` over `shape_ab` -> `PutOwnBySlotIdx` / `GetOwnBySlotIdx`
    // resolved by `patch_deferred_slot_ops`!
    b.add_function(FunctionSpec::new(
        loop_fn,
        2,
        6,
        vec![
            HbcOp::NewObjectWithBufferV98 {
                dst: Reg(0),
                shape_id: shape_ab,
                val_buf_idx: off_ab1,
            }, // 0
            HbcOp::LoadParam {
                dst: Reg(1),
                param_idx: 1,
            }, // 1
            // Loop header at Label(2): r0 has back-edge from Label(6)!
            HbcOp::PutOwnBySlotIdx {
                obj: Reg(0),
                value: Reg(1),
                slot_idx: 0,
            }, // 2
            HbcOp::GetOwnBySlotIdx {
                dst: Reg(2),
                obj: Reg(0),
                slot_idx: 1,
            }, // 3
            HbcOp::NewObjectWithBufferV98 {
                dst: Reg(0),
                shape_id: shape_ab,
                val_buf_idx: off_ab2,
            }, // 4
            HbcOp::JmpTrue {
                target: Label(2),
                cond: Reg(1),
            }, // 5
            HbcOp::Ret { value: Reg(2) }, // 6
        ],
    ));

    let hbc = HbcFile::decode(&b.build().unwrap()).unwrap();
    let m = lift_both_and_verify(&hbc);

    for fid in [FuncId::new(0), FuncId::new(1)] {
        let ops = collect_func_ops(&m, fid);
        assert!(
            ops.iter().any(|op| matches!(
                op,
                Op::StoreOwnPropName { name, kind: OwnStoreKind::OwnProp, .. }
                    if m.sym.as_str(*name) == Some("alpha")
            )),
            "PutOwnBySlotIdx(0) in {fid:?} must resolve to `.alpha`"
        );
        assert!(
            ops.iter().any(|op| matches!(
                op,
                Op::LoadProp { name, .. } if m.sym.as_str(*name) == Some("beta")
            )),
            "GetOwnBySlotIdx(1) in {fid:?} must resolve to `.beta`"
        );
        assert!(
            !ops.iter().any(|op| match op {
                Op::StoreOwnPropName { name, .. } | Op::LoadProp { name, .. } => {
                    m.sym
                        .as_str(*name)
                        .unwrap_or("")
                        .starts_with("__erek_slot_")
                }
                _ => false,
            }),
            "no fallback `__erek_slot_*` expected in {fid:?}"
        );
    }

    // Also test `v98` `CacheNewObject` recording `keys_shape_id` on `this` (`LoadThisNS`) + `InvalidShapeId` error!
    let mut b98 = HbcBuilder::new(HbcVersion::V98);
    let g98 = b98.add_identifier("ctor98");
    let id_x = b98.add_identifier("xPos");
    let (sh_x, _) = b98
        .add_v1_object_literal(&[SldValue::String(id_x)], &[SldValue::Null])
        .unwrap();
    b98.add_function(FunctionSpec::new(
        g98,
        2,
        4,
        vec![
            HbcOp::LoadThisNS { dst: Reg(0) },
            HbcOp::GetNewTarget { dst: Reg(1) },
            HbcOp::CacheNewObject {
                dst: Reg(0),
                constructor: Reg(1),
                keys_shape_id: sh_x,
                cache_idx: 0,
            },
            HbcOp::LoadParam {
                dst: Reg(2),
                param_idx: 1,
            },
            HbcOp::PutOwnBySlotIdx {
                obj: Reg(0),
                value: Reg(2),
                slot_idx: 0,
            },
            HbcOp::Ret { value: Reg(0) },
        ],
    ));
    let mut hbc98 = HbcFile::decode(&b98.build().unwrap()).unwrap();
    let m98 = lift_both_and_verify(&hbc98);
    let ops98 = collect_func_ops(&m98, FuncId::new(0));
    assert!(ops98.iter().any(|op| matches!(
        op,
        Op::StoreOwnPropName { name, .. } if m98.sym.as_str(*name) == Some("xPos")
    )));

    hbc98.functions[0].instructions[2].op = HbcOp::CacheNewObject {
        dst: Reg(0),
        constructor: Reg(1),
        keys_shape_id: ShapeId(99),
        cache_idx: 0,
    };
    assert_eq!(
        lift_hbc(&hbc98).unwrap_err(),
        LiftError::InvalidShapeId {
            id: ShapeId(99),
            shape_count: 1,
        }
    );
}

#[test]
fn v1_switches_typeof_is_jmp_builtin_is_coercions_fast_array_and_call_require_verify() {
    for static_cjs in [false, true] {
        let mut b = HbcBuilder::new(HbcVersion::V99);
        let g = b.add_identifier("global");
        let sw_fn = b.add_identifier("switches");
        let s_case_a = b.add_string("alpha");
        let s_case_b = b.add_string("beta");
        let id_prop = b.add_identifier("prop");

        let apply_idx = HbcBuiltin::HermesBuiltinFunctionPrototypeApply
            .to_index(HbcVersion::V99)
            .unwrap();
        let sym_idx = HbcBuiltin::GlobalThisSymbol
            .to_index(HbcVersion::V99)
            .unwrap();
        let set_name_idx = HbcBuiltin::HermesBuiltinSetFunctionName
            .to_index(HbcVersion::V99)
            .unwrap();

        // fn0: `TypeOfIs` (single, `Object|Null = 0x102`, inverted `253`, non-null `Object = 2`,
        // multi-bit `String|Number = 0x24`), `JmpTypeOfIs`, `JmpBuiltinIs`, `JmpBuiltinIsNot`,
        // `ToUint32`, `ToPropertyKey`, `ThrowIfUndefined`, `NewFastArray` + `FastArray*`,
        // `GetByIndex`, `*WithReceiver`, `LoadParentNoTraps`, `TypedLoadParent`, `CallRequire`,
        // and V1 `CallBuiltin`s.
        b.add_function(FunctionSpec::new(
            g,
            2,
            16,
            vec![
                HbcOp::LoadParam {
                    dst: Reg(0),
                    param_idx: 1,
                }, // 0
                HbcOp::TypeOfIs {
                    dst: Reg(1),
                    src: Reg(0),
                    types_mask: 0x004, // String
                }, // 1
                HbcOp::TypeOfIs {
                    dst: Reg(2),
                    src: Reg(0),
                    types_mask: 0x102, // Object | Null
                }, // 2
                HbcOp::TypeOfIs {
                    dst: Reg(3),
                    src: Reg(0),
                    types_mask: 253, // !(Object | Null)
                }, // 3
                HbcOp::TypeOfIs {
                    dst: Reg(4),
                    src: Reg(0),
                    types_mask: 0x002, // non-null Object
                }, // 4
                HbcOp::TypeOfIs {
                    dst: Reg(5),
                    src: Reg(0),
                    types_mask: 0x064, // String | Number | Bigint
                }, // 5
                HbcOp::JmpTypeOfIs {
                    target: Label(8),
                    cond: Reg(0),
                    types_mask: 0x082, // Function | non-null Object
                }, // 6
                HbcOp::ToUint32 {
                    dst: Reg(0),
                    src: Reg(0),
                }, // 7
                HbcOp::ToPropertyKey {
                    dst: Reg(1),
                    src: Reg(0),
                }, // 8
                HbcOp::ThrowIfUndefined {
                    dst: Reg(1),
                    src: Reg(1),
                }, // 9
                HbcOp::JmpBuiltinIs {
                    target: Label(12),
                    builtin_idx: apply_idx,
                    cond: Reg(0),
                }, // 10
                HbcOp::JmpBuiltinIsNot {
                    target: Label(13),
                    builtin_idx: set_name_idx,
                    cond: Reg(0),
                }, // 11
                HbcOp::NewFastArray {
                    dst: Reg(2),
                    size: 0,
                }, // 12
                HbcOp::FastArrayPush {
                    array: Reg(2),
                    value: Reg(1),
                }, // 13
                HbcOp::LoadConstZero { dst: Reg(3) }, // 14
                HbcOp::FastArrayStore {
                    array: Reg(2),
                    index: Reg(3),
                    value: Reg(1),
                }, // 15
                HbcOp::FastArrayLoad {
                    dst: Reg(4),
                    array: Reg(2),
                    index: Reg(3),
                }, // 16
                HbcOp::FastArrayLength {
                    dst: Reg(5),
                    array: Reg(2),
                }, // 17
                HbcOp::FastArrayAppend {
                    dst_array: Reg(2),
                    src_array: Reg(2),
                }, // 18
                HbcOp::GetByIndex {
                    dst: Reg(4),
                    obj: Reg(2),
                    index: 0,
                }, // 19
                HbcOp::GetByIdWithReceiver {
                    dst: Reg(5),
                    obj: Reg(2),
                    cache_idx: V1_PROPERTY_CACHING_DISABLED,
                    receiver: Reg(2),
                    name_id: id_prop,
                }, // 20
                HbcOp::GetByValWithReceiver {
                    dst: Reg(5),
                    obj: Reg(2),
                    key: Reg(1),
                    receiver: Reg(2),
                }, // 21
                HbcOp::PutByValWithReceiver {
                    obj: Reg(2),
                    key: Reg(1),
                    value: Reg(4),
                    receiver: Reg(2),
                    is_strict: 1,
                }, // 22
                HbcOp::LoadParentNoTraps {
                    dst: Reg(6),
                    obj: Reg(2),
                }, // 23
                HbcOp::TypedLoadParent {
                    dst: Reg(6),
                    obj: Reg(2),
                }, // 24
                HbcOp::CallRequire {
                    dst: Reg(6),
                    callee: Reg(0),
                    mod_idx: 7,
                }, // 25
                HbcOp::Mov {
                    dst: Reg(7), // arg1 of frame_size 16 (`16 - 9 = 7`)
                    src: Reg(1),
                }, // 26
                HbcOp::CallBuiltin {
                    dst: Reg(6),
                    builtin_idx: sym_idx,
                    argc: 2,
                }, // 27
                HbcOp::CreateClosure {
                    dst: Reg(5),
                    env: Reg(6),
                    func_id: FunctionId(1),
                }, // 28
                HbcOp::Ret { value: Reg(6) },         // 29
            ],
        ));

        // fn1: `UIntSwitchImm` + `StringSwitchImm`!
        b.add_function(FunctionSpec::new(
            sw_fn,
            3,
            5,
            vec![
                HbcOp::LoadParam {
                    dst: Reg(0),
                    param_idx: 1,
                }, // 0
                HbcOp::LoadParam {
                    dst: Reg(1),
                    param_idx: 2,
                }, // 1
                HbcOp::UIntSwitchImm {
                    val: Reg(0),
                    default_target: Label(5),
                    min: 10,
                    max: 11,
                    cases: vec![(10, Label(3)), (11, Label(4))],
                }, // 2
                HbcOp::Ret { value: Reg(0) }, // 3
                HbcOp::StringSwitchImm {
                    val: Reg(1),
                    table_id: 0,
                    default_target: Label(6),
                    cases: vec![(s_case_a, Label(5)), (s_case_b, Label(6))],
                }, // 4
                HbcOp::Ret { value: Reg(1) }, // 5
                HbcOp::LoadConstZero { dst: Reg(2) }, // 6
                HbcOp::Ret { value: Reg(2) }, // 7
            ],
        ));
        if static_cjs {
            b.add_cjs_module(CjsModuleEntry::Static {
                module_id: 7,
                function_id: FunctionId(1),
            });
        }

        let hbc = HbcFile::decode(&b.build().unwrap()).unwrap();
        let m = lift_both_and_verify(&hbc);

        let sw_ops = collect_func_ops(&m, FuncId::new(1));
        let switch_count = sw_ops
            .iter()
            .filter(|op| matches!(op, Op::Switch(_)))
            .count();
        assert_eq!(
            switch_count, 2,
            "both UIntSwitchImm and StringSwitchImm must lift to Op::Switch"
        );

        let g_ops = collect_func_ops(&m, FuncId::new(0));
        if static_cjs {
            assert!(
                g_ops
                    .iter()
                    .any(|op| matches!(op, Op::RequireModule { .. })),
                "static CallRequire must emit Op::RequireModule"
            );
        } else {
            assert!(
                !g_ops
                    .iter()
                    .any(|op| matches!(op, Op::RequireModule { .. })),
                "dynamic CallRequire must emit dynamic Call(callee, [mod_idx])"
            );
        }
    }
}

#[test]
fn v1_classes_super_call_with_new_target_and_private_fields_verify() {
    let mut b = HbcBuilder::new(HbcVersion::V99);
    let g = b.add_identifier("global");
    let base_ctor = b.add_identifier("Base");
    let sub_ctor = b.add_identifier("Sub");
    let s_priv = b.add_string("#secret");

    // fn0: `CreatePrivateName`, `CreateBaseClass`, `CreateDerivedClass` (with coalesced
    // `dst_closure == dst_home_obj`), non-escaping `CreateThisForNew` + `CallWithNewTarget` +
    // `SelectObject` (`CallKind::New`), `PrivateIsIn`, `AddOwnPrivateBySym`,
    // `GetOwnPrivateBySym`, `PutOwnPrivateBySym`.
    // Frame size = 14 (`this = r6`, `arg1 = r5`).
    b.add_function(FunctionSpec::new(
        g,
        1,
        14,
        vec![
            HbcOp::LoadConstUndefined { dst: Reg(0) },
            HbcOp::CreatePrivateName {
                dst: Reg(1),
                desc_id: s_priv,
            },
            HbcOp::CreateBaseClass {
                dst_closure: Reg(2),
                dst_home_obj: Reg(3),
                env: Reg(0),
                func_id: FunctionId(1),
            },
            // Dead home obj coalesced: `dst_closure == dst_home_obj == Reg(4)`!
            HbcOp::CreateDerivedClass {
                dst_closure: Reg(4),
                dst_home_obj: Reg(4),
                env: Reg(0),
                super_class: Reg(2),
                func_id: FunctionId(2),
            },
            // Non-escaping `CreateThisForNew` + `CallWithNewTarget(callee == new_target)` + `SelectObject`:
            HbcOp::CreateThisForNew {
                dst: Reg(3),
                closure: Reg(4),
                cache_idx: 0,
            },
            HbcOp::Mov {
                dst: Reg(6), // this slot = 14 - 8 = 6
                src: Reg(3),
            },
            HbcOp::LoadConstInt {
                dst: Reg(5), // arg1 slot = 14 - 9 = 5
                value: 42,
            },
            HbcOp::CallWithNewTarget {
                dst: Reg(2),
                callee: Reg(4),
                new_target: Reg(4),
                argc: 2,
            },
            HbcOp::SelectObject {
                dst: Reg(2),
                this_obj: Reg(3),
                constructed: Reg(2),
            },
            HbcOp::AddOwnPrivateBySym {
                obj: Reg(2),
                value: Reg(5),
                sym: Reg(1),
            },
            HbcOp::PrivateIsIn {
                dst: Reg(3),
                sym: Reg(1),
                obj: Reg(2),
                cache_idx: 0,
            },
            HbcOp::PutOwnPrivateBySym {
                obj: Reg(2),
                value: Reg(3),
                cache_idx: 0,
                sym: Reg(1),
            },
            HbcOp::GetOwnPrivateBySym {
                dst: Reg(0),
                obj: Reg(2),
                cache_idx: 0,
                sym: Reg(1),
            },
            HbcOp::Ret { value: Reg(0) },
        ],
    ));

    b.add_function(FunctionSpec::new(
        base_ctor,
        2,
        3,
        vec![
            HbcOp::LoadThisNS { dst: Reg(0) },
            HbcOp::Ret { value: Reg(0) },
        ],
    ));

    // fn2 (`Sub`): exercises `CreateThisForSuper`, `CallWithNewTargetLong` (with resolved
    // constant `argc_reg`), `SelectObject`, and both folded & dynamic `ThrowIfThisInitialized`.
    // Frame size = 14 (`this = r6`, `arg1 = r5`).
    b.add_function(FunctionSpec::new(
        sub_ctor,
        2,
        14,
        vec![
            HbcOp::GetNewTarget { dst: Reg(0) },
            HbcOp::LoadParam {
                dst: Reg(1),
                param_idx: 1,
            },
            HbcOp::CreateThisForSuper {
                dst: Reg(2),
                super_ctor: Reg(0),
                new_target: Reg(0),
                cache_idx: 0,
            },
            HbcOp::Mov {
                dst: Reg(6),
                src: Reg(2),
            },
            HbcOp::Mov {
                dst: Reg(5),
                src: Reg(1),
            },
            HbcOp::LoadConstInt {
                dst: Reg(3),
                value: 2,
            },
            HbcOp::CallWithNewTargetLong {
                dst: Reg(4),
                callee: Reg(0),
                new_target: Reg(0),
                argc_reg: Reg(3),
            },
            HbcOp::SelectObject {
                dst: Reg(4),
                this_obj: Reg(2),
                constructed: Reg(4),
            },
            HbcOp::LoadConstEmpty { dst: Reg(2) },
            HbcOp::ThrowIfThisInitialized {
                checked_this: Reg(2),
            }, // folded no-op!
            HbcOp::ThrowIfThisInitialized {
                checked_this: Reg(4),
            }, // dynamic check!
            HbcOp::Ret { value: Reg(4) },
        ],
    ));

    let hbc = HbcFile::decode(&b.build().unwrap()).unwrap();
    let m = lift_both_and_verify(&hbc);

    let g_ops = collect_func_ops(&m, FuncId::new(0));
    // Verify `CreateThisForNew` + `CallWithNewTarget(callee == new_target)` + `SelectObject`
    // folded cleanly to `CallKind::New` with zero `Object.create` calls!
    let create_prop_calls = g_ops
        .iter()
        .filter(
            |op| matches!(op, Op::LoadProp { name, .. } if m.sym.as_str(*name) == Some("create")),
        )
        .count();
    assert_eq!(
        create_prop_calls, 0,
        "non-escaping CreateThisForNew must fold without Object.create"
    );
    let new_calls = g_ops
        .iter()
        .filter(|op| {
            matches!(
                op,
                Op::Call {
                    kind: CallKind::New,
                    ..
                }
            )
        })
        .count();
    assert_eq!(new_calls, 2, "expected `new WeakMap()` and `new Sub(42)`");
}

#[test]
fn v1_try_protected_post_throw_isolation_and_256kib_stack_budget_verify() {
    // 1. Verify `may_throw` accuracy inside `try`-protected V1 instructions.
    let mut b_try = HbcBuilder::new(HbcVersion::V99);
    let g_try = b_try.add_identifier("tryV1");
    let mut spec = FunctionSpec::new(
        g_try,
        2,
        6,
        vec![
            HbcOp::LoadParam {
                dst: Reg(0),
                param_idx: 1,
            }, // 0
            HbcOp::LoadConstInt {
                dst: Reg(1),
                value: 100,
            }, // 1
            // Protected region [2..5):
            HbcOp::TypeOfIs {
                dst: Reg(2),
                src: Reg(0),
                types_mask: 0x024,
            }, // 2 (pure diamond, may_throw == false)
            HbcOp::ThrowIfUndefined {
                dst: Reg(1),
                src: Reg(0),
            }, // 3 (throws when r0 === undefined; r1 must remain 100 in catch!)
            HbcOp::Ret { value: Reg(1) }, // 4
            // Handler at 5:
            HbcOp::Catch { dst: Reg(3) }, // 5
            HbcOp::Ret { value: Reg(1) }, // 6
        ],
    );
    spec.label_exception_handlers.push(LabelExceptionHandler {
        start: Label(2),
        end: Label(5),
        target: Label(5),
    });
    b_try.add_function(spec);
    let hbc_try = HbcFile::decode(&b_try.build().unwrap()).unwrap();
    let _ = lift_both_and_verify(&hbc_try);

    // 2. Verify zero recursion under a strict 256 KiB thread stack on a 1,000-block V1 CFG
    // combining `JmpTypeOfIs`, `TypeOfIs`, and `UIntSwitchImm`.
    let mut b_deep = HbcBuilder::new(HbcVersion::V99);
    let g_deep = b_deep.add_identifier("deepV1");
    let mut ops = vec![
        HbcOp::LoadParam {
            dst: Reg(0),
            param_idx: 1,
        },
        HbcOp::LoadConstZero { dst: Reg(1) },
    ];
    for i in 0..500usize {
        let base_lbl = 2 + i * 3;
        ops.push(HbcOp::TypeOfIs {
            dst: Reg(2),
            src: Reg(0),
            types_mask: 0x066, // non-null Object | String | Number | Bigint
        });
        ops.push(HbcOp::JmpTypeOfIs {
            target: Label((base_lbl + 3) as u32),
            cond: Reg(0),
            types_mask: 0x001,
        });
        ops.push(HbcOp::Inc {
            dst: Reg(1),
            src: Reg(1),
        });
    }
    ops.push(HbcOp::Ret { value: Reg(1) });
    b_deep.add_function(FunctionSpec::new(g_deep, 2, 4, ops));
    let deep_bytes = b_deep.build().unwrap();

    let handle = std::thread::Builder::new()
        .name("v1-256k-stack".to_owned())
        .stack_size(256 * 1024)
        .spawn(move || {
            let hbc = HbcFile::decode(&deep_bytes).unwrap();
            let m = lift_hbc_with_options(
                &hbc,
                LiftOptions {
                    parallel: false,
                    ..Default::default()
                },
            )
            .unwrap();
            let rep = verify_module(&m);
            assert!(
                rep.is_ok(),
                "256 KiB stack verify_module failed: {:?}",
                rep.errors
            );
        })
        .expect("spawn 256 KiB thread");
    handle
        .join()
        .expect("256 KiB thread must not overflow stack");
}

#[test]
fn v1_synthesized_helpers_noreturn_builtins_apply_args_and_empty_ctor_verify() {
    for ver in [HbcVersion::V98, HbcVersion::V99] {
        let mut b = HbcBuilder::new(ver);
        let g = b.add_identifier("global");
        let gen_inner = b.add_identifier("genStateFn");
        let noreturn_fn = b.add_identifier("throwerNoRet");
        let empty_ctor = b.add_identifier("EmptyImplicitCtor");

        let spawn_idx = HbcBuiltin::HermesBuiltinSpawnAsync.to_index(ver).unwrap();
        let make_ai_idx = HbcBuiltin::HermesBuiltinMakeAsyncIterator
            .to_index(ver)
            .unwrap();
        let await_ag_idx = HbcBuiltin::HermesBuiltinAwaitAsyncGenerator.to_index(ver);
        let set_name_idx = HbcBuiltin::HermesBuiltinSetFunctionName.to_index(ver);
        let apply_args_idx = HbcBuiltin::HermesBuiltinApplyArguments
            .to_index(ver)
            .unwrap();
        let apply_nt_idx = HbcBuiltin::HermesBuiltinApplyWithNewTarget
            .to_index(ver)
            .unwrap();
        let orig_err_idx = HbcBuiltin::HermesBuiltinGetOriginalNativeErrorConstructor.to_index(ver);
        let throw_te_idx = HbcBuiltin::HermesBuiltinThrowTypeError
            .to_index(ver)
            .unwrap();
        let throw_re_idx = HbcBuiltin::HermesBuiltinThrowReferenceError
            .to_index(ver)
            .unwrap();

        let mut fn0_ops = vec![
            HbcOp::LoadParam {
                dst: Reg(0),
                param_idx: 1,
            },
            HbcOp::CreateTopLevelEnvironment {
                dst: Reg(1),
                size: 4,
            },
            HbcOp::CreateGenerator {
                dst: Reg(2),
                env: Reg(1),
                func_id: FunctionId(1),
            },
            HbcOp::CreateClosure {
                dst: Reg(3),
                env: Reg(1),
                func_id: FunctionId(1),
            },
            HbcOp::Mov {
                dst: Reg(7),
                src: Reg(3),
            },
            HbcOp::Mov {
                dst: Reg(6),
                src: Reg(0),
            },
            HbcOp::Mov {
                dst: Reg(5),
                src: Reg(2),
            },
            HbcOp::CallBuiltin {
                dst: Reg(2),
                builtin_idx: spawn_idx,
                argc: 4,
            },
            HbcOp::Mov {
                dst: Reg(7),
                src: Reg(0),
            },
            HbcOp::CallBuiltin {
                dst: Reg(2),
                builtin_idx: make_ai_idx,
                argc: 2,
            },
            HbcOp::Mov {
                dst: Reg(7),
                src: Reg(3),
            },
            HbcOp::Mov {
                dst: Reg(6),
                src: Reg(0),
            },
            HbcOp::Mov {
                dst: Reg(5),
                src: Reg(3),
            },
            HbcOp::CallBuiltin {
                dst: Reg(2),
                builtin_idx: apply_args_idx,
                argc: 4,
            },
            HbcOp::Mov {
                dst: Reg(7),
                src: Reg(3),
            },
            HbcOp::Mov {
                dst: Reg(6),
                src: Reg(2),
            },
            HbcOp::Mov {
                dst: Reg(5),
                src: Reg(0),
            },
            HbcOp::Mov {
                dst: Reg(4),
                src: Reg(3),
            },
            HbcOp::CallBuiltin {
                dst: Reg(2),
                builtin_idx: apply_nt_idx,
                argc: 5,
            },
        ];
        if let Some(idx) = set_name_idx {
            fn0_ops.extend([
                HbcOp::Mov {
                    dst: Reg(7),
                    src: Reg(3),
                },
                HbcOp::Mov {
                    dst: Reg(6),
                    src: Reg(0),
                },
                HbcOp::LoadConstInt {
                    dst: Reg(5),
                    value: 1,
                },
                HbcOp::CallBuiltin {
                    dst: Reg(2),
                    builtin_idx: idx,
                    argc: 4,
                },
            ]);
        }
        if let Some(idx) = await_ag_idx {
            fn0_ops.push(HbcOp::Mov {
                dst: Reg(7),
                src: Reg(2),
            });
            fn0_ops.push(HbcOp::CallBuiltin {
                dst: Reg(2),
                builtin_idx: idx,
                argc: 2,
            });
        }
        if let Some(idx) = orig_err_idx {
            fn0_ops.push(HbcOp::LoadConstInt {
                dst: Reg(7),
                value: 6,
            });
            fn0_ops.push(HbcOp::CallBuiltin {
                dst: Reg(2),
                builtin_idx: idx,
                argc: 2,
            });
        }
        fn0_ops.extend([
            HbcOp::CreateClosure {
                dst: Reg(3),
                env: Reg(1),
                func_id: FunctionId(2),
            },
            HbcOp::CreateClosure {
                dst: Reg(3),
                env: Reg(1),
                func_id: FunctionId(3),
            },
            HbcOp::Ret { value: Reg(2) },
        ]);
        b.add_function(FunctionSpec::new(g, 2, 16, fn0_ops));

        let mut gen_spec = FunctionSpec::new(
            gen_inner,
            3,
            4,
            vec![
                HbcOp::LoadParam {
                    dst: Reg(0),
                    param_idx: 2,
                },
                HbcOp::Ret { value: Reg(0) },
            ],
        );
        gen_spec.kind = FuncKind::Generator;
        b.add_function(gen_spec);

        b.add_function(FunctionSpec::new(
            noreturn_fn,
            2,
            12,
            vec![
                HbcOp::LoadParam {
                    dst: Reg(0),
                    param_idx: 1,
                },
                HbcOp::JmpTrue {
                    target: Label(4),
                    cond: Reg(0),
                },
                HbcOp::Mov {
                    dst: Reg(3),
                    src: Reg(0),
                },
                HbcOp::CallBuiltin {
                    dst: Reg(1),
                    builtin_idx: throw_te_idx,
                    argc: 2,
                },
                HbcOp::Mov {
                    dst: Reg(3),
                    src: Reg(0),
                },
                HbcOp::CallBuiltin {
                    dst: Reg(1),
                    builtin_idx: throw_re_idx,
                    argc: 2,
                },
            ],
        ));

        let mut empty_spec = FunctionSpec::new(empty_ctor, 1, 0, vec![]);
        empty_spec.prohibit_invoke = ProhibitInvoke::ProhibitCall;
        b.add_function(empty_spec);

        let hbc = HbcFile::decode(&b.build().unwrap()).unwrap();
        let m = lift_both_and_verify(&hbc);

        let fn_names: Vec<&str> = m
            .functions
            .iter()
            .filter_map(|f| m.sym.as_str(f.name))
            .collect();
        for expected in [
            "__erek_hbc_create_generator",
            "__erek_hbc_spawn_async",
            "__erek_hbc_make_async_iterator",
        ] {
            assert!(
                fn_names.contains(&expected),
                "missing synthesized helper `{expected}` in {fn_names:?}"
            );
        }
        if set_name_idx.is_some() {
            assert!(
                fn_names.contains(&"__erek_hbc_set_function_name"),
                "missing `__erek_hbc_set_function_name` on {ver:?}: {fn_names:?}"
            );
        }
        if await_ag_idx.is_some() {
            assert!(
                fn_names.contains(&"__erek_hbc_await_async_generator"),
                "missing `__erek_hbc_await_async_generator` on {ver:?}: {fn_names:?}"
            );
        }
        let ctor_ops = collect_func_ops(&m, FuncId::new(3));
        assert!(
            ctor_ops.iter().any(|op| matches!(op, Op::LoadNewTarget)),
            "0-byte Constructor stub must guard `new.target !== undefined`"
        );
    }
}

fn is_non_enum_desc_shape(m: &Module, cid: ConstId) -> bool {
    let Some(Const::ObjectLiteral { keys, values }) = m.consts.get(cid) else {
        return false;
    };
    if keys.len() != 3 || values.len() != 3 {
        return false;
    }
    let key_names: Vec<Option<&str>> = keys
        .iter()
        .map(|&k| match m.consts.get(k) {
            Some(Const::String(sym)) => m.sym.as_str(*sym),
            _ => None,
        })
        .collect();
    let val_bools: Vec<Option<bool>> = values
        .iter()
        .map(|&v| match m.consts.get(v) {
            Some(Const::Bool(b)) => Some(*b),
            _ => None,
        })
        .collect();
    key_names == [Some("writable"), Some("enumerable"), Some("configurable")]
        && val_bools == [Some(true), Some(false), Some(true)]
}

#[test]
fn v1_reified_create_environment_v98_and_non_enumerable_class_constructor_descriptor_verify() {
    for ver in [HbcVersion::V98, HbcVersion::V99] {
        let mut b = HbcBuilder::new(ver);
        let g = b.add_identifier("global");
        let base_ctor = b.add_identifier("BaseCls");
        let derived_ctor = b.add_identifier("DerivedCls");
        let coro_v98 = b.add_identifier("coroEnvV98");
        let coro_inner = b.add_identifier("coroInnerEnv");

        // fn0: exercises `CreateBaseClass` and `CreateDerivedClass`, plus references
        // `coroEnvV98` (`CreateEnvironmentV98`) and `coroInnerEnv` (`CreateInnerEnvironment`).
        b.add_function(FunctionSpec::new(
            g,
            1,
            8,
            vec![
                HbcOp::LoadConstUndefined { dst: Reg(0) },
                HbcOp::CreateBaseClass {
                    dst_closure: Reg(1),
                    dst_home_obj: Reg(2),
                    env: Reg(0),
                    func_id: FunctionId(1),
                },
                HbcOp::CreateDerivedClass {
                    dst_closure: Reg(3),
                    dst_home_obj: Reg(4),
                    env: Reg(0),
                    super_class: Reg(1),
                    func_id: FunctionId(2),
                },
                HbcOp::CreateClosure {
                    dst: Reg(5),
                    env: Reg(0),
                    func_id: FunctionId(3),
                },
                HbcOp::CreateClosure {
                    dst: Reg(6),
                    env: Reg(0),
                    func_id: FunctionId(4),
                },
                HbcOp::Ret { value: Reg(3) },
            ],
        ));

        b.add_function(FunctionSpec::new(
            base_ctor,
            1,
            2,
            vec![
                HbcOp::LoadThisNS { dst: Reg(0) },
                HbcOp::Ret { value: Reg(0) },
            ],
        ));

        b.add_function(FunctionSpec::new(
            derived_ctor,
            1,
            2,
            vec![
                HbcOp::LoadThisNS { dst: Reg(0) },
                HbcOp::Ret { value: Reg(0) },
            ],
        ));

        // fn3: V1 `-O0` coroutine pattern where `CreateEnvironmentV98` is stored into an
        // outer coroutine environment slot (`slot = 6`) and reloaded across resume blocks via
        // `LoadFromEnvironment` / `StoreToEnvironment` / `StoreNPToEnvironment`.
        b.add_function(FunctionSpec::new(
            coro_v98,
            2,
            6,
            vec![
                HbcOp::GetParentEnvironment {
                    dst: Reg(0),
                    level: 0,
                },
                HbcOp::GetEnvironmentV98 {
                    dst: Reg(1),
                    env: Reg(0),
                    level: 1,
                },
                HbcOp::CreateEnvironmentV98 {
                    dst: Reg(1),
                    parent_env: Reg(1),
                    size: 2,
                },
                HbcOp::StoreToEnvironment {
                    env: Reg(0),
                    slot: 6,
                    value: Reg(1),
                },
                HbcOp::LoadParam {
                    dst: Reg(2),
                    param_idx: 1,
                },
                HbcOp::LoadFromEnvironment {
                    dst: Reg(3),
                    env: Reg(0),
                    slot: 6,
                },
                HbcOp::StoreToEnvironment {
                    env: Reg(3),
                    slot: 0,
                    value: Reg(2),
                },
                HbcOp::StoreNPToEnvironment {
                    env: Reg(3),
                    slot: 1,
                    value: Reg(2),
                },
                HbcOp::LoadFromEnvironment {
                    dst: Reg(4),
                    env: Reg(3),
                    slot: 0,
                },
                HbcOp::Ret { value: Reg(4) },
            ],
        ));

        // fn4: synthetic `CreateInnerEnvironment` in V1 reified outer slot (`cfg.rs` + `prop_env.rs` parity).
        b.add_function(FunctionSpec::new(
            coro_inner,
            2,
            6,
            vec![
                HbcOp::LoadConstUndefined { dst: Reg(0) },
                HbcOp::Ret { value: Reg(0) },
            ],
        ));
        let mut hbc = HbcFile::decode(&b.build().unwrap()).unwrap();
        let mut inner_fn = hbc.functions[3].clone();
        inner_fn.id = FunctionId(4);
        inner_fn.name_id = hbc.functions[4].name_id;
        inner_fn.instructions[2].op = HbcOp::CreateInnerEnvironment {
            dst: Reg(1),
            parent: Reg(1),
            size: 2,
        };
        hbc.functions[4] = inner_fn;
        let m = lift_both_and_verify(&hbc);

        // 1. Verify both `CreateEnvironmentV98` (fn3) and `CreateInnerEnvironment` (fn4)
        // reify to `Op::AllocArray { shape: None }` + `Op::StorePropDyn` + `Op::LoadPropDyn`,
        // with zero `Op::NewLexEnv` emitted for the reified inner scope.
        for fid in [FuncId::new(3), FuncId::new(4)] {
            let ops = collect_func_ops(&m, fid);
            assert!(
                ops.iter()
                    .any(|op| matches!(op, Op::AllocArray { shape: None })),
                "reified inner env in {fid:?} ({ver:?}) must emit Op::AllocArray {{ shape: None }}"
            );
            assert!(
                !ops.iter()
                    .any(|op| matches!(op, Op::NewLexEnv { .. } | Op::NewLexEnvWithName { .. })),
                "reified inner env in {fid:?} ({ver:?}) must not emit Op::NewLexEnv"
            );
            let dyn_stores = ops
                .iter()
                .filter(|op| matches!(op, Op::StorePropDyn { .. }))
                .count();
            let dyn_loads = ops
                .iter()
                .filter(|op| matches!(op, Op::LoadPropDyn { .. }))
                .count();
            assert_eq!(
                dyn_stores, 2,
                "expected 2 reified slot StorePropDyn ops in {fid:?}"
            );
            assert_eq!(
                dyn_loads, 1,
                "expected 1 reified slot LoadPropDyn op in {fid:?}"
            );
        }

        // 2. Verify `CreateBaseClass` (in fn0) and `CreateDerivedClass` (`__erek_hbc_init_derived_class`)
        // both define `home.constructor` via `non_enum_desc_shape` (`{ writable: true, enumerable: false, configurable: true }`)
        // and never emit `StoreOwnPropName { name: "constructor", kind: OwnStoreKind::DefineProperty }`.
        let derived_helper_fid = m
            .functions
            .iter()
            .enumerate()
            .find_map(|(idx, f)| {
                (m.sym.as_str(f.name) == Some("__erek_hbc_init_derived_class"))
                    .then(|| FuncId::new(idx as u32))
            })
            .expect("__erek_hbc_init_derived_class helper synthesized");

        for fid in [FuncId::new(0), derived_helper_fid] {
            let ops = collect_func_ops(&m, fid);
            assert!(
                ops.iter().any(|op| matches!(
                    op,
                    Op::AllocObject { shape } if is_non_enum_desc_shape(&m, *shape)
                )),
                "{fid:?} ({ver:?}) must allocate `non_enum_desc_shape` for `prototype.constructor`"
            );
            assert!(
                !ops.iter().any(|op| matches!(
                    op,
                    Op::StoreOwnPropName { name, kind: OwnStoreKind::DefineProperty, .. }
                        if m.sym.as_str(*name) == Some("constructor")
                )),
                "{fid:?} ({ver:?}) must not define enumerable `prototype.constructor`"
            );
        }

        let dec = erek_decompile::decompile_module(&m, &erek_decompile::EmitOptions::default());
        assert!(
            dec.stats.fallback_comments.is_empty(),
            "unexpected fallback comments {:?} in {ver:?}:\n{}",
            dec.stats.fallback_comments,
            dec.text
        );
    }
}
