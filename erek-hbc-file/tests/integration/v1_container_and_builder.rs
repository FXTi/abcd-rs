//! Hermetic L1 tests for Meta Hermes V1 (`v98` Early/Release & `v99`) container reading,
//! `HbcBuilder` binary emission, `ShapeTable` + V1 `SLD`, `12B`/`37B`/`36B` function headers,
//! `0xFF` property-cache auto-sizing, `UIntSwitchImm` & `StringSwitchImm`, V1 `DebugInfo`
//! (including `(ltag & 1) == 0` absent markers), adversarial rejections, `256 KiB` stack budget,
//! `N20` determinism, and `.hasm` disassembly across all 59 V1 `HbcOp` variants (`#111`).

use erek_hbc_file::{
    DEBUG_NO_OFFSET, DEBUG_V1_INVALID_SOURCE_MAPPING_URL_ID, DebugFileRegion, DebugSourceLocation,
    DecodeDiagnostic, DecodeOptions, Error, FOOTER_SIZE, FuncKind, FunctionDebugOffsets,
    FunctionId, FunctionSourceLocations, FunctionSpec, HEADER_SIZE, HbcBuilder, HbcDebugInfo,
    HbcFile, HbcOp, HbcString, HbcVersion, Label, LabelExceptionHandler, ProhibitInvoke, Reg,
    ShapeId, SldValue, V1_PROPERTY_CACHING_DISABLED, V98Variant, disassemble_hbc,
    parse_debug_info_v98, sha1, write_sleb128,
};

fn resign_footer(buf: &mut [u8]) {
    let file_len = u32::from_le_bytes([buf[32], buf[33], buf[34], buf[35]]) as usize;
    let body_end = file_len - FOOTER_SIZE;
    let digest = sha1(&buf[..body_end]);
    buf[body_end..file_len].copy_from_slice(&digest);
}

#[test]
fn v98_early_vs_release_header_debug_and_strict_vs_forensic_bytecode() {
    for variant in [V98Variant::Release, V98Variant::Early] {
        // 1. With DebugInfo (`16B` Release vs `20B` Early DebugInfoHeader) + non-empty function bytecode
        let mut b = HbcBuilder::new(HbcVersion::V98);
        b.set_v98_variant(variant);
        let g = b.add_string("global");
        let mut fn0 = FunctionSpec::new(
            g,
            1,
            2,
            vec![
                HbcOp::LoadConstZero { dst: Reg(0) },
                HbcOp::Ret { value: Reg(0) },
            ],
        );
        fn0.debug_offsets = Some(FunctionDebugOffsets::source_only(0));
        b.add_function(fn0);
        b.set_debug_info(HbcDebugInfo {
            filenames: vec![HbcString::from_latin1(b"early_or_rel.js", false, None)],
            file_regions: vec![DebugFileRegion {
                from_address: 0,
                filename_id: 0,
                source_mapping_url_id: DEBUG_V1_INVALID_SOURCE_MAPPING_URL_ID,
            }],
            function_locations: vec![FunctionSourceLocations {
                offset: 0,
                function_id: 0,
                filename_id: 0,
                start_line: 4,
                start_column: 2,
                start_env_idx: 0,
                locations: vec![DebugSourceLocation {
                    address: 2,
                    filename_id: 0,
                    line: 5,
                    column: 9,
                    statement: 1,
                    scope_address: None,
                    env_reg: None,
                    env_idx: 0,
                }],
            }],
            lexical_entries: Vec::new(),
            scope_descriptors: Vec::new(),
            textified_callees: Vec::new(),
        });

        let raw = b.build().expect("build v98 with debug");
        let file = if variant == V98Variant::Early {
            assert!(matches!(
                HbcFile::decode(&raw),
                Err(Error::VersionFeatureUnsupported {
                    version: HbcVersion::V98,
                    feature: "pre-release Early v98 function bytecode (use DecodeMode::Forensic for unlinked recovery)",
                })
            ));
            let forensic = HbcFile::decode_with_options(&raw, DecodeOptions::forensic())
                .expect("forensic decode Early v98");
            assert!(forensic.diagnostics.iter().any(|d| matches!(
                d,
                DecodeDiagnostic::InstructionDecodeFallback { func_id: 0, .. }
            )));
            assert!(forensic.functions[0].instructions.is_empty());
            assert_eq!(
                forensic.functions[0]
                    .forensic_unlinked
                    .as_ref()
                    .unwrap()
                    .len(),
                2
            );
            forensic
        } else {
            let strict_file = HbcFile::decode(&raw).expect("decode Release v98 with debug");
            assert_eq!(strict_file.functions[0].instructions.len(), 2);
            assert!(strict_file.functions[0].forensic_unlinked.is_none());
            strict_file
        };
        assert_eq!(file.header.v98_variant, Some(variant));
        assert_eq!(file.header.to_bytes(), raw[..HEADER_SIZE]);
        let dbg = file.debug_info.as_ref().unwrap();
        assert_eq!(dbg.filenames[0].as_str(), Some("early_or_rel.js"));
        let loc = dbg.location_for_bytecode(0, 2).unwrap();
        assert_eq!((loc.line, loc.column, loc.statement), (5, 9, 1));

        // 2. Functionless (`function_count == 0`) container: `Strict` decode + `to_bytes()` roundtrip!
        let mut b_nodbg = HbcBuilder::new(HbcVersion::V98);
        b_nodbg.set_v98_variant(variant).set_segment_id(3);
        let _ = b_nodbg.add_string("global");
        let raw_nodbg = b_nodbg.build().unwrap();
        let file_nodbg = HbcFile::decode(&raw_nodbg).unwrap();
        assert_eq!(file_nodbg.header.v98_variant, Some(variant));
        assert_eq!(file_nodbg.header.segment_id, 3);
        assert_eq!(file_nodbg.header.to_bytes(), raw_nodbg[..HEADER_SIZE]);
    }
}

#[test]
fn v1_sld_and_shape_table_dedup_and_key_buffer_rules() {
    let mut b = HbcBuilder::new(HbcVersion::V99);
    let s_global = b.add_string("global");
    let id_a = b.add_identifier("alpha");
    let id_b = b.add_identifier("beta");
    let s_long = b.add_string("hello_v99");

    // 1. Array literal with 18 Undefineds (RLE > 16), Null, Bool, Int, Double, String.
    let mut arr_elems = vec![SldValue::Undefined; 18];
    arr_elems.push(SldValue::Null);
    arr_elems.push(SldValue::Bool(true));
    arr_elems.push(SldValue::Bool(false));
    arr_elems.push(SldValue::Integer(-42));
    arr_elems.push(SldValue::from_f64(2.5));
    arr_elems.push(SldValue::String(s_long));
    let (arr_off, arr_cnt) = b.add_array_literal(&arr_elems).unwrap();
    assert_eq!(arr_cnt, 24);

    // 2. Shape deduplication (`N20`): registering identical `[alpha, beta]` keys twice yields `ShapeId(0)`.
    let keys_ab = [SldValue::String(id_a), SldValue::String(id_b)];
    let (sh0, val_off0) = b
        .add_v1_object_literal(&keys_ab, &[SldValue::Undefined, SldValue::Integer(100)])
        .unwrap();
    let (sh0_dup, val_off1) = b
        .add_v1_object_literal(&keys_ab, &[SldValue::String(s_long), SldValue::Bool(true)])
        .unwrap();
    assert_eq!(sh0, ShapeId(0));
    assert_eq!(sh0_dup, ShapeId(0));
    assert_ne!(val_off0, val_off1);

    // 3. `v99` `PrivateName` keys (including RLE run > 16) in `objKeyBuffer`!
    let mut priv_keys = vec![SldValue::PrivateName; 18];
    priv_keys.push(SldValue::String(id_a));
    let sh_priv = b.add_object_shape(&priv_keys).unwrap();
    assert_eq!(sh_priv, ShapeId(1));

    // 4. `v99` key buffer rejects Undefined, Bool, and Null (`SerializedLiteralParser.h:85-108`)!
    for forbidden in [
        SldValue::Undefined,
        SldValue::Bool(true),
        SldValue::Bool(false),
        SldValue::Null,
    ] {
        assert!(matches!(
            b.add_object_shape(&[forbidden]),
            Err(Error::SldInvalidTagForBuffer { .. })
        ));
    }
    // `PrivateName` is rejected in `literalValueBuffer` and in `v98` key buffers!
    assert!(matches!(
        b.add_array_literal(&[SldValue::PrivateName]),
        Err(Error::SldInvalidTagForBuffer { .. })
    ));
    let mut b98 = HbcBuilder::new(HbcVersion::V98);
    assert!(matches!(
        b98.add_object_shape(&[SldValue::PrivateName]),
        Err(Error::VersionFeatureUnsupported {
            version: HbcVersion::V98,
            ..
        })
    ));

    b.add_function(FunctionSpec::new(
        s_global,
        1,
        3,
        vec![
            HbcOp::NewArrayWithBuffer {
                dst: Reg(0),
                size_hint: arr_cnt as u16,
                static_elements: arr_cnt as u16,
                array_buf_idx: arr_off,
            },
            HbcOp::NewObjectWithBufferV98 {
                dst: Reg(1),
                shape_id: sh0,
                val_buf_idx: val_off0,
            },
            HbcOp::NewObjectWithBufferV98 {
                dst: Reg(2),
                shape_id: sh0_dup,
                val_buf_idx: val_off1,
            },
            HbcOp::Ret { value: Reg(2) },
        ],
    ));

    let raw = b.build().unwrap();
    let file = HbcFile::decode(&raw).unwrap();
    assert_eq!(file.obj_shape_table.len(), 2);
    assert_eq!(
        file.decode_array_literal(arr_off, arr_cnt).unwrap(),
        arr_elems
    );
    assert_eq!(
        file.decode_v1_object_literal(sh0, val_off0).unwrap(),
        vec![
            (SldValue::String(id_a), SldValue::Undefined),
            (SldValue::String(id_b), SldValue::Integer(100)),
        ]
    );
    assert_eq!(file.decode_v1_shape_keys(sh_priv).unwrap(), priv_keys);

    let hasm = disassemble_hbc(&file);
    assert!(hasm.contains("Literal Value Buffer:"));
    assert!(hasm.contains("[Undefined x 18]"));
    assert!(hasm.contains("Object Key Buffer:"));
    assert!(hasm.contains("[PrivateName x 18]"));
    assert!(hasm.contains("Object Shape Table:"));
    assert!(hasm.contains("0[0, 2]"));
}

#[test]
fn v1_small_12b_and_overflow_37b_36b_function_headers_and_ic_sizing() {
    for &ver in &[HbcVersion::V98, HbcVersion::V99] {
        let mut b = HbcBuilder::new(ver);
        // Add 260 strings so `high_name_id >= 256` exercises small_name overflow!
        let s_global = b.add_string("global");
        let id_prop = b.add_identifier("prop");
        let mut high_name_id = s_global;
        for idx in 0..260 {
            high_name_id = b.add_string(&format!("fn_extra_{idx}"));
        }
        assert!(high_name_id.0 >= 256);

        // Function 0: Small 12B header with uncached `0xFF` property ops (`rc == 0, wc == 0`)
        // plus one cached `GetById { cache_idx: 2 }` (`rc == 3`) and `PutByIdLoose { cache_idx: 0 }` (`wc == 1`).
        let mut f0 = FunctionSpec::new(
            s_global,
            1,
            4,
            vec![
                HbcOp::GetGlobalObject { dst: Reg(0) },
                HbcOp::GetById {
                    dst: Reg(1),
                    obj: Reg(0),
                    cache_idx: V1_PROPERTY_CACHING_DISABLED,
                    name_id: id_prop,
                },
                HbcOp::PutByIdLoose {
                    obj: Reg(0),
                    value: Reg(1),
                    cache_idx: V1_PROPERTY_CACHING_DISABLED,
                    name_id: id_prop,
                },
                HbcOp::GetById {
                    dst: Reg(2),
                    obj: Reg(0),
                    cache_idx: 2,
                    name_id: id_prop,
                },
                HbcOp::PutByIdLoose {
                    obj: Reg(0),
                    value: Reg(2),
                    cache_idx: 0,
                    name_id: id_prop,
                },
                HbcOp::Ret { value: Reg(2) },
            ],
        );
        f0.loop_depth = 2;
        f0.number_reg_count = 1;
        f0.non_ptr_reg_count = 1;
        b.add_function(f0);

        // Function 1: Overflow header (`37B` in v98 / `36B` in v99) with `high_name_id >= 256`,
        // `frame_size = 300`, `param_count_incl_this = 40`, `FuncKind::Generator`,
        // `PrivateIsIn { cache_idx: 4 }` (`pnc == 5`), and exception handler!
        let mut f1_ops = vec![
            HbcOp::LoadParam {
                dst: Reg(0),
                param_idx: 1,
            },
            HbcOp::PrivateIsIn {
                dst: Reg(1),
                sym: Reg(0),
                obj: Reg(0),
                cache_idx: 4,
            },
        ];
        if ver == HbcVersion::V98 {
            let sh0 = b.add_object_shape(&[SldValue::String(id_prop)]).unwrap();
            f1_ops.push(HbcOp::CacheNewObject {
                dst: Reg(0),
                constructor: Reg(0),
                keys_shape_id: sh0,
                cache_idx: 2,
            });
        }
        f1_ops.push(HbcOp::Ret { value: Reg(1) });
        f1_ops.push(HbcOp::Catch { dst: Reg(2) });
        f1_ops.push(HbcOp::Ret { value: Reg(2) });
        let catch_idx = (f1_ops.len() - 2) as u32;
        let mut f1 = FunctionSpec::new(high_name_id, 40, 300, f1_ops);
        f1.kind = FuncKind::Generator;
        f1.prohibit_invoke = ProhibitInvoke::ProhibitConstruct;
        f1.loop_depth = 5;
        f1.number_reg_count = 35;
        f1.non_ptr_reg_count = 20;
        f1.label_exception_handlers.push(LabelExceptionHandler {
            start: Label(0),
            end: Label(catch_idx),
            target: Label(catch_idx),
        });
        b.add_function(f1);

        // Function 2: Small 12B header with `FuncKind::Async` and `ProhibitInvoke::ProhibitCall` (`Constructor<...>`).
        let mut f2 = FunctionSpec::new(
            s_global,
            2,
            3,
            vec![
                HbcOp::LoadConstZero { dst: Reg(0) },
                HbcOp::Ret { value: Reg(0) },
            ],
        );
        f2.kind = FuncKind::Async;
        f2.prohibit_invoke = ProhibitInvoke::ProhibitCall;
        b.add_function(f2);

        let raw = b.build().unwrap();
        let file = HbcFile::decode(&raw).unwrap();
        assert_eq!(file.functions.len(), 3);

        // Check Function 0 (non-overflowed 12B header + IC auto-sizing ignoring 0xFF)
        let d0 = &file.functions[0];
        assert!(!d0.flags.overflowed);
        assert_eq!(d0.flags.kind, FuncKind::Normal);
        assert_eq!(d0.highest_read_cache_index, 3);
        assert_eq!(d0.highest_write_cache_index, 1);
        assert_eq!(d0.private_name_cache_size, 0);
        assert_eq!(d0.loop_depth, 2);
        assert_eq!(d0.number_reg_count, 1);
        assert_eq!(d0.non_ptr_reg_count, 1);

        // Check Function 1 (overflowed 37B/36B header)
        let d1 = &file.functions[1];
        assert!(d1.flags.overflowed);
        assert_eq!(d1.flags.kind, FuncKind::Generator);
        assert_eq!(d1.name_id, high_name_id);
        assert_eq!(d1.param_count_incl_this, 40);
        assert_eq!(d1.frame_size, 300);
        assert_eq!(d1.loop_depth, 5);
        assert_eq!(d1.number_reg_count, 35);
        assert_eq!(d1.non_ptr_reg_count, 20);
        assert_eq!(d1.private_name_cache_size, 5);
        assert_eq!(d1.exception_handlers.len(), 1);
        if ver == HbcVersion::V98 {
            assert_eq!(d1.num_cache_new_object, 3);
        } else {
            assert_eq!(d1.num_cache_new_object, 0);
        }

        // Check Function 2 (`Async` + `Constructor<global>2`)
        let d2 = &file.functions[2];
        assert!(!d2.flags.overflowed);
        assert_eq!(d2.flags.kind, FuncKind::Async);
        let hasm = disassemble_hbc(&file);
        assert!(hasm.contains(", Generator):"));
        assert!(hasm.contains(
            "Constructor<global>2(2 params, 3 registers, 0 numbers, 0 non-pointers, Async):"
        ));
    }
}

#[test]
fn v1_uint_switch_and_string_switch_table_normalization_and_n20_determinism() {
    let mut b = HbcBuilder::new(HbcVersion::V99);
    let s_global = b.add_string("global");
    let s_fn1 = b.add_string("dispatch");
    let s_alpha = b.add_string("alpha");
    let s_beta = b.add_string("beta");
    let s_gamma = b.add_string("gamma");

    // Both functions pass `table_id: 0` on `StringSwitchImm`; builder must normalize to `0, 1`
    // and set `header.num_string_switch_imms == 2`!
    b.add_function(FunctionSpec::new(
        s_global,
        2,
        3,
        vec![
            HbcOp::LoadParam {
                dst: Reg(0),
                param_idx: 1,
            },
            HbcOp::StringSwitchImm {
                val: Reg(0),
                table_id: 0,
                default_target: Label(4),
                cases: vec![(s_alpha, Label(2)), (s_beta, Label(3))],
            },
            HbcOp::LoadConstInt {
                dst: Reg(1),
                value: 10,
            },
            HbcOp::Ret { value: Reg(1) },
            HbcOp::LoadConstZero { dst: Reg(1) },
            HbcOp::Ret { value: Reg(1) },
        ],
    ));

    b.add_function(FunctionSpec::new(
        s_fn1,
        2,
        3,
        vec![
            HbcOp::LoadParam {
                dst: Reg(0),
                param_idx: 1,
            },
            HbcOp::UIntSwitchImm {
                val: Reg(0),
                default_target: Label(4),
                min: 10,
                max: 11,
                cases: vec![(10, Label(2)), (11, Label(3))],
            },
            HbcOp::StringSwitchImm {
                val: Reg(0),
                table_id: 0,
                default_target: Label(4),
                cases: vec![(s_gamma, Label(3))],
            },
            HbcOp::LoadConstInt {
                dst: Reg(1),
                value: 99,
            },
            HbcOp::Ret { value: Reg(1) },
        ],
    ));

    let bytes1 = b.build().unwrap();
    let bytes2 = b.build().unwrap();
    assert_eq!(bytes1, bytes2, "N20 bit-exact determinism");

    let file = HbcFile::decode(&bytes1).unwrap();
    assert_eq!(file.header.num_string_switch_imms, 2);
    assert!(matches!(
        &file.functions[0].instructions[1].op,
        HbcOp::StringSwitchImm { table_id: 0, cases, .. } if cases.len() == 2
    ));
    assert!(matches!(
        &file.functions[1].instructions[1].op,
        HbcOp::UIntSwitchImm { min: 10, max: 11, cases, .. } if cases.len() == 2
    ));
    assert!(matches!(
        &file.functions[1].instructions[2].op,
        HbcOp::StringSwitchImm { table_id: 1, cases, .. } if cases.len() == 1
    ));

    let hasm = disassemble_hbc(&file);
    assert!(hasm.contains("StringSwitchImm count: 2"));
    assert!(hasm.contains("; case \"alpha\":"));
    assert!(hasm.contains("; case \"gamma\":"));
    assert!(hasm.contains("; case 10:"));
}

#[test]
fn v1_debug_info_4_header_sleb128_and_absent_marker_with_256k_stack() {
    let handle = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            // 1. Multi-function v99 DebugInfo roundtrip with `start_env_idx` + `env_idx` deltas.
            let mut b = HbcBuilder::new(HbcVersion::V99);
            let s_global = b.add_string("global");
            let s_sub = b.add_string("inner");
            let mut fn0 = FunctionSpec::new(
                s_global,
                1,
                2,
                vec![
                    HbcOp::LoadConstZero { dst: Reg(0) },
                    HbcOp::Ret { value: Reg(0) },
                ],
            );
            fn0.debug_offsets = Some(FunctionDebugOffsets::source_only(0));
            b.add_function(fn0);

            let mut fn1 = FunctionSpec::new(
                s_sub,
                1,
                2,
                vec![
                    HbcOp::LoadConstZero { dst: Reg(0) },
                    HbcOp::Ret { value: Reg(0) },
                ],
            );
            // Declare placeholder `0` matching `FunctionSourceLocations.offset: 0` on `function_id: 1`;
            // `preencode_debug_section` resolves the exact encoded SLEB128 byte offset for `fn1`!
            fn1.debug_offsets = Some(FunctionDebugOffsets::source_only(0));
            b.add_function(fn1);

            b.set_debug_info(HbcDebugInfo {
                filenames: vec![HbcString::from_latin1(b"bundle_v99.js", false, None)],
                file_regions: vec![DebugFileRegion {
                    from_address: 0,
                    filename_id: 0,
                    source_mapping_url_id: DEBUG_V1_INVALID_SOURCE_MAPPING_URL_ID,
                }],
                function_locations: vec![
                    FunctionSourceLocations {
                        offset: 0,
                        function_id: 0,
                        filename_id: 0,
                        start_line: 1,
                        start_column: 1,
                        start_env_idx: 0,
                        locations: vec![DebugSourceLocation {
                            address: 2,
                            filename_id: 0,
                            line: 2,
                            column: 4,
                            statement: 1,
                            scope_address: None,
                            env_reg: None,
                            env_idx: 1,
                        }],
                    },
                    FunctionSourceLocations {
                        offset: 0,
                        function_id: 1,
                        filename_id: 0,
                        start_line: 20,
                        start_column: 3,
                        start_env_idx: 2,
                        locations: vec![DebugSourceLocation {
                            address: 2,
                            filename_id: 0,
                            line: 22,
                            column: 10,
                            statement: 3,
                            scope_address: None,
                            env_reg: None,
                            env_idx: 4,
                        }],
                    },
                ],
                lexical_entries: Vec::new(),
                scope_descriptors: Vec::new(),
                textified_callees: Vec::new(),
            });

            let bytes = b.build().unwrap();
            let file = HbcFile::decode(&bytes).unwrap();
            let dbg = file.debug_info.as_ref().unwrap();
            assert_eq!(dbg.function_locations.len(), 2);
            let f1_src_off = file.functions[1]
                .debug_offsets
                .unwrap()
                .source_locations
                .unwrap();
            assert!(f1_src_off > 0);
            let loc1 = dbg.location_for_bytecode(f1_src_off, 2).unwrap();
            assert_eq!(
                (loc1.line, loc1.column, loc1.statement, loc1.env_idx),
                (22, 10, 3, 4)
            );
            let hasm = disassemble_hbc(&file);
            assert!(hasm.contains("env_idx 4"));

            // 2. Direct `(ltag & 1) == 0` absent-location marker in V1 SLEB128 stream!
            let mut src_data = Vec::new();
            write_sleb128(&mut src_data, 0); // func_idx = 0
            write_sleb128(&mut src_data, 10); // line = 10
            write_sleb128(&mut src_data, 1); // col = 1
            write_sleb128(&mut src_data, 0); // env_idx = 0
            // Entry 1: absent marker at bc +3 (`ltag = 0`, no column SLEB128!)
            write_sleb128(&mut src_data, 3);
            write_sleb128(&mut src_data, 0);
            // Entry 2: present location at bc +5 (`address = 8`), `line_delta = +2` -> `(2 << 3) | 1 = 17`, `col_delta = +4`
            write_sleb128(&mut src_data, 5);
            write_sleb128(&mut src_data, (2 << 3) | 1);
            write_sleb128(&mut src_data, 4);
            write_sleb128(&mut src_data, -1); // end of function block (`cur == src_data.len()`)

            let mut raw_dbg = Vec::new();
            let fname_bytes = b"absent.js";
            raw_dbg.extend_from_slice(&1u32.to_le_bytes()); // filenameCount
            raw_dbg.extend_from_slice(&(fname_bytes.len() as u32).to_le_bytes()); // filenameStorageSize
            raw_dbg.extend_from_slice(&1u32.to_le_bytes()); // fileRegionCount
            raw_dbg.extend_from_slice(&(src_data.len() as u32).to_le_bytes()); // debugDataSize
            // filenameTable[0] (offset=0, length=9)
            raw_dbg.extend_from_slice(&0u32.to_le_bytes());
            raw_dbg.extend_from_slice(&(fname_bytes.len() as u32).to_le_bytes());
            raw_dbg.extend_from_slice(fname_bytes);
            // fileRegion[0]
            raw_dbg.extend_from_slice(&0u32.to_le_bytes());
            raw_dbg.extend_from_slice(&0u32.to_le_bytes());
            raw_dbg.extend_from_slice(&DEBUG_V1_INVALID_SOURCE_MAPPING_URL_ID.to_le_bytes());
            raw_dbg.extend_from_slice(&src_data);

            let parsed = parse_debug_info_v98(V98Variant::Release, &raw_dbg).unwrap();
            assert_eq!(parsed.function_locations.len(), 1);
            assert_eq!(parsed.function_locations[0].locations.len(), 2);
            let aloc = &parsed.function_locations[0].locations[0];
            assert_eq!((aloc.address, aloc.line, aloc.column), (3, 0, 0));
            let ploc = &parsed.function_locations[0].locations[1];
            assert_eq!((ploc.address, ploc.line, ploc.column), (8, 12, 5));
        })
        .unwrap();
    handle.join().unwrap();
}

#[test]
fn v1_absent_location_interleaved_roundtrip_bit_exact() {
    let expected_locs = vec![
        DebugSourceLocation {
            address: 0,
            filename_id: 0,
            line: 10,
            column: 4,
            statement: 1,
            scope_address: None,
            env_reg: None,
            env_idx: 2,
        },
        DebugSourceLocation {
            address: 2,
            filename_id: 0,
            line: 0,
            column: 0,
            statement: 0,
            scope_address: None,
            env_reg: None,
            env_idx: 0,
        },
        DebugSourceLocation {
            address: 4,
            filename_id: 0,
            line: 14,
            column: 9,
            statement: 2,
            scope_address: None,
            env_reg: None,
            env_idx: 3,
        },
    ];
    let make_builder = |dbg: HbcDebugInfo| -> HbcBuilder {
        let mut b = HbcBuilder::new(HbcVersion::V99);
        let g = b.add_string("global");
        let mut f0 = FunctionSpec::new(
            g,
            1,
            2,
            vec![
                HbcOp::LoadConstZero { dst: Reg(0) },
                HbcOp::LoadConstTrue { dst: Reg(1) },
                HbcOp::Ret { value: Reg(0) },
            ],
        );
        f0.debug_offsets = Some(FunctionDebugOffsets::source_only(0));
        b.add_function(f0);
        b.set_debug_info(dbg);
        b
    };

    let bytes1 = make_builder(HbcDebugInfo {
        filenames: vec![HbcString::from_latin1(b"interleaved.js", false, None)],
        file_regions: vec![DebugFileRegion {
            from_address: 0,
            filename_id: 0,
            source_mapping_url_id: DEBUG_V1_INVALID_SOURCE_MAPPING_URL_ID,
        }],
        function_locations: vec![FunctionSourceLocations {
            offset: 0,
            function_id: 0,
            filename_id: 0,
            start_line: 10,
            start_column: 1,
            start_env_idx: 1,
            locations: expected_locs.clone(),
        }],
        lexical_entries: Vec::new(),
        scope_descriptors: Vec::new(),
        textified_callees: Vec::new(),
    })
    .build()
    .unwrap();

    let decoded1 = HbcFile::decode(&bytes1).unwrap();
    let dbg1 = decoded1.debug_info.clone().unwrap();
    assert_eq!(dbg1.function_locations[0].locations, expected_locs);

    let bytes2 = make_builder(dbg1).build().unwrap();
    assert_eq!(bytes1, bytes2, "bit-exact V1 absent-location roundtrip");

    let hasm = disassemble_hbc(&decoded1);
    assert!(hasm.contains("bc 2: none"));
    assert!(!hasm.contains("interleaved.js:0:0"));
}

#[test]
fn v1_and_legacy_debug_file_region_bounds_validation() {
    let build_with_region = |ver: HbcVersion, fnames: usize, fid: u32, smap_id: u32| {
        let mut b = HbcBuilder::new(ver);
        let g = b.add_string("global");
        b.add_function(FunctionSpec::new(
            g,
            1,
            1,
            vec![
                HbcOp::LoadConstUndefined { dst: Reg(0) },
                HbcOp::Ret { value: Reg(0) },
            ],
        ));
        b.set_debug_info(HbcDebugInfo {
            filenames: (0..fnames)
                .map(|i| HbcString::from_latin1(format!("f{i}.js").as_bytes(), false, None))
                .collect(),
            file_regions: vec![DebugFileRegion {
                from_address: 0,
                filename_id: fid,
                source_mapping_url_id: smap_id,
            }],
            function_locations: Vec::new(),
            lexical_entries: Vec::new(),
            scope_descriptors: Vec::new(),
            textified_callees: Vec::new(),
        });
        b.build()
    };

    // V1 (`v99`): `u32::MAX` (`DEBUG_NO_OFFSET`) MUST be rejected; `0` and `< filenames.len()` succeed!
    assert!(matches!(
        build_with_region(HbcVersion::V99, 1, 0, u32::MAX),
        Err(Error::DebugInfoOutOfBounds { .. })
    ));
    assert!(matches!(
        build_with_region(HbcVersion::V99, 2, 2, 0),
        Err(Error::DebugInfoOutOfBounds { .. })
    ));
    assert!(matches!(
        build_with_region(HbcVersion::V99, 2, 0, 2),
        Err(Error::DebugInfoOutOfBounds { .. })
    ));
    let v99_ok0 = build_with_region(
        HbcVersion::V99,
        1,
        0,
        DEBUG_V1_INVALID_SOURCE_MAPPING_URL_ID,
    )
    .expect("v99 source_mapping_url_id = 0 must succeed");
    assert!(HbcFile::decode(&v99_ok0).is_ok());
    let v99_ok1 = build_with_region(HbcVersion::V99, 2, 0, 1)
        .expect("v99 valid source_mapping_url_id = 1 must succeed");
    assert_eq!(
        HbcFile::decode(&v99_ok1)
            .unwrap()
            .debug_info
            .unwrap()
            .file_regions[0]
            .source_mapping_url_id,
        1
    );

    // Patch raw V99 `DebugFileRegion.source_mapping_url_id` (`dbg_off + 16 + 8 + 6 + 8`) to `u32::MAX`:
    // rejected in Strict, `DebugInfoMalformed` in Forensic!
    let mut bad_v99 = v99_ok0;
    let dbg_off =
        u32::from_le_bytes([bad_v99[108], bad_v99[109], bad_v99[110], bad_v99[111]]) as usize;
    let smap_pos = dbg_off + 16 + 8 + 5 + 8;
    bad_v99[smap_pos..smap_pos + 4].copy_from_slice(&u32::MAX.to_le_bytes());
    resign_footer(&mut bad_v99);
    assert!(matches!(
        HbcFile::decode(&bad_v99),
        Err(Error::DebugInfoOutOfBounds { .. })
    ));
    let forensic = HbcFile::decode_with_options(&bad_v99, DecodeOptions::forensic()).unwrap();
    assert!(forensic.debug_info.is_none());
    assert!(
        forensic
            .diagnostics
            .iter()
            .any(|d| matches!(d, DecodeDiagnostic::DebugInfoMalformed { .. }))
    );

    // Legacy (`v96`): `DEBUG_NO_OFFSET` (`u32::MAX`) and `< filenames.len()` succeed; out-of-bounds fails!
    let v96_ok = build_with_region(HbcVersion::V96, 1, 0, DEBUG_NO_OFFSET).unwrap();
    assert!(HbcFile::decode(&v96_ok).is_ok());
    assert!(matches!(
        build_with_region(HbcVersion::V96, 1, 0, 5),
        Err(Error::DebugInfoOutOfBounds { .. })
    ));
}

#[test]
fn v1_adversarial_malformed_container_rejections() {
    let mut b = HbcBuilder::new(HbcVersion::V99);
    let s_global = b.add_string("global");
    let id_k = b.add_identifier("k");
    let _ = b.add_object_shape(&[SldValue::String(id_k)]).unwrap();
    b.add_function(FunctionSpec::new(
        s_global,
        1,
        2,
        vec![
            HbcOp::UIntSwitchImm {
                val: Reg(0),
                default_target: Label(1),
                min: 0,
                max: 3,
                cases: vec![(0, Label(1)), (1, Label(1)), (2, Label(1)), (3, Label(1))],
            },
            HbcOp::Ret { value: Reg(0) },
        ],
    ));
    let base = b.build().unwrap();
    assert!(HbcFile::decode(&base).is_ok());

    // 1. Corrupt V1 SmallFuncHeader flags (`raw[128 + 11]`): `FuncKind` bit pattern `3` (`bits 6..8` = `0xC0`)
    let mut bad_kind = base.clone();
    bad_kind[128 + 11] = (bad_kind[128 + 11] & !0xC0) | 0xC0;
    resign_footer(&mut bad_kind);
    assert!(matches!(
        HbcFile::decode(&bad_kind),
        Err(Error::InvalidFunctionHeaderFlags { func_id: 0, .. })
    ));

    // 2. Non-overflowed V1 SmallFuncHeader with `has_exception_handler = 1` (`bit 3` = `0x08`)
    let mut bad_small_eh = base.clone();
    bad_small_eh[128 + 11] |= 0x08;
    resign_footer(&mut bad_small_eh);
    assert!(matches!(
        HbcFile::decode(&bad_small_eh),
        Err(Error::InvalidFunctionHeaderFlags { func_id: 0, .. })
    ));

    // 3. Corrupt `ShapeTableEntry.key_buffer_offset` out of bounds (`999`)
    let mut bad_shape = base.clone();
    let needle = [0u8, 0, 0, 0, 1, 0, 0, 0];
    let shape_pos = bad_shape[HEADER_SIZE..]
        .windows(8)
        .rposition(|w| w == needle)
        .unwrap()
        + HEADER_SIZE;
    bad_shape[shape_pos..shape_pos + 4].copy_from_slice(&999u32.to_le_bytes());
    resign_footer(&mut bad_shape);
    assert!(matches!(
        HbcFile::decode(&bad_shape),
        Err(Error::ShapeKeyOffsetOutOfBounds { shape_id: 0, .. })
    ));

    // 4. Negative `addressDelta` in V1 `DebugInfo` rejected in Strict, diagnostic in Forensic!
    let mut neg_src = Vec::new();
    write_sleb128(&mut neg_src, 0);
    write_sleb128(&mut neg_src, 1);
    write_sleb128(&mut neg_src, 1);
    write_sleb128(&mut neg_src, 0);
    write_sleb128(&mut neg_src, -4); // negative addressDelta!
    let mut bad_dbg = Vec::new();
    bad_dbg.extend_from_slice(&0u32.to_le_bytes());
    bad_dbg.extend_from_slice(&0u32.to_le_bytes());
    bad_dbg.extend_from_slice(&0u32.to_le_bytes());
    bad_dbg.extend_from_slice(&(neg_src.len() as u32).to_le_bytes());
    bad_dbg.extend_from_slice(&neg_src);
    assert!(matches!(
        parse_debug_info_v98(V98Variant::Release, &bad_dbg),
        Err(Error::DebugInfoOutOfBounds { .. })
    ));

    // Also attach corrupt debug_info to container and verify Forensic recovery!
    let mut with_bad_dbg = base[..base.len() - FOOTER_SIZE].to_vec();
    while (with_bad_dbg.len() & 3) != 0 {
        with_bad_dbg.push(0);
    }
    let dbg_off = with_bad_dbg.len() as u32;
    with_bad_dbg.extend_from_slice(&bad_dbg);
    let new_len = (with_bad_dbg.len() + FOOTER_SIZE) as u32;
    with_bad_dbg.extend_from_slice(&[0u8; FOOTER_SIZE]);
    with_bad_dbg[32..36].copy_from_slice(&new_len.to_le_bytes());
    with_bad_dbg[108..112].copy_from_slice(&dbg_off.to_le_bytes());
    resign_footer(&mut with_bad_dbg);
    assert!(matches!(
        HbcFile::decode(&with_bad_dbg),
        Err(Error::DebugInfoOutOfBounds { .. })
    ));
    let forensic = HbcFile::decode_with_options(&with_bad_dbg, DecodeOptions::forensic()).unwrap();
    assert!(
        forensic
            .diagnostics
            .iter()
            .any(|d| matches!(d, DecodeDiagnostic::DebugInfoMalformed { .. }))
    );

    // 5. `DecodeBudget` charges `UIntSwitchImm` cases under tight explicit `max_decoded_bytes`.
    assert!(matches!(
        HbcFile::decode_with_options(&base, DecodeOptions::strict().with_max_decoded_bytes(96)),
        Err(Error::DecodeBudgetExceeded { limit: 96, .. })
    ));
}

#[test]
fn v1_hasm_disassembler_formats_all_59_v1_opcodes() {
    // 1. All 58 V1 opcodes present in `v99`:
    let mut b99 = HbcBuilder::new(HbcVersion::V99);
    let s_g = b99.add_string("global");
    let id_p = b99.add_identifier("prop");
    let (sh0, val_off) = b99
        .add_v1_object_literal(&[SldValue::String(id_p)], &[SldValue::Integer(1)])
        .unwrap();

    let mut v99_ops = vec![
        HbcOp::NewObjectWithBufferV98 {
            dst: Reg(2),
            shape_id: sh0,
            val_buf_idx: val_off,
        },
        HbcOp::NewObjectWithBufferAndParent {
            dst: Reg(2),
            parent: Reg(0),
            shape_id: sh0,
            val_buf_idx: val_off,
        },
        HbcOp::NewTypedObjectWithBuffer {
            dst: Reg(2),
            parent: Reg(0),
            shape_id: sh0,
            val_buf_idx: val_off,
            non_enumerable: 1,
        },
        HbcOp::NewFastArray {
            dst: Reg(0),
            size: 4,
        },
        HbcOp::FastArrayLength {
            dst: Reg(1),
            array: Reg(0),
        },
        HbcOp::FastArrayLoad {
            dst: Reg(1),
            array: Reg(0),
            index: Reg(1),
        },
        HbcOp::FastArrayStore {
            array: Reg(0),
            index: Reg(1),
            value: Reg(1),
        },
        HbcOp::FastArrayPush {
            array: Reg(0),
            value: Reg(1),
        },
        HbcOp::FastArrayAppend {
            dst_array: Reg(0),
            src_array: Reg(0),
        },
        HbcOp::AddS {
            dst: Reg(1),
            lhs: Reg(0),
            rhs: Reg(0),
        },
        HbcOp::ToUint32 {
            dst: Reg(1),
            src: Reg(0),
        },
        HbcOp::ToPropertyKey {
            dst: Reg(1),
            src: Reg(0),
        },
        HbcOp::TypeOfIs {
            dst: Reg(1),
            src: Reg(0),
            types_mask: 0x0041,
        },
        HbcOp::GetParentEnvironment {
            dst: Reg(1),
            level: 0,
        },
        HbcOp::GetEnvironmentV98 {
            dst: Reg(1),
            env: Reg(1),
            level: 0,
        },
        HbcOp::GetClosureEnvironment {
            dst: Reg(1),
            closure: Reg(0),
        },
        HbcOp::CreateFunctionEnvironment {
            dst: Reg(1),
            size: 2,
        },
        HbcOp::CreateTopLevelEnvironment {
            dst: Reg(1),
            size: 2,
        },
        HbcOp::CreateEnvironmentV98 {
            dst: Reg(1),
            parent_env: Reg(1),
            size: 2,
        },
        HbcOp::LoadParentNoTraps {
            dst: Reg(2),
            obj: Reg(0),
        },
        HbcOp::TypedLoadParent {
            dst: Reg(2),
            obj: Reg(0),
        },
        HbcOp::GetByIdWithReceiver {
            dst: Reg(2),
            obj: Reg(0),
            cache_idx: 0xFF,
            receiver: Reg(0),
            name_id: id_p,
        },
        HbcOp::PutByIdLoose {
            obj: Reg(0),
            value: Reg(1),
            cache_idx: 0xFF,
            name_id: id_p,
        },
        HbcOp::PutByIdStrict {
            obj: Reg(0),
            value: Reg(1),
            cache_idx: 0xFF,
            name_id: id_p,
        },
        HbcOp::TryPutByIdLoose {
            obj: Reg(0),
            value: Reg(1),
            cache_idx: 0xFF,
            name_id: id_p,
        },
        HbcOp::TryPutByIdStrict {
            obj: Reg(0),
            value: Reg(1),
            cache_idx: 0xFF,
            name_id: id_p,
        },
        HbcOp::PutOwnBySlotIdx {
            obj: Reg(0),
            value: Reg(1),
            slot_idx: 0,
        },
        HbcOp::GetOwnBySlotIdx {
            dst: Reg(2),
            obj: Reg(0),
            slot_idx: 0,
        },
        HbcOp::DefineOwnById {
            obj: Reg(0),
            value: Reg(1),
            cache_idx: 0xFF,
            name_id: id_p,
        },
        HbcOp::DefineOwnByIndex {
            obj: Reg(0),
            value: Reg(1),
            index: 0,
        },
        HbcOp::DefineOwnInDenseArray {
            array: Reg(0),
            value: Reg(1),
            index: 0,
        },
        HbcOp::DefineOwnByVal {
            obj: Reg(0),
            value: Reg(1),
            key: Reg(1),
            enumerable: 1,
        },
        HbcOp::GetByIndex {
            dst: Reg(2),
            obj: Reg(0),
            index: 0,
        },
        HbcOp::GetByValWithReceiver {
            dst: Reg(2),
            obj: Reg(0),
            key: Reg(1),
            receiver: Reg(0),
        },
        HbcOp::PutByValLoose {
            obj: Reg(0),
            key: Reg(1),
            value: Reg(1),
        },
        HbcOp::PutByValStrict {
            obj: Reg(0),
            key: Reg(1),
            value: Reg(1),
        },
        HbcOp::PutByValWithReceiver {
            obj: Reg(0),
            key: Reg(1),
            value: Reg(1),
            receiver: Reg(0),
            is_strict: 1,
        },
        HbcOp::DelByValV98 {
            dst: Reg(2),
            obj: Reg(0),
            key: Reg(1),
            is_strict: 1,
        },
        HbcOp::CreatePrivateName {
            dst: Reg(2),
            desc_id: id_p,
        },
        HbcOp::PrivateIsIn {
            dst: Reg(2),
            sym: Reg(2),
            obj: Reg(0),
            cache_idx: 0,
        },
        HbcOp::AddOwnPrivateBySym {
            obj: Reg(0),
            value: Reg(1),
            sym: Reg(2),
        },
        HbcOp::GetOwnPrivateBySym {
            dst: Reg(2),
            obj: Reg(0),
            cache_idx: 0,
            sym: Reg(2),
        },
        HbcOp::PutOwnPrivateBySym {
            obj: Reg(0),
            value: Reg(1),
            cache_idx: 0,
            sym: Reg(2),
        },
        HbcOp::DefineOwnGetterSetterByVal {
            obj: Reg(0),
            key: Reg(1),
            getter: Reg(0),
            setter: Reg(0),
            enumerable: 0,
        },
        HbcOp::CreateBaseClass {
            dst_closure: Reg(2),
            dst_home_obj: Reg(3),
            env: Reg(1),
            func_id: FunctionId(0),
        },
        HbcOp::CreateDerivedClass {
            dst_closure: Reg(2),
            dst_home_obj: Reg(3),
            env: Reg(1),
            super_class: Reg(0),
            func_id: FunctionId(0),
        },
        HbcOp::CreateThisForNew {
            dst: Reg(2),
            closure: Reg(0),
            cache_idx: 0,
        },
        HbcOp::CreateThisForSuper {
            dst: Reg(2),
            super_ctor: Reg(0),
            new_target: Reg(0),
            cache_idx: 0,
        },
        HbcOp::CallWithNewTarget {
            dst: Reg(2),
            callee: Reg(0),
            new_target: Reg(0),
            argc: 1,
        },
        HbcOp::CallWithNewTargetLong {
            dst: Reg(2),
            callee: Reg(0),
            new_target: Reg(0),
            argc_reg: Reg(1),
        },
        HbcOp::CallRequire {
            dst: Reg(2),
            callee: Reg(0),
            mod_idx: 7,
        },
        HbcOp::ThrowIfUndefined {
            dst: Reg(2),
            src: Reg(0),
        },
        HbcOp::ThrowIfThisInitialized {
            checked_this: Reg(0),
        },
        HbcOp::GetArgumentsPropByValLoose {
            dst: Reg(2),
            index: Reg(1),
            lazy_reg: Reg(0),
        },
        HbcOp::GetArgumentsPropByValStrict {
            dst: Reg(2),
            index: Reg(1),
            lazy_reg: Reg(0),
        },
        HbcOp::ReifyArgumentsStrict { lazy_reg: Reg(0) },
        HbcOp::ReifyArgumentsLoose { lazy_reg: Reg(0) },
    ];
    let ret_lbl = Label((v99_ops.len() + 5) as u32);
    v99_ops.extend([
        HbcOp::JmpTypeOfIs {
            target: ret_lbl,
            cond: Reg(0),
            types_mask: 0x0003,
        },
        HbcOp::JmpBuiltinIs {
            target: ret_lbl,
            builtin_idx: 0,
            cond: Reg(0),
        },
        HbcOp::JmpBuiltinIsNot {
            target: ret_lbl,
            builtin_idx: 0,
            cond: Reg(0),
        },
        HbcOp::UIntSwitchImm {
            val: Reg(0),
            default_target: ret_lbl,
            min: 0,
            max: 0,
            cases: vec![(0, ret_lbl)],
        },
        HbcOp::StringSwitchImm {
            val: Reg(0),
            table_id: 0,
            default_target: ret_lbl,
            cases: vec![(id_p, ret_lbl)],
        },
        HbcOp::Ret { value: Reg(2) },
    ]);
    // 57 + 5 = 62 ops before `Ret` (`58` distinct V1 variants in `v99`, plus `CacheNewObject` in `v98` = 59!)
    assert_eq!(v99_ops.len(), 63);
    b99.add_function(FunctionSpec::new(s_g, 1, 12, v99_ops));
    let raw99 = b99.build().unwrap();
    let dec99 = HbcFile::decode(&raw99).unwrap();
    let hasm99 = disassemble_hbc(&dec99);
    for expected in [
        "NewObjectWithBuffer",
        "NewObjectWithBufferAndParent",
        "NewTypedObjectWithBuffer",
        "NewFastArray",
        "FastArrayLength",
        "FastArrayLoad",
        "FastArrayStore",
        "FastArrayPush",
        "FastArrayAppend",
        "AddS",
        "ToUint32",
        "ToPropertyKey",
        "TypeOfIs",
        "GetParentEnvironment",
        "GetEnvironment",
        "GetClosureEnvironment",
        "CreateFunctionEnvironment",
        "CreateTopLevelEnvironment",
        "CreateEnvironment",
        "LoadParentNoTraps",
        "TypedLoadParent",
        "GetByIdWithReceiver",
        "PutByIdLoose",
        "PutByIdStrict",
        "TryPutByIdLoose",
        "TryPutByIdStrict",
        "PutOwnBySlotIdx",
        "GetOwnBySlotIdx",
        "DefineOwnById",
        "DefineOwnByIndex",
        "DefineOwnInDenseArray",
        "DefineOwnByVal",
        "GetByIndex",
        "GetByValWithReceiver",
        "PutByValLoose",
        "PutByValStrict",
        "PutByValWithReceiver",
        "DelByVal",
        "CreatePrivateName",
        "PrivateIsIn",
        "AddOwnPrivateBySym",
        "GetOwnPrivateBySym",
        "PutOwnPrivateBySym",
        "DefineOwnGetterSetterByVal",
        "CreateBaseClass",
        "CreateDerivedClass",
        "CreateThisForNew",
        "CreateThisForSuper",
        "CallWithNewTarget",
        "CallWithNewTargetLong",
        "CallRequire",
        "ThrowIfUndefined",
        "ThrowIfThisInitialized",
        "GetArgumentsPropByValLoose",
        "GetArgumentsPropByValStrict",
        "ReifyArgumentsStrict",
        "ReifyArgumentsLoose",
        "JmpTypeOfIs",
        "JmpBuiltinIs",
        "JmpBuiltinIsNot",
        "UIntSwitchImm",
        "StringSwitchImm",
        "sh0",
    ] {
        assert!(
            hasm99.contains(expected),
            "missing `{expected}` in:\n{hasm99}"
        );
    }

    // 2. Plus the 59th V1 opcode (`CacheNewObject` in `v98`):
    let mut b98 = HbcBuilder::new(HbcVersion::V98);
    let s_g98 = b98.add_string("global");
    let id_p98 = b98.add_identifier("prop");
    let sh98 = b98.add_object_shape(&[SldValue::String(id_p98)]).unwrap();
    b98.add_function(FunctionSpec::new(
        s_g98,
        1,
        3,
        vec![
            HbcOp::LoadConstUndefined { dst: Reg(0) },
            HbcOp::CacheNewObject {
                dst: Reg(0),
                constructor: Reg(0),
                keys_shape_id: sh98,
                cache_idx: 0,
            },
            HbcOp::Ret { value: Reg(0) },
        ],
    ));
    let raw98 = b98.build().unwrap();
    let dec98 = HbcFile::decode(&raw98).unwrap();
    let hasm98 = disassemble_hbc(&dec98);
    assert!(hasm98.contains("CacheNewObject"));
}
