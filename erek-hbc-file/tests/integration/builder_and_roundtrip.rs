//! L1 pure-Rust round-trip tests for `HbcBuilder`, `HbcFile::decode`, strings (ASCII, Latin-1,
//! UTF-16, unpaired lone surrogates, overflow >255 strings), `SLD` literal buffers, `BigInt`s,
//! `RegExp` bytecode, `CJS` modules, overflow `FunctionHeader`s, `SwitchImm`, `ExceptionHandlerInfo`,
//! `DebugInfo` (`v84`–`v90` & `v94`–`v96`), `N20` determinism, and `.hasm` disassembly.

use erek_hbc_file::{
    BytecodeOptions, CjsModuleEntry, DebugFileRegion, DebugSourceLocation, FunctionDebugOffsets,
    FunctionId, FunctionSourceLocations, FunctionSpec, HbcBigInt, HbcBuilder, HbcDebugInfo,
    HbcFile, HbcOp, HbcRegexOpcode, HbcString, HbcVersion, Label, LabelExceptionHandler,
    LexicalScopeEntry, ProhibitInvoke, REGEX_HEADER_SIZE, Reg, RegexBytecodeHeader, RegexOp,
    RegexSyntaxFlags, ScopeDescEntry, SldValue, TextifiedCalleeEntry, disassemble_function,
    disassemble_hbc, inspect_summary, is_hbc_magic, jenkins_hash_str, parse_regex_bytecode,
    validate_footer_hash,
};

#[test]
fn roundtrip_across_all_legacy_versions_v84_to_v96() {
    for &version in HbcVersion::ALL.iter().filter(|v| !v.is_v1()) {
        let mut b = HbcBuilder::new(version);
        b.set_options(BytecodeOptions {
            static_builtins: true,
            cjs_modules_statically_resolved: false,
            has_async: true,
            extra_bits: 0,
        })
        .set_source_hash([0x42; 20])
        .set_segment_id(7)
        .set_epilogue(b"RNOH_EPILOGUE_TAG".to_vec());

        let s_global = b.add_string("global");
        let s_latin1 = b.add_latin1_string(&[0x41, 0x80, 0xE9, 0xFF], false);
        let s_utf16 = b.add_string("中文😀");
        // Unpaired high & low surrogates: `a \uD800 b \uDC00`
        let lone_units = [0x0061u16, 0xD800, 0x0062, 0xDC00];
        let s_lone = b.add_utf16_string(&lone_units, false);
        let long_ascii = "Z".repeat(310);
        let s_overflow = b.add_string(&long_ascii);
        let id_prop = b.add_identifier("myProp");
        let id_u16 = b.add_identifier("键_𠮷");

        // SLD array with 20 elements (exercises 2-byte big-endian tag `>= 16`) + mixed literals.
        let mut arr20: Vec<SldValue> = (1..=20).map(SldValue::Integer).collect();
        arr20.push(SldValue::Null);
        arr20.push(SldValue::Bool(true));
        arr20.push(SldValue::Bool(false));
        arr20.push(SldValue::from_f64(-0.0));
        arr20.push(SldValue::from_f64(3.25));
        arr20.push(SldValue::String(s_utf16));
        let arr_off = b.append_array_sld(&arr20).unwrap();

        let obj_keys = vec![SldValue::String(id_prop), SldValue::String(id_u16)];
        let obj_vals = vec![SldValue::Integer(99), SldValue::String(s_lone)];
        let (key_off, val_off) = b.append_object_sld(&obj_keys, &obj_vals).unwrap();

        let bi_opt = if version.has_bigint_table() {
            let _ = b.add_bigint(0).unwrap();
            let _ = b.add_bigint(128).unwrap();
            let _ = b.add_bigint(-129).unwrap();
            // 160-bit negative two's complement
            let bi_big = b
                .add_bigint_bytes(vec![
                    0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80,
                ])
                .unwrap();
            Some(bi_big)
        } else {
            assert!(b.add_bigint(1).is_err());
            None
        };

        // Build a synthetic compiled RegExp program (`^a$`).
        let mut re_bytes = Vec::new();
        re_bytes.extend_from_slice(
            &RegexBytecodeHeader {
                marked_count: 0,
                loop_count: 0,
                syntax_flags: RegexSyntaxFlags::IGNORE_CASE.bits(),
                constraints: 0,
            }
            .to_bytes(),
        );
        re_bytes.push(HbcRegexOpcode::LeftAnchor as u8);
        re_bytes.extend_from_slice(&[HbcRegexOpcode::MatchCharICase8 as u8, b'A']);
        re_bytes.push(HbcRegexOpcode::RightAnchor as u8);
        re_bytes.push(HbcRegexOpcode::Goal as u8);
        let re_id = b.add_regexp(re_bytes);

        let mut ops = vec![
            HbcOp::LoadParam {
                dst: Reg(0),
                param_idx: 1,
            },
            HbcOp::NewArrayWithBuffer {
                dst: Reg(1),
                size_hint: 26,
                static_elements: 26,
                array_buf_idx: arr_off,
            },
            HbcOp::NewObjectWithBuffer {
                dst: Reg(2),
                size_hint: 2,
                static_elements: 2,
                key_buf_idx: key_off,
                val_buf_idx: val_off,
            },
            HbcOp::CreateRegExp {
                dst: Reg(3),
                pattern_id: s_global,
                flags_id: s_global,
                regexp_id: re_id,
            },
            HbcOp::SwitchImm {
                val: Reg(0),
                table_offset: 0,
                default_target: Label(7),
                min: 0,
                max: 1,
                cases: vec![(0, Label(5)), (1, Label(6))],
            },
            HbcOp::Ret { value: Reg(1) },
            HbcOp::Ret { value: Reg(2) },
            HbcOp::Catch { dst: Reg(4) },
            HbcOp::Ret { value: Reg(4) },
        ];
        if let Some(bid) = bi_opt {
            ops.insert(
                4,
                HbcOp::LoadConstBigInt {
                    dst: Reg(3),
                    bigint_id: bid,
                },
            );
            // Adjust labels by +1 after insertion at index 4.
            if let HbcOp::SwitchImm {
                default_target,
                cases,
                ..
            } = &mut ops[5]
            {
                default_target.0 += 1;
                for (_, l) in cases {
                    l.0 += 1;
                }
            }
        }
        let catch_lbl = Label((ops.len() - 2) as u32);
        let mut fn_spec = FunctionSpec::new(s_global, 2, 6, ops);
        fn_spec.strict_mode = true;
        fn_spec
            .label_exception_handlers
            .push(LabelExceptionHandler {
                start: Label(0),
                end: catch_lbl,
                target: catch_lbl,
            });
        let fn0 = b.add_function(fn_spec);

        // Second function with > 130 parameters to force 31-byte overflow `FunctionHeader`!
        let mut big_fn = FunctionSpec::new(
            id_prop,
            135,
            140,
            vec![
                HbcOp::LoadParam {
                    dst: Reg(0),
                    param_idx: 134,
                },
                HbcOp::Ret { value: Reg(0) },
            ],
        );
        big_fn.prohibit_invoke = ProhibitInvoke::ProhibitConstruct;
        let fn1 = b.add_function(big_fn);

        b.add_cjs_module(CjsModuleEntry::Dynamic {
            filename_id: s_global,
            function_id: fn0,
        });
        b.add_function_source(fn1, s_overflow);

        let bytes = b.build().expect("build container");
        let bytes_again = b.build().expect("deterministic build");
        assert_eq!(bytes, bytes_again, "N20 bit-exact builder output");
        assert!(is_hbc_magic(&bytes));
        assert!(validate_footer_hash(&bytes).unwrap());

        let summary = inspect_summary(&bytes).unwrap();
        assert!(summary.footer_valid);
        assert_eq!(summary.epilogue_len, b"RNOH_EPILOGUE_TAG".len());
        assert_eq!(summary.header.version, version);
        assert_eq!(summary.header.overflow_string_count, 1);

        let file = HbcFile::decode(&bytes).expect("strict decode");
        assert!(file.diagnostics.is_empty());
        assert_eq!(file.epilogue, b"RNOH_EPILOGUE_TAG");
        assert_eq!(file.header.segment_id, 7);
        assert_eq!(file.header.source_hash, [0x42; 20]);

        // Verify Latin-1 0x80..0xFF widened cleanly to Unicode scalar values!
        assert_eq!(
            file.string(s_latin1).unwrap().as_str(),
            Some("A\u{0080}\u{00E9}\u{00FF}")
        );
        assert_eq!(file.string(s_utf16).unwrap().as_str(), Some("中文😀"));
        assert_eq!(
            file.string(s_overflow).unwrap().as_str(),
            Some(long_ascii.as_str())
        );

        // Verify unpaired UTF-16 surrogates preserved losslessly!
        let dec_lone = file.string(s_lone).unwrap();
        assert!(dec_lone.utf8.is_none());
        assert_eq!(dec_lone.to_utf16_units(), lone_units);
        assert_eq!(dec_lone.to_lossy_str(), "a\u{FFFD}b\u{FFFD}");

        // Verify Jenkins hashes.
        assert_eq!(
            file.string(id_prop).unwrap().identifier_hash,
            Some(jenkins_hash_str("myProp"))
        );
        assert_eq!(
            file.string(id_u16).unwrap().identifier_hash,
            Some(jenkins_hash_str("键_𠮷"))
        );

        // Verify SLD decoding (including -0.0 sign bit!).
        let dec_arr = file.decode_array_literal(arr_off, 26).unwrap();
        assert_eq!(dec_arr.len(), 26);
        assert_eq!(dec_arr[0], SldValue::Integer(1));
        assert_eq!(dec_arr[19], SldValue::Integer(20));
        assert_eq!(dec_arr[20], SldValue::Null);
        assert_eq!(dec_arr[23], SldValue::Number((-0.0f64).to_bits()));

        let dec_obj = file.decode_object_literal(key_off, val_off, 2).unwrap();
        assert_eq!(
            dec_obj,
            vec![
                (SldValue::String(id_prop), SldValue::Integer(99)),
                (SldValue::String(id_u16), SldValue::String(s_lone)),
            ]
        );

        // Verify functions & overflow FunctionHeader.
        assert_eq!(file.functions[0].param_count_incl_this, 2);
        assert_eq!(file.functions[0].explicit_param_count(), 1);
        assert!(!file.functions[0].flags.overflowed);
        assert_eq!(file.functions[0].exception_handlers.len(), 1);

        assert!(file.functions[1].flags.overflowed);
        assert_eq!(file.functions[1].param_count_incl_this, 135);
        assert_eq!(file.functions[1].explicit_param_count(), 134);
        assert_eq!(file.functions[1].frame_size, 140);

        // Verify deterministic `.hasm` disassembly.
        let hasm1 = disassemble_hbc(&file);
        let hasm2 = disassemble_hbc(&file);
        assert_eq!(hasm1, hasm2);
        assert!(hasm1.contains("NCFunction<myProp>1(params: 135, registers: 140"));
        assert!(hasm1.contains("Exception Handlers:"));
        assert!(disassemble_function(&file, FunctionId(99)).is_err());
    }
}

#[test]
fn bigint_arbitrary_precision_twos_complement_formatting() {
    assert_eq!(HbcBigInt::from_i128(0).raw_bytes, Vec::<u8>::new());
    assert_eq!(HbcBigInt::from_i128(0).to_decimal_string(), "0");
    assert_eq!(HbcBigInt::from_i128(127).raw_bytes, vec![0x7F]);
    assert_eq!(HbcBigInt::from_i128(128).raw_bytes, vec![0x80, 0x00]);
    assert_eq!(HbcBigInt::from_i128(-128).raw_bytes, vec![0x80]);
    assert_eq!(HbcBigInt::from_i128(-129).raw_bytes, vec![0x7F, 0xFF]);

    // +2^128 = 340282366920938463463374607431768211456 (`17` bytes: 16 zeros + 0x01)
    let mut pos_2_128 = vec![0u8; 16];
    pos_2_128.push(0x01);
    let bi_pos = HbcBigInt {
        raw_bytes: pos_2_128,
    };
    assert_eq!(bi_pos.to_i128(), None);
    assert_eq!(
        bi_pos.to_decimal_string(),
        "340282366920938463463374607431768211456"
    );

    // -2^128 = -340282366920938463463374607431768211456 (`17` bytes: 16 zeros + 0xFF)
    let mut neg_2_128 = vec![0u8; 16];
    neg_2_128.push(0xFF);
    let bi_neg = HbcBigInt {
        raw_bytes: neg_2_128,
    };
    assert_eq!(bi_neg.to_i128(), None);
    assert_eq!(
        bi_neg.to_decimal_string(),
        "-340282366920938463463374607431768211456"
    );
}

#[test]
fn debug_info_roundtrip_legacy_v84_and_scoped_v96_with_256k_stack() {
    // Run inside an explicit 256 KiB stack thread to verify zero stack recursion!
    let handle = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            // 1. v84 DebugInfo (`lexical_entries`)
            let mut b84 = HbcBuilder::new(HbcVersion::V84);
            let g84 = b84.add_string("global");
            let mut f84 = FunctionSpec::new(
                g84,
                1,
                2,
                vec![
                    HbcOp::LoadConstZero { dst: Reg(0) },
                    HbcOp::Ret { value: Reg(0) },
                ],
            );
            f84.debug_offsets = Some(FunctionDebugOffsets {
                source_locations: Some(0),
                lexical_or_scope_data: Some(0),
                textified_callees: None,
            });
            b84.add_function(f84);
            b84.set_debug_info(HbcDebugInfo {
                filenames: vec![HbcString::from_latin1(b"app.js", false, None)],
                file_regions: vec![DebugFileRegion {
                    from_address: 0,
                    filename_id: 0,
                    source_mapping_url_id: u32::MAX,
                }],
                function_locations: vec![FunctionSourceLocations {
                    offset: 0,
                    function_id: 0,
                    filename_id: 0,
                    start_line: 1,
                    start_column: 1,
                    start_env_idx: 0,
                    locations: vec![DebugSourceLocation {
                        address: 2,
                        filename_id: 0,
                        line: 3,
                        column: 5,
                        statement: 1,
                        scope_address: None,
                        env_reg: None,
                        env_idx: 0,
                    }],
                }],
                lexical_entries: vec![LexicalScopeEntry {
                    offset: 0,
                    parent_function_id: None,
                    variable_names: vec!["alpha".to_owned(), "beta".to_owned()],
                }],
                scope_descriptors: Vec::new(),
                textified_callees: Vec::new(),
            });
            let bytes84 = b84.build().unwrap();
            let dec84 = HbcFile::decode(&bytes84).unwrap();
            let dbg84 = dec84.debug_info.as_ref().unwrap();
            assert_eq!(
                dbg84.lexical_entries[0].variable_names,
                vec!["alpha", "beta"]
            );
            assert_eq!(dbg84.location_for_bytecode(0, 2).unwrap().line, 3);

            // 2. v96 DebugInfo (`scope_descriptors` + `textified_callees` + UTF-16 filename)
            let mut b96 = HbcBuilder::new(HbcVersion::V96);
            let g96 = b96.add_string("global");
            let mut f96 = FunctionSpec::new(
                g96,
                1,
                2,
                vec![
                    HbcOp::LoadConstZero { dst: Reg(0) },
                    HbcOp::Ret { value: Reg(0) },
                ],
            );
            f96.debug_offsets = Some(FunctionDebugOffsets {
                source_locations: Some(0),
                lexical_or_scope_data: Some(0),
                textified_callees: Some(0),
            });
            b96.add_function(f96);
            let u16_fname: Vec<u16> = "模块.js".encode_utf16().collect();
            b96.set_debug_info(HbcDebugInfo {
                filenames: vec![HbcString::from_utf16_units(&u16_fname, false, None)],
                file_regions: vec![DebugFileRegion {
                    from_address: 0,
                    filename_id: 0,
                    source_mapping_url_id: u32::MAX,
                }],
                function_locations: vec![FunctionSourceLocations {
                    offset: 0,
                    function_id: 0,
                    filename_id: 0,
                    start_line: 10,
                    start_column: 2,
                    start_env_idx: 0,
                    locations: vec![DebugSourceLocation {
                        address: 2,
                        filename_id: 0,
                        line: 12,
                        column: 8,
                        statement: 2,
                        scope_address: Some(0),
                        env_reg: Some(0),
                        env_idx: 0,
                    }],
                }],
                lexical_entries: Vec::new(),
                scope_descriptors: vec![ScopeDescEntry {
                    offset: 0,
                    parent_scope_offset: None,
                    is_inner_scope: false,
                    is_dynamic: false,
                    raw_flags: 0,
                    variable_names: vec!["captured".to_owned()],
                }],
                textified_callees: vec![TextifiedCalleeEntry {
                    offset: 0,
                    callees: vec![(2, "helperFn".to_owned())],
                }],
            });
            let bytes96 = b96.build().unwrap();
            let dec96 = HbcFile::decode(&bytes96).unwrap();
            let dbg96 = dec96.debug_info.as_ref().unwrap();
            assert_eq!(dbg96.filenames[0].as_str(), Some("模块.js"));
            assert_eq!(dbg96.scope_descriptors[0].variable_names, vec!["captured"]);
            assert_eq!(
                dbg96.textified_callees[0].callees,
                vec![(2, "helperFn".to_owned())]
            );
            let dis = disassemble_hbc(&dec96);
            assert!(dis.contains("; 模块.js:12:8"));
        })
        .unwrap();
    handle.join().unwrap();
}

#[test]
fn regex_all_variable_and_loop_opcodes_roundtrip() {
    let mut blob = Vec::new();
    blob.extend_from_slice(
        &RegexBytecodeHeader {
            marked_count: 2,
            loop_count: 2,
            syntax_flags: (RegexSyntaxFlags::MULTILINE | RegexSyntaxFlags::GLOBAL).bits(),
            constraints: 3,
        }
        .to_bytes(),
    );
    assert_eq!(blob.len(), REGEX_HEADER_SIZE);
    // MatchNChar8 ("xyz")
    blob.extend_from_slice(&[HbcRegexOpcode::MatchNChar8 as u8, 3, b'x', b'y', b'z']);
    // Bracket (negate=true, 1 range '0'..'9')
    blob.push(HbcRegexOpcode::Bracket as u8);
    blob.extend_from_slice(&1u32.to_le_bytes());
    blob.push(0x01);
    blob.extend_from_slice(&u32::from(b'0').to_le_bytes());
    blob.extend_from_slice(&u32::from(b'9').to_le_bytes());
    // Lookaround (12 bytes)
    blob.push(HbcRegexOpcode::Lookaround as u8);
    blob.extend_from_slice(&[1, 1, 0]);
    blob.extend_from_slice(&1u16.to_le_bytes());
    blob.extend_from_slice(&2u16.to_le_bytes());
    blob.extend_from_slice(&40u32.to_le_bytes());
    // Goal
    blob.push(HbcRegexOpcode::Goal as u8);

    let parsed = parse_regex_bytecode(0, &blob).unwrap();
    assert_eq!(parsed.insns.len(), 4);
    assert!(matches!(
        &parsed.insns[0].op,
        RegexOp::MatchNChar8 { bytes, icase: false } if bytes == b"xyz"
    ));
    assert!(matches!(
        &parsed.insns[1].op,
        RegexOp::Bracket { negate: true, ranges, .. } if ranges.len() == 1
    ));
}
