//! Round 1 pure Safe Rust regression suite covering:
//! - R1-H1 (#44): multi-row `line_table`, `column_table`, and `local_vars` round-trip on `encode`
//! - D3 (#44): unified 6-byte CESU-8 / MUTF-8 astral encoding across `Builder`, `encode`, `decode`, and `pandasm`
//! - R1-H6 (#44): strict validation of try/catch boundaries, typed catches, duplicate classes, `SourceLang`, and non-zero entity offsets
//! - D4 (#47): `EncodeOptions` and `encode_with_options`
//! - D6 (#48): `Dialect` classification and static `.abc` (`0.1.0.7`) rejection
//! - R3-D2 (#50): offsetless semantic handles disambiguating same-named entities

use erek_abc_file::{
    AccessFlags, Annotation, AnnotationElem, AnnotationValue, Builder, CatchBlock, CatchBlockDef,
    CodeEntity, ColumnEntry, Dialect, EncodeOptions, Error, FileType, LineEntry, LiteralArray,
    LiteralValue, LocalVarInfo, MethodDebugInfo, SourceLang, Type, Version, decode, encode,
    encode_with_options, inspect_summary, pandasm,
};
use erek_abc_isa::{Bytecode, EntityId, Imm};

// ---------------------------------------------------------------------------
// 2. R1-H1 (#44): Multi-row line_table, column_table, and local_vars round-trip
// ---------------------------------------------------------------------------

#[test]
fn r1_h1_debug_line_column_and_local_tables_roundtrip_exact() {
    let mut b = Builder::new();
    b.set_api(12, "beta1");
    let cls = b.add_global_class();
    b.class_set_source_lang(cls, SourceLang::EcmaScript);
    let proto = b.create_proto(Type::Tagged, &[]);

    // 300 1-byte `nop` instructions + `returnundefined` so PC deltas > 255 are exercised.
    let mut insns = vec![Bytecode::Nop; 300];
    insns.push(Bytecode::Returnundefined);
    let (code, _) = erek_abc_isa::encode(&insns).unwrap();
    let m = b.class_add_method(
        cls,
        "func_main_0",
        proto,
        AccessFlags::PUBLIC | AccessFlags::STATIC,
        &code,
        4,
        0,
    );
    b.method_set_source_lang(m, SourceLang::EcmaScript);

    let mut model = decode(&b.finalize().unwrap()).unwrap();
    let sf = model.strings.get_or_intern("app.ts");
    let sc = model.strings.get_or_intern("function main() {}");
    let n_a = model.strings.get_or_intern("a");
    let t_any = model.strings.get_or_intern("any");
    let n_b = model.strings.get_or_intern("b");
    let t_arr = model.strings.get_or_intern("Array");
    let s_arr = model.strings.get_or_intern("LArray<LString;>;");
    let n_reused = model.strings.get_or_intern("a_reused");

    let expected_debug = MethodDebugInfo {
        source_file: Some(sf),
        source_code: Some(sc),
        line_table: vec![
            LineEntry { index: 0, line: 20 },
            LineEntry { index: 1, line: 21 },
            LineEntry { index: 1, line: 25 }, // multiple rows at same PC
            LineEntry { index: 5, line: 12 }, // negative line delta (-13)
            LineEntry {
                index: 280,
                line: 400,
            }, // >255 PC delta + large positive line delta
            LineEntry {
                index: 300,
                line: 401,
            },
        ],
        column_table: vec![
            ColumnEntry {
                index: 0,
                column: 2,
            },
            ColumnEntry {
                index: 5,
                column: 18,
            },
            ColumnEntry {
                index: 280,
                column: 0,
            },
        ],
        local_vars: vec![
            LocalVarInfo {
                name: n_a,
                type_name: t_any,
                type_signature: t_any, // StartLocal (type == sig)
                reg_number: 0,
                start: 0,
                end: 5,
            },
            LocalVarInfo {
                name: n_b,
                type_name: t_arr,
                type_signature: s_arr, // StartLocalExtended (type != sig)
                reg_number: 1,
                start: 1,
                end: 280,
            },
            LocalVarInfo {
                name: n_reused,
                type_name: t_any,
                type_signature: t_any, // reused reg 0 starting at exact end PC 5!
                reg_number: 0,
                start: 5,
                end: 300,
            },
        ],
        params: Vec::new(),
    };

    {
        let cls_mut = model.classes.values_mut().next().unwrap();
        cls_mut.methods[0].debug = Some(expected_debug.clone());
    }

    let encoded = encode(&model).expect("encode multi-row debug info");
    let rt = decode(&encoded).expect("decode re-encoded debug info");
    let got = rt
        .all_methods()
        .next()
        .unwrap()
        .1
        .debug
        .as_ref()
        .expect("debug info preserved");

    assert_eq!(
        got.source_file.and_then(|s| rt.strings.resolve(s)),
        Some("app.ts")
    );
    assert_eq!(
        got.source_code.and_then(|s| rt.strings.resolve(s)),
        Some("function main() {}")
    );
    assert_eq!(got.line_table, expected_debug.line_table);
    assert_eq!(got.column_table, expected_debug.column_table);
    assert_eq!(got.local_vars.len(), 3);
    let resolve_vars = |f: &erek_abc_file::File, vars: &[LocalVarInfo]| -> Vec<_> {
        vars.iter()
            .map(|v| {
                (
                    f.strings.resolve(v.name).unwrap().to_owned(),
                    f.strings.resolve(v.type_name).unwrap().to_owned(),
                    f.strings.resolve(v.type_signature).unwrap().to_owned(),
                    v.reg_number,
                    v.start,
                    v.end,
                )
            })
            .collect()
    };
    assert_eq!(
        resolve_vars(&rt, &got.local_vars),
        resolve_vars(&model, &expected_debug.local_vars)
    );
}

// ---------------------------------------------------------------------------
// 3. D3 (#44): Unified 6-byte CESU-8 / MUTF-8 astral encoding & lone surrogates
// ---------------------------------------------------------------------------

#[test]
fn d3_astral_emoji_cesu8_wire_format_and_roundtrip_across_all_surfaces() {
    const EMOJI: &str = "😀"; // U+1F600 -> CESU-8 [ED A0 BD ED B8 80], UTF-16 len = 2
    const CESU8_EMOJI: [u8; 6] = [0xED, 0xA0, 0xBD, 0xED, 0xB8, 0x80];
    const UTF8_EMOJI: [u8; 4] = [0xF0, 0x9F, 0x98, 0x80];
    const LONE_SURROGATE: [u8; 3] = [0xED, 0xA0, 0x80]; // U+D800

    let mut b = Builder::new();
    b.set_api(12, "beta1");
    let cls_desc = "L😀Cls;";
    let cls = b.add_class(cls_desc);
    b.class_set_source_lang(cls, SourceLang::EcmaScript);
    b.class_add_field(cls, "fld_𐒠", Type::I32, AccessFlags::PUBLIC);

    let str_emoji = b.add_string(EMOJI);
    // 4-byte standard UTF-8 passed to `add_string_mutf8` must normalize to 6-byte CESU-8.
    let str_norm = b
        .add_string_mutf8(&UTF8_EMOJI)
        .expect("normalize 4-byte UTF-8");
    let str_lone = b.add_string_mutf8(&LONE_SURROGATE).expect("lone surrogate");

    let la = b.add_literal_array("la_astral");
    b.literal_array_add_string(la, str_emoji);
    b.literal_array_add_string(la, str_norm);
    b.literal_array_add_string(la, str_lone);

    let (code, offsets) =
        erek_abc_isa::encode(&[Bytecode::LdaStr(EntityId(0)), Bytecode::Returnundefined]).unwrap();
    let proto = b.create_proto(Type::Tagged, &[]);
    let m = b.class_add_method(
        cls,
        "fn_😀",
        proto,
        AccessFlags::PUBLIC | AccessFlags::STATIC,
        &code,
        1,
        0,
    );
    b.method_set_source_lang(m, SourceLang::EcmaScript);
    b.relocate_code_id(m, offsets[0], 0, CodeEntity::String(str_emoji))
        .unwrap();

    let lnp = b.create_lnp();
    let dbg = b.create_debug_info(lnp, 1);
    let sf = b.add_string("src_😀.ts");
    b.lnp_emit_set_file(lnp, dbg, sf);
    b.lnp_emit_end(lnp);
    b.method_set_debug_info(m, dbg);

    let bytes = b.finalize().expect("finalize astral fixture");

    // Wire-format pin: 6-byte CESU-8 (`ED A0 BD ED B8 80`) MUST be present,
    // and 4-byte UTF-8 (`F0 9F 98 80`) MUST NOT appear anywhere in the `.abc`!
    assert!(
        bytes.windows(CESU8_EMOJI.len()).any(|w| w == CESU8_EMOJI),
        "6-byte CESU-8 sequence for U+1F600 must be emitted in .abc"
    );
    assert!(
        !bytes.windows(UTF8_EMOJI.len()).any(|w| w == UTF8_EMOJI),
        "4-byte UTF-8 sequence must never be emitted in MUTF-8 StringItems"
    );

    let decoded = decode(&bytes).expect("decode astral .abc");
    assert!(decoded.class_by_str(cls_desc).is_some());
    assert!(decoded.strings.get(EMOJI).is_some());
    assert_eq!(decoded.strings.lossy_count(), 1);
    assert!(decoded.strings.get_raw_mutf8(&LONE_SURROGATE).is_some());

    let reencoded = encode(&decoded).expect("re-encode astral File");
    assert!(
        reencoded
            .windows(CESU8_EMOJI.len())
            .any(|w| w == CESU8_EMOJI)
    );
    assert!(!reencoded.windows(UTF8_EMOJI.len()).any(|w| w == UTF8_EMOJI));

    // Pandasm text emit -> parse round-trip preserves astral CESU-8 & lone surrogate.
    let pa = pandasm::emit_file(&decoded, "astral.abc");
    let pa_parsed =
        pandasm::parse_file_with_version(&pa, decoded.version).expect("parse astral .pa");
    assert!(pa_parsed.strings.get(EMOJI).is_some());
    assert!(pa_parsed.class_by_str(cls_desc).is_some());
    assert!(pa_parsed.strings.get_raw_mutf8(&LONE_SURROGATE).is_some());
}

// ---------------------------------------------------------------------------
// 4. R1-H6 (#44): Error honesty & strict structural validation
// ---------------------------------------------------------------------------

#[test]
fn r1_h6_mid_instruction_and_oob_try_catch_spans_rejected() {
    // `ldai 0x12345678` is 5 bytes (offsets 0..5), `returnundefined` is 1 byte (offset 5..6).
    let (code, _) =
        erek_abc_isa::encode(&[Bytecode::Ldai(Imm(0x1234_5678)), Bytecode::Returnundefined])
            .unwrap();
    assert_eq!(code.len(), 6);

    // 1. Mid-instruction `start_pc = 2` in binary `.abc` must fail both `decode` and `inspect_summary`.
    let mut b = Builder::new();
    b.set_api(12, "beta1");
    let cls = b.add_global_class();
    b.class_set_source_lang(cls, SourceLang::EcmaScript);
    let code_h = b.create_code(&code, 1, 0);
    b.code_add_try_block(
        code_h,
        2, // mid-instruction!
        3,
        &[CatchBlockDef {
            type_class: None,
            handler_pc: 5,
            code_size: 1,
        }],
    );
    let proto = b.create_proto(Type::Tagged, &[]);
    let m = b.class_add_method(cls, "f", proto, AccessFlags::PUBLIC, &code, 1, 0);
    b.method_set_source_lang(m, SourceLang::EcmaScript);
    b.method_set_code(m, code_h);
    let bad_try_bytes = b.finalize().unwrap();

    assert!(matches!(
        decode(&bad_try_bytes),
        Err(Error::Malformed {
            field: "try_block",
            ..
        })
    ));
    assert!(matches!(
        inspect_summary(&bad_try_bytes, true),
        Err(Error::Malformed {
            field: "try_block",
            ..
        })
    ));

    // 2. Out-of-bounds instruction index on `encode` must fail loudly.
    let mut good_b = Builder::new();
    good_b.set_api(12, "beta1");
    let gcls = good_b.add_global_class();
    good_b.class_set_source_lang(gcls, SourceLang::EcmaScript);
    let gp = good_b.create_proto(Type::Tagged, &[]);
    let gm = good_b.class_add_method(gcls, "f", gp, AccessFlags::PUBLIC, &code, 1, 0);
    good_b.method_set_source_lang(gm, SourceLang::EcmaScript);
    let mut model = decode(&good_b.finalize().unwrap()).unwrap();
    {
        let body = model.classes.values_mut().next().unwrap().methods[0]
            .body
            .as_mut()
            .unwrap();
        body.try_blocks.push(erek_abc_file::TryBlock {
            start: 0,
            len: 99, // past bytecodes.len() == 2
            catches: vec![CatchBlock {
                type_class: None,
                handler: 1,
                len: 1,
            }],
        });
    }
    assert!(matches!(
        encode(&model),
        Err(Error::Malformed {
            field: "try_block",
            ..
        })
    ));

    // Dangling `StringId` in `CatchBlock::type_class` on `encode` must fail loudly instead of becoming catch-all.
    {
        let body = model.classes.values_mut().next().unwrap().methods[0]
            .body
            .as_mut()
            .unwrap();
        body.try_blocks[0] = erek_abc_file::TryBlock {
            start: 0,
            len: 1,
            catches: vec![CatchBlock {
                type_class: Some(erek_abc_file::StringId::new(0xDEAD_BEEF)),
                handler: 1,
                len: 1,
            }],
        };
    }
    assert!(matches!(
        encode(&model),
        Err(Error::Malformed {
            field: "string_id",
            ..
        })
    ));
}

#[test]
fn r1_h6_duplicate_classes_unknown_sourcelang_and_nonzero_offset_miss_rejected() {
    // 1. Duplicate class entries in class index table fail cleanly in `decode` and `inspect_summary`.
    let mut b = Builder::new();
    b.set_api(12, "beta1");
    let c1 = b.add_class("LDupA;");
    b.class_set_source_lang(c1, SourceLang::EcmaScript);
    let c2 = b.add_class("LDupB;");
    b.class_set_source_lang(c2, SourceLang::EcmaScript);
    let mut dup_bytes = b.finalize().unwrap();
    let num_classes = u32::from_le_bytes(dup_bytes[28..32].try_into().unwrap());
    assert_eq!(num_classes, 2);
    let class_idx_off = u32::from_le_bytes(dup_bytes[32..36].try_into().unwrap()) as usize;
    let first_off = [
        dup_bytes[class_idx_off],
        dup_bytes[class_idx_off + 1],
        dup_bytes[class_idx_off + 2],
        dup_bytes[class_idx_off + 3],
    ];
    dup_bytes[class_idx_off + 4..class_idx_off + 8].copy_from_slice(&first_off);
    assert!(matches!(
        decode(&dup_bytes),
        Err(Error::Malformed { field: "class", .. })
    ));
    assert!(matches!(
        inspect_summary(&dup_bytes, false),
        Err(Error::Malformed { field: "class", .. })
    ));

    // 2. Unknown `SourceLang` byte on a class fails with `UnknownSourceLang`.
    let mut b2 = Builder::new();
    b2.set_api(12, "beta1");
    let cls = b2.add_global_class();
    b2.class_set_source_lang(cls, SourceLang::ArkTs);
    let mut lang_bytes = b2.finalize().unwrap();
    let arkts_byte = SourceLang::ArkTs as u8;
    // Class tagged stream carries `[0x02 (SOURCE_LANG), arkts_byte, 0x00 (NOTHING)]`.
    let pos = lang_bytes
        .windows(3)
        .position(|w| w == [0x02, arkts_byte, 0x00])
        .expect("class SOURCE_LANG tag");
    lang_bytes[pos + 1] = 0x77;
    assert_eq!(
        decode(&lang_bytes).unwrap_err(),
        Error::UnknownSourceLang(0x77)
    );
    assert_eq!(
        inspect_summary(&lang_bytes, false).unwrap_err(),
        Error::UnknownSourceLang(0x77)
    );

    // 3. Non-zero stale method offset in annotation or literal array must NOT bind by name (`R1-H6 #7`).
    let mut b3 = Builder::new();
    b3.set_api(12, "beta1");
    let g = b3.add_global_class();
    b3.class_set_source_lang(g, SourceLang::EcmaScript);
    let p = b3.create_proto(Type::Tagged, &[]);
    let m = b3.class_add_method(g, "target", p, AccessFlags::PUBLIC, &[0x65], 1, 0);
    b3.method_set_source_lang(m, SourceLang::EcmaScript);
    let base = decode(&b3.finalize().unwrap()).unwrap();

    let mut bad_lit = base.clone();
    let target_name = bad_lit.strings.get("target").unwrap();
    bad_lit
        .literal_arrays
        .push(LiteralArray::new(vec![LiteralValue::Method(
            erek_abc_file::MethodIdx(0xCAFE),
        )]));
    assert!(matches!(encode(&bad_lit), Err(Error::CodeRelocation(_))));

    let mut bad_ann = base;
    let ann_desc = bad_ann.strings.get_or_intern("LAnn;");
    let elem_name = bad_ann.strings.get_or_intern("fn");
    bad_ann
        .classes
        .values_mut()
        .next()
        .unwrap()
        .annotations
        .compile_time
        .push(Annotation {
            class_descriptor: ann_desc,
            elements: vec![AnnotationElem {
                name: elem_name,
                value: AnnotationValue::Method {
                    name: target_name,
                    method: None,
                    offset: 0xCAFE,
                },
            }],
        });
    assert!(matches!(encode(&bad_ann), Err(Error::CodeRelocation(_))));

    // 4. Composite sendable `FunctionKind` bitmask (`SENDABLE_FUNCTION | FUNCTION` = 0x09,
    // `SENDABLE_FUNCTION | ASYNC_FUNCTION` = 0x0C) decodes and round-trips losslessly, while
    // invalid bitmasks (`0x0F`, `0x10`) fail with `UnknownFunctionKind`.
    let mut b4 = Builder::new();
    b4.set_api(12, "beta1");
    let g4 = b4.add_global_class();
    b4.class_set_source_lang(g4, SourceLang::EcmaScript);
    let p4 = b4.create_proto(Type::Tagged, &[]);
    let m4 = b4.class_add_method(g4, "sendFn", p4, AccessFlags::PUBLIC, &[0x65], 1, 0);
    b4.method_set_source_lang(m4, SourceLang::EcmaScript);
    b4.method_set_function_kind(m4, erek_abc_file::FunctionKind::Function);
    let mut send_bytes = b4.finalize().unwrap();
    let m_off = decode(&send_bytes)
        .unwrap()
        .all_methods()
        .next()
        .unwrap()
        .1
        .offset as usize;
    assert_eq!(&send_bytes[m_off + 8..m_off + 10], &[0x81, 0x02]);
    // Patch `access_flags` to `0x0901` (`(SENDABLE_FUNCTION | FUNCTION) << 8 | PUBLIC`) = ULEB `[0x81, 0x12]`.
    send_bytes[m_off + 9] = 0x12;
    let send_file = decode(&send_bytes).expect("0x09 sendable function decodes");
    assert_eq!(
        send_file.all_methods().next().unwrap().1.function_kind,
        erek_abc_file::FunctionKind::SendableFunction
    );
    assert!(inspect_summary(&send_bytes, false).is_ok());
    let reencoded = encode(&send_file).expect("re-encode 0x09 sendable function");
    let m_off2 = decode(&reencoded)
        .unwrap()
        .all_methods()
        .next()
        .unwrap()
        .1
        .offset as usize;
    assert_eq!(&reencoded[m_off2 + 8..m_off2 + 10], &[0x81, 0x12]);

    // Patch `access_flags` to `0x1001` (kind = `0x10`, invalid) = ULEB `[0x81, 0x20]`.
    send_bytes[m_off + 9] = 0x20;
    assert_eq!(
        decode(&send_bytes).unwrap_err(),
        Error::UnknownFunctionKind(0x10)
    );
}

// ---------------------------------------------------------------------------
// 5. D4 (#47) & D6 (#48): `encode_with_options`, `Dialect`, and static rejection
// ---------------------------------------------------------------------------

#[test]
fn d4_and_d6_encode_options_and_dialect_gating() {
    let mut b = Builder::new();
    b.set_api(12, "beta1");
    let cls = b.add_global_class();
    b.class_set_source_lang(cls, SourceLang::EcmaScript);
    let proto = b.create_proto(Type::Tagged, &[]);
    let m = b.class_add_method(
        cls,
        "func_main_0",
        proto,
        AccessFlags::PUBLIC,
        &[0x65],
        1,
        0,
    );
    b.method_set_source_lang(m, SourceLang::EcmaScript);
    let bytes = b.finalize().unwrap();

    let file = decode(&bytes).unwrap();
    let summary = inspect_summary(&bytes, false).unwrap();
    assert_eq!(file.dialect(), Some(Dialect::DynamicModern));
    assert_eq!(summary.dialect(), Some(Dialect::DynamicModern));
    assert_eq!(
        Dialect::from_header(FileType::Dynamic, Dialect::LEGACY_VERSION),
        Some(Dialect::DynamicLegacy)
    );
    assert_eq!(
        Dialect::from_header(FileType::Static, Version::new(0, 1, 0, 7)),
        Some(Dialect::Static)
    );
    assert_eq!(
        Dialect::from_header(FileType::Invalid, Version::new(12, 0, 2, 0)),
        None
    );

    let verified_bytes =
        encode_with_options(&file, EncodeOptions { verify: true }).expect("verified encode");
    let fast_bytes =
        encode_with_options(&file, EncodeOptions { verify: false }).expect("unverified encode");
    assert_eq!(verified_bytes, fast_bytes);

    // Static container model is rejected on `encode`.
    let mut static_model = file;
    static_model.file_type = FileType::Static;
    static_model.version = Version::new(0, 1, 0, 7);
    assert_eq!(static_model.dialect(), Some(Dialect::Static));
    assert!(matches!(
        encode(&static_model),
        Err(Error::Malformed {
            field: "file_type",
            ..
        })
    ));

    // Static container binary (`0.1.0.7`) reports `FileType::Static` / `Dialect::Static`
    // on metadata-only `inspect_summary(..., false)` (without misrouting static method
    // bodies into dynamic ISA decoding), and is rejected on `inspect_summary(..., true)`,
    // `decode`, and `encode`.
    let mut static_bytes = bytes;
    static_bytes[12..16].copy_from_slice(&[0, 1, 0, 7]);
    assert_eq!(erek_abc_file::file_type(&static_bytes), FileType::Static);
    let static_summary =
        inspect_summary(&static_bytes, false).expect("header/metadata summary on static .abc");
    assert_eq!(static_summary.file_type, FileType::Static);
    assert_eq!(static_summary.dialect(), Some(Dialect::Static));
    assert_eq!(static_summary.methods_with_body, 1);
    assert!(static_summary.verify.is_none());
    assert!(matches!(
        inspect_summary(&static_bytes, true),
        Err(Error::Malformed {
            field: "file_type",
            ..
        })
    ));
    assert!(matches!(
        decode(&static_bytes),
        Err(Error::Malformed {
            field: "file_type",
            ..
        })
    ));
}

// ---------------------------------------------------------------------------
// 6. R3-D2 (#50): Offsetless semantic handles disambiguate same-named entities
// ---------------------------------------------------------------------------

#[test]
fn r3_d2_offsetless_semantic_handles_disambiguate_same_named_entities() {
    use erek_abc_file::{
        Annotations, Class, EntityRef, Field, FieldIdx, FieldValue, File, LiteralArrayIdx, Method,
        MethodBody, MethodHandleType, MethodIdx, ParamAnnotations, ResolvedMethodHandle,
        StringPool,
    };
    use erek_abc_isa::{EntityId, EntityKind, Imm, insn};
    use std::collections::BTreeMap;

    let mut strings = StringPool::default();
    let cls_a_desc = strings.get_or_intern("LA;");
    let cls_b_desc = strings.get_or_intern("LB;");
    let err_desc = strings.get_or_intern("LError;");
    let dup_method_name = strings.get_or_intern("dup");
    let dup_field_name = strings.get_or_intern("val");
    let scope_field_name = strings.get_or_intern(erek_abc_file::SCOPE_NAMES_FIELD);
    let hello_sid = strings.get_or_intern("offsetless_hello");
    let scope_sid = strings.get_or_intern("Scope0");
    let ann_desc = strings.get_or_intern("LAnno;");
    let e_m = strings.get_or_intern("m");
    let e_f = strings.get_or_intern("f");
    let e_mh = strings.get_or_intern("mh");

    let mk_method = |name, body| Method {
        name,
        offset: 0, // Zero synthetic file offsets!
        access_flags: AccessFlags::PUBLIC | AccessFlags::STATIC,
        function_kind: erek_abc_file::FunctionKind::None,
        source_lang: SourceLang::EcmaScript,
        is_external: false,
        return_type: Some(Type::Tagged),
        arg_types: Vec::new(),
        body: Some(body),
        annotations: Annotations::default(),
        param_annotations: ParamAnnotations::default(),
        debug: None,
    };

    // Class LA; (BTreeMap slot 0 -> MethodIdx(0), FieldIdx(0), FieldIdx(1)):
    // calls LB;::dup (MethodIdx(1)), loads "offsetless_hello", creates literal array 0,
    // and catches LError; via `type_class: Some(err_desc)`.
    let mut entities_a = erek_abc_file::MethodEntities::new();
    entities_a.insert((EntityKind::StringId, 0), EntityRef::string(hello_sid));
    entities_a.insert(
        (EntityKind::MethodId, 0),
        EntityRef::Method(MethodIdx(1)), // Specifically targets LB;::dup despite identical name!
    );
    entities_a.insert(
        (EntityKind::LiteralarrayId, 0),
        EntityRef::LiteralArray(LiteralArrayIdx(0)),
    );
    let body_a = MethodBody {
        num_vregs: 1,
        num_args: 0,
        code: erek_abc_file::MethodCode::Decoded(vec![
            insn::LdaStr::new(EntityId(0)),
            insn::Definefunc::new(Imm(0), EntityId(0), Imm(0)),
            insn::Createarraywithbuffer::new(Imm(1), EntityId(0)),
            insn::Returnundefined::new(),
        ]),
        entities: entities_a,
        try_blocks: vec![erek_abc_file::TryBlock {
            start: 0,
            len: 2,
            catches: vec![CatchBlock {
                type_class: Some(err_desc),
                handler: 2,
                len: 2,
            }],
        }],
        ic_size: Some(2),
    };

    // Class LB; (BTreeMap slot 1 -> MethodIdx(1), FieldIdx(2)): distinct body (`ldai 99`).
    let body_b = MethodBody {
        num_vregs: 0,
        num_args: 0,
        code: erek_abc_file::MethodCode::Decoded(vec![
            insn::Ldai::new(Imm(99)),
            insn::Returnundefined::new(),
        ]),
        entities: erek_abc_file::MethodEntities::new(),
        try_blocks: Vec::new(),
        ic_size: None,
    };

    let mut classes = BTreeMap::new();
    classes.insert(
        cls_a_desc,
        Class {
            descriptor: cls_a_desc,
            name: cls_a_desc,
            access_flags: AccessFlags::PUBLIC,
            source_lang: SourceLang::EcmaScript,
            source_file: None,
            is_external: false,
            super_class: None,
            interfaces: Vec::new(),
            methods: vec![mk_method(dup_method_name, body_a)],
            fields: vec![
                Field {
                    name: dup_field_name,
                    offset: 0,
                    field_type: Type::I32,
                    access_flags: AccessFlags::PUBLIC,
                    is_external: false,
                    initial_value: Some(FieldValue::I32(1)),
                    annotations: Annotations::default(),
                },
                Field {
                    name: scope_field_name,
                    offset: 0,
                    field_type: Type::U32,
                    access_flags: AccessFlags::STATIC,
                    is_external: false,
                    initial_value: Some(FieldValue::literal_array_ref(LiteralArrayIdx(1))),
                    annotations: Annotations::default(),
                },
            ],
            annotations: Annotations {
                compile_time: vec![Annotation {
                    class_descriptor: ann_desc,
                    elements: vec![
                        AnnotationElem {
                            name: e_m,
                            value: AnnotationValue::Method {
                                name: dup_method_name,
                                method: Some(MethodIdx(1)), // LB;::dup
                                offset: 0,
                            },
                        },
                        AnnotationElem {
                            name: e_f,
                            value: AnnotationValue::Enum {
                                name: dup_field_name,
                                field: Some(FieldIdx(2)), // LB;::val
                                offset: 0,
                            },
                        },
                        AnnotationElem {
                            name: e_mh,
                            value: AnnotationValue::MethodHandle(ResolvedMethodHandle {
                                handle_type: MethodHandleType::InvokeStatic,
                                entity: dup_method_name,
                                target_method: Some(MethodIdx(1)),
                                target_field: None,
                                entity_offset: 0,
                            }),
                        },
                    ],
                }],
                ..Annotations::default()
            },
        },
    );
    classes.insert(
        cls_b_desc,
        Class {
            descriptor: cls_b_desc,
            name: cls_b_desc,
            access_flags: AccessFlags::PUBLIC,
            source_lang: SourceLang::EcmaScript,
            source_file: None,
            is_external: false,
            super_class: None,
            interfaces: Vec::new(),
            methods: vec![mk_method(dup_method_name, body_b)],
            fields: vec![Field {
                name: dup_field_name,
                offset: 0,
                field_type: Type::I32,
                access_flags: AccessFlags::PUBLIC,
                is_external: false,
                initial_value: Some(FieldValue::I32(2)),
                annotations: Annotations::default(),
            }],
            annotations: Annotations::default(),
        },
    );

    let file = File {
        version: Version::new(12, 0, 2, 0),
        checksum: 0,
        size: 0,
        file_type: FileType::Dynamic,
        strings,
        classes,
        literal_arrays: vec![
            LiteralArray::new(vec![LiteralValue::Method(MethodIdx(1))]), // LB;::dup
            LiteralArray::new(vec![LiteralValue::String(scope_sid)]),
        ],
        literal_array_header_offsets: Vec::new(),
    };

    // 1. Offsetless model emits clean pandasm referencing `B.dup:()` and `Error`.
    let pa = String::from_utf8(erek_abc_file::pandasm::emit_file(&file, "synth.abc")).unwrap();
    assert!(pa.contains("definefunc 0x0, B.dup:(), 0x0"), "{pa}");
    assert!(pa.contains("lda.str \"offsetless_hello\""), "{pa}");
    assert!(pa.contains(".catch Error,"), "{pa}");

    // 2. Offsetless model encodes and decodes with exact disambiguated targets!
    let encoded = encode(&file).expect("encode offsetless File");
    let decoded = decode(&encoded).expect("decode offsetless File");
    let b_dup_off = decoded.class_by_str("LB;").unwrap().methods[0].offset;
    let b_val_off = decoded.class_by_str("LB;").unwrap().fields[0].offset;

    let a_cls = decoded.class_by_str("LA;").unwrap();
    let a_body = a_cls.methods[0].body.as_ref().unwrap();
    let (_, mid) = a_body.bytecodes()[1].entity_operands()[0];
    let EntityRef::Method(resolved_midx) = a_body.entities[&(EntityKind::MethodId, mid.0)] else {
        panic!("expected EntityRef::Method");
    };
    assert_eq!(
        decoded.method_by_idx(resolved_midx).unwrap().2.offset,
        b_dup_off,
        "MethodIdx(1) must bind to LB;::dup, not LA;::dup"
    );
    assert_eq!(
        a_body.try_blocks[0].catches[0]
            .type_class
            .and_then(|s| decoded.strings.resolve(s)),
        Some("LError;")
    );
    let ann_elems = &a_cls.annotations.compile_time[0].elements;
    assert!(matches!(
        ann_elems[0].value,
        AnnotationValue::Method { offset, .. } if offset == b_dup_off
    ));
    assert!(matches!(
        ann_elems[1].value,
        AnnotationValue::Enum { offset, .. } if offset == b_val_off
    ));
}
