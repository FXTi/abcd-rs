//! Strict error honesty, OOM-safe bounds checking, and `DecodeMode::Forensic` recovery tests.

use erek_hbc_file::{
    BytecodeFileHeader, BytecodeOptions, DEFAULT_MIN_DECODE_BUDGET, DecodeDiagnostic,
    DecodeOptions, Error, FOOTER_SIZE, FunctionSpec, HBC_DELTA_MAGIC, HBC_MAGIC, HEADER_SIZE,
    HbcBuilder, HbcFile, HbcOp, HbcVersion, IsaError, MAX_SLD_DUMP_ITEMS, Reg,
    SmallStringTableEntry, StringKind, StringKindEntry, decode_entire_sld_buffer, decode_sld_slice,
    disassemble_hbc, disassemble_hbc_to_writer, sha1,
};

fn build_minimal_v96() -> Vec<u8> {
    let mut b = HbcBuilder::new(HbcVersion::V96);
    let g = b.add_string("global");
    let k = b.add_identifier("prop");
    b.add_function(FunctionSpec::new(
        g,
        1,
        2,
        vec![
            HbcOp::GetGlobalObject { dst: Reg(0) },
            HbcOp::GetById {
                dst: Reg(1),
                obj: Reg(0),
                cache_idx: 1,
                name_id: k,
            },
            HbcOp::Ret { value: Reg(1) },
        ],
    ));
    b.build().unwrap()
}

fn resign_footer(buf: &mut [u8]) {
    let file_len = u32::from_le_bytes([buf[32], buf[33], buf[34], buf[35]]) as usize;
    let body_end = file_len - FOOTER_SIZE;
    let digest = sha1(&buf[..body_end]);
    buf[body_end..file_len].copy_from_slice(&digest);
}

#[test]
fn rejects_truncated_invalid_magic_delta_and_unknown_versions() {
    assert!(matches!(
        HbcFile::decode(&[0u8; 64]),
        Err(Error::TruncatedHeader {
            actual: 64,
            expected: 128
        })
    ));

    let mut bad_magic = [0u8; 160];
    bad_magic[0..8].copy_from_slice(&0xDEAD_BEEF_CAFE_BABEu64.to_le_bytes());
    assert!(matches!(
        HbcFile::decode(&bad_magic),
        Err(Error::InvalidMagic {
            actual: 0xDEAD_BEEF_CAFE_BABE
        })
    ));

    let mut delta = [0u8; 160];
    delta[0..8].copy_from_slice(&HBC_DELTA_MAGIC.to_le_bytes());
    delta[8..12].copy_from_slice(&96u32.to_le_bytes());
    assert!(matches!(
        HbcFile::decode(&delta),
        Err(Error::DeltaFormUnsupported { version: 96 })
    ));

    let mut bad_ver = [0u8; 160];
    bad_ver[0..8].copy_from_slice(&HBC_MAGIC.to_le_bytes());
    bad_ver[8..12].copy_from_slice(&97u32.to_le_bytes());
    assert!(matches!(
        HbcFile::decode(&bad_ver),
        Err(Error::UnsupportedVersion(97))
    ));
}

#[test]
fn rejects_huge_header_counts_without_allocating_oom() {
    let mut crafted = vec![0u8; 200];
    crafted[0..8].copy_from_slice(&HBC_MAGIC.to_le_bytes());
    crafted[8..12].copy_from_slice(&96u32.to_le_bytes());
    crafted[32..36].copy_from_slice(&200u32.to_le_bytes());
    // Set functionCount = u32::MAX on a 200-byte container!
    crafted[40..44].copy_from_slice(&u32::MAX.to_le_bytes());
    resign_footer(&mut crafted);

    let err = HbcFile::decode(&crafted).unwrap_err();
    assert!(matches!(
        err,
        Error::SectionOutOfBounds {
            section: "functionHeaders",
            ..
        }
    ));
}

#[test]
fn footer_mismatch_strict_error_vs_forensic_diagnostic() {
    let mut bytes = build_minimal_v96();
    let last = bytes.len() - 1;
    bytes[last] ^= 0x55;

    assert!(matches!(
        HbcFile::decode(&bytes),
        Err(Error::FooterHashMismatch { .. })
    ));

    let forensic = HbcFile::decode_with_options(&bytes, DecodeOptions::forensic()).unwrap();
    assert_eq!(forensic.functions.len(), 1);
    assert!(
        forensic
            .diagnostics
            .iter()
            .any(|d| matches!(d, DecodeDiagnostic::FooterHashMismatch { .. }))
    );
}

#[test]
fn corrupt_identifier_hash_and_broken_branch_recover_in_forensic_mode() {
    let mut bytes = build_minimal_v96();
    // Corrupt identifierHashes[0]:
    // Header (128B) + 1 SmallFuncHeader (16B) + 2 StringKinds (8B) = offset 152.
    bytes[152] ^= 0xFF;
    resign_footer(&mut bytes);

    assert!(matches!(
        HbcFile::decode(&bytes),
        Err(Error::IdentifierHashMismatch { .. })
    ));
    let f1 = HbcFile::decode_with_options(&bytes, DecodeOptions::forensic()).unwrap();
    assert!(
        f1.diagnostics
            .iter()
            .any(|d| matches!(d, DecodeDiagnostic::IdentifierHashMismatch { .. }))
    );

    // Build a container whose branch jumps into the middle of an instruction, then patch bytecode + SHA-1.
    let mut b = HbcBuilder::new(HbcVersion::V96);
    let g = b.add_string("global");
    b.add_function(FunctionSpec::new(
        g,
        1,
        2,
        vec![
            HbcOp::Jmp {
                target: Label0::z(),
            },
            HbcOp::LoadConstInt {
                dst: Reg(0),
                value: 1000,
            },
            HbcOp::Ret { value: Reg(0) },
        ],
    ));
    let mut bad_jmp = b.build().unwrap();
    let decoded_ok = HbcFile::decode(&bad_jmp).unwrap();
    let bc_off = decoded_ok.functions[0].offset as usize;
    // Patch `Jmp` (`[opcode, disp8]`) displacement to `+3` (lands inside 6-byte `LoadConstInt`!).
    bad_jmp[bc_off + 1] = 3;
    resign_footer(&mut bad_jmp);

    assert!(matches!(
        HbcFile::decode(&bad_jmp),
        Err(Error::InstructionDecode { func_id: 0, .. })
    ));

    let forensic = HbcFile::decode_with_options(&bad_jmp, DecodeOptions::forensic()).unwrap();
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
        3
    );
    let dis = disassemble_hbc(&forensic);
    assert!(dis.contains("Jmp"));
    assert!(dis.contains("LoadConstInt"));
}

struct Label0;
impl Label0 {
    const fn z() -> erek_hbc_file::Label {
        erek_hbc_file::Label(0)
    }
}

#[test]
fn header_roundtrip_v84_and_v96_wire_sizes() {
    for &ver in &[
        HbcVersion::V84,
        HbcVersion::V85,
        HbcVersion::V89,
        HbcVersion::V96,
    ] {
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
        let raw = b.build().unwrap();
        assert!(raw.len() >= HEADER_SIZE + FOOTER_SIZE);
        let file = HbcFile::decode(&raw).unwrap();
        assert_eq!(file.header.to_bytes(), raw[..HEADER_SIZE]);
    }
}

#[test]
fn rejects_string_aliasing_amplification_bomb_under_strict_and_forensic() {
    // Craft a ~49 KiB `.hbc` where 4,096 `SmallStringTableEntry` records all alias the same
    // 32 KiB `overflowStringTable[0]` entry (`4096 * 32 KiB * 3 = 384 MiB` amplification on a
    // `< 64 KiB` input whose default budget is `DEFAULT_MIN_DECODE_BUDGET = 32 MiB`).
    let string_count = 4_096u32;
    let shared_len = 32_768u32;

    let mut body = vec![0u8; HEADER_SIZE];
    // stringKinds (1 entry covering all 4,096 strings)
    body.extend_from_slice(
        &StringKindEntry {
            kind: StringKind::String,
            count: string_count,
        }
        .to_u32()
        .to_le_bytes(),
    );
    // smallStringTable (4,096 entries all pointing at overflow index 0)
    let aliased_small = SmallStringTableEntry {
        is_utf16: false,
        offset: 0,
        length: SmallStringTableEntry::INVALID_LENGTH,
    }
    .to_u32()
    .to_le_bytes();
    for _ in 0..string_count {
        body.extend_from_slice(&aliased_small);
    }
    // overflowStringTable (1 entry: offset=0, length=32_768)
    body.extend_from_slice(&0u32.to_le_bytes());
    body.extend_from_slice(&shared_len.to_le_bytes());
    // stringStorage (32 KiB of 'A')
    body.resize(body.len() + shared_len as usize, b'A');

    let file_length = (body.len() + FOOTER_SIZE) as u32;
    let hdr = BytecodeFileHeader {
        version: HbcVersion::V96,
        source_hash: [0; 20],
        file_length,
        global_code_index: 0,
        function_count: 0,
        string_kind_count: 1,
        identifier_count: 0,
        string_count,
        overflow_string_count: 1,
        string_storage_size: shared_len,
        bigint_count: 0,
        bigint_storage_size: 0,
        regexp_count: 0,
        regexp_storage_size: 0,
        array_buffer_size: 0,
        obj_key_buffer_size: 0,
        obj_value_buffer_size: 0,
        literal_value_buffer_size: 0,
        obj_shape_table_count: 0,
        num_string_switch_imms: 0,
        segment_id: 0,
        cjs_module_count: 0,
        function_source_count: 0,
        debug_info_offset: 0,
        options: BytecodeOptions::default(),
        v98_variant: None,
    };
    body[..HEADER_SIZE].copy_from_slice(&hdr.to_bytes());
    body.extend_from_slice(&[0u8; FOOTER_SIZE]);
    resign_footer(&mut body);
    assert!(body.len() < 64 * 1024);

    let strict_err = HbcFile::decode(&body).unwrap_err();
    assert!(matches!(
        strict_err,
        Error::DecodeBudgetExceeded {
            limit: DEFAULT_MIN_DECODE_BUDGET,
            ..
        }
    ));

    let forensic_err = HbcFile::decode_with_options(&body, DecodeOptions::forensic()).unwrap_err();
    assert!(matches!(
        forensic_err,
        Error::DecodeBudgetExceeded {
            limit: DEFAULT_MIN_DECODE_BUDGET,
            ..
        }
    ));

    // Also verify explicit custom `max_decoded_bytes` override on a normal container.
    let valid = build_minimal_v96();
    assert!(matches!(
        HbcFile::decode_with_options(&valid, DecodeOptions::strict().with_max_decoded_bytes(64)),
        Err(Error::DecodeBudgetExceeded { limit: 64, .. })
    ));
    assert!(
        HbcFile::decode_with_options(
            &valid,
            DecodeOptions::strict().with_max_decoded_bytes(1024 * 1024),
        )
        .is_ok()
    );
}

#[test]
fn surfaces_switch_budget_exceeded_from_isa_decoder() {
    // Craft a single function whose bytecode has 30 `SwitchImm` instructions each spanning
    // `[0..=10_000]` (`30 * 10_001 = 300_030 > MAX_FUNC_SWITCH_CASES = 262_144`), all sharing
    // the same 40 KiB jump table via relative `table_offset`s.
    let mut b = HbcBuilder::new(HbcVersion::V96);
    let g = b.add_string("global");
    b.add_function(FunctionSpec::new(
        g,
        1,
        2,
        vec![
            HbcOp::SwitchImm {
                val: Reg(0),
                table_offset: 0,
                default_target: Label0::z(),
                min: 0,
                max: 0,
                cases: vec![(0, Label0::z())],
            },
            HbcOp::Ret { value: Reg(0) },
        ],
    ));
    let base = b.build().unwrap();
    let base_dec = HbcFile::decode(&base).unwrap();
    let orig_fn_off = base_dec.functions[0].offset as usize;
    let sw_opcode = base_dec.functions[0].instructions[0].raw_opcode;
    let sw_len = base_dec.functions[0].instructions[0].byte_len as usize;
    assert_eq!(sw_len, 18);
    let ret_bytes = &base_dec.functions[0].bytecode[sw_len..];

    let num_switches = 30usize;
    let mut code = Vec::with_capacity(num_switches * sw_len + ret_bytes.len());
    let table_start = (num_switches * sw_len + ret_bytes.len() + 3) & !3usize;
    for i in 0..num_switches {
        let pc = i * sw_len;
        let rel_table = (table_start - pc) as u32;
        code.push(sw_opcode);
        code.push(0x00); // r0
        code.extend_from_slice(&rel_table.to_le_bytes());
        code.extend_from_slice(&0i32.to_le_bytes()); // default -> pc + 0 (valid boundary)
        code.extend_from_slice(&0u32.to_le_bytes()); // min = 0
        code.extend_from_slice(&10_000u32.to_le_bytes()); // max = 10_000 (10,001 cases)
    }
    code.extend_from_slice(ret_bytes);
    let bc_size = code.len() as u32;
    code.resize(table_start + 10_001 * 4, 0u8); // rel = 0 -> target = pc + 0 (valid boundary!)

    let mut crafted = base[..orig_fn_off].to_vec();
    crafted.extend_from_slice(&code);
    let info_off = (crafted.len() + 3) & !3usize;
    crafted.resize(info_off, 0u8);
    let file_len = (crafted.len() + FOOTER_SIZE) as u32;
    crafted.extend_from_slice(&[0u8; FOOTER_SIZE]);

    // Patch header (`file_length` at 32..36, `debug_info_offset = 0` at 104..108) and SmallFuncHeader at 128..144.
    crafted[32..36].copy_from_slice(&file_len.to_le_bytes());
    crafted[104..108].copy_from_slice(&0u32.to_le_bytes());
    let w0 = (orig_fn_off as u32) | (1u32 << 25);
    let w1 = bc_size;
    let w2 = (info_off as u32) | (2u32 << 25);
    crafted[128..132].copy_from_slice(&w0.to_le_bytes());
    crafted[132..136].copy_from_slice(&w1.to_le_bytes());
    crafted[136..140].copy_from_slice(&w2.to_le_bytes());
    crafted[143] = 0x02; // ProhibitNone, no debug/eh/overflow
    resign_footer(&mut crafted);

    let err = HbcFile::decode(&crafted).unwrap_err();
    assert!(matches!(
        err,
        Error::InstructionDecode {
            func_id: 0,
            source: IsaError::SwitchBudgetExceeded { .. },
        }
    ));
}

#[test]
fn streaming_hasm_bounds_sld_zero_width_rle_amplification() {
    // Craft a container with:
    // - `arrayBuffer`: 500 repetitions of `8F FF` (`Null` x `4095` = `2,047,500` items in `1,000` bytes!)
    // - `objValueBuffer`: `9F FF` (`true` x `4095`) + `AF FF` (`false` x `4095`) (`4` bytes!)
    let mut array_buf = Vec::with_capacity(1000);
    for _ in 0..500 {
        array_buf.extend_from_slice(&[0x8F, 0xFF]);
    }
    let obj_val_buf = [0x9F, 0xFF, 0xAF, 0xFF];

    let mut body = vec![0u8; HEADER_SIZE];
    body.extend_from_slice(&array_buf);
    body.extend_from_slice(&obj_val_buf);
    let file_length = (body.len() + FOOTER_SIZE) as u32;
    let hdr = BytecodeFileHeader {
        version: HbcVersion::V96,
        source_hash: [0; 20],
        file_length,
        global_code_index: 0,
        function_count: 0,
        string_kind_count: 0,
        identifier_count: 0,
        string_count: 0,
        overflow_string_count: 0,
        string_storage_size: 0,
        bigint_count: 0,
        bigint_storage_size: 0,
        regexp_count: 0,
        regexp_storage_size: 0,
        array_buffer_size: array_buf.len() as u32,
        obj_key_buffer_size: 0,
        obj_value_buffer_size: obj_val_buf.len() as u32,
        literal_value_buffer_size: 0,
        obj_shape_table_count: 0,
        num_string_switch_imms: 0,
        segment_id: 0,
        cjs_module_count: 0,
        function_source_count: 0,
        debug_info_offset: 0,
        options: BytecodeOptions::default(),
        v98_variant: None,
    };
    body[..HEADER_SIZE].copy_from_slice(&hdr.to_bytes());
    body.extend_from_slice(&[0u8; FOOTER_SIZE]);
    resign_footer(&mut body);

    let file = HbcFile::decode(&body).unwrap();

    // `decode_entire_sld_buffer` and `decode_sld_slice` reject unbounded expansion (> MAX_SLD_DUMP_ITEMS).
    assert!(matches!(
        decode_entire_sld_buffer(&file.array_buffer, "array", 0),
        Err(Error::DecodeBudgetExceeded {
            limit: MAX_SLD_DUMP_ITEMS,
            ..
        })
    ));
    assert!(matches!(
        decode_sld_slice(&file.array_buffer, 0, MAX_SLD_DUMP_ITEMS + 1, "array", 0),
        Err(Error::DecodeBudgetExceeded {
            limit: MAX_SLD_DUMP_ITEMS,
            ..
        })
    ));

    // `disassemble_hbc_to_writer` streams compact RLE lines + truncation marker in < 8 KiB!
    let mut streamed = Vec::new();
    disassemble_hbc_to_writer(&file, &mut streamed).unwrap();
    assert!(streamed.len() < 8 * 1024, "got {} bytes", streamed.len());
    let text = String::from_utf8(streamed).unwrap();
    assert!(text.contains("[Null x 4095]"));
    assert!(text.contains("... (truncated)"));
    assert!(text.contains("[true x 4095]"));
    assert!(text.contains("[false x 4095]"));
    assert_eq!(text, disassemble_hbc(&file));
}

#[test]
fn overflow_small_func_header_uses_full_25bit_small_off_or_composition() {
    // Verify `(small_info << 16) | small_off` matches upstream `SmallFuncHeader::getLargeHeaderOffset()`
    // when bits 16..25 of `small_off` carry non-zero bits (rather than masking `small_off & 0xFFFF`).
    let mut raw = build_minimal_v96();
    // Patch SmallFuncHeader[0] (`raw[128..144]`): set `overflowed` (`bit 5` of byte 143),
    // `small_info = 0`, and `small_off = 0x0001_0000` (`65536`, past `body_end`).
    raw[128..132].copy_from_slice(&0x0001_0000u32.to_le_bytes());
    raw[136..140].copy_from_slice(&0u32.to_le_bytes());
    raw[143] |= 1 << 5;
    resign_footer(&mut raw);

    let err = HbcFile::decode(&raw).unwrap_err();
    assert!(matches!(
        err,
        Error::FunctionHeaderOutOfBounds {
            func_id: 0,
            large_offset: 0x0001_0000,
            ..
        }
    ));
}
