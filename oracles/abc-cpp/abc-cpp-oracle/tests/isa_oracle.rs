//! Exhaustive C++17 differential oracle suite for `erek-abc-isa` vs. `erek-abc-isa-sys`
//! (`ADR-25`, `#91`, `#108`).

use std::collections::{BTreeSet, HashMap};
use std::ptr;

use erek_abc::isa::{
    Bytecode, BytecodeFlags, DecodeError, EntityId, ExceptionType, Imm, Label, MIN_PREFIX_OPCODE,
    ModernDecodeFault, Reg, RelocationError, Version, decode, encode, insn, relocate_entity_id,
};
use erek_abc_isa_sys as sys;

#[allow(
    dead_code,
    unused_parens,
    clippy::all,
    clippy::undocumented_unsafe_blocks,
    clippy::allow_attributes_without_reason,
    reason = "pre-generated C FFI differential oracle helper emitted by scripts/vendor-gen.py"
)]
mod oracle {
    include!("generated/oracle_decode.rs");
}

/// Encode `instructions` through the vendored C++ `BytecodeEmitter` FFI oracle.
fn cpp_oracle_encode(instructions: &[Bytecode]) -> Vec<u8> {
    if instructions.is_empty() {
        return Vec::new();
    }

    // SAFETY: stateless allocation in the C++ bridge; null is checked immediately.
    let raw = unsafe { sys::isa_emitter_create() };
    assert!(!raw.is_null(), "isa_emitter_create returned null");

    struct Guard(*mut sys::IsaEmitter);
    impl Drop for Guard {
        fn drop(&mut self) {
            // SAFETY: `self.0` was allocated by `isa_emitter_create` and is uniquely owned.
            unsafe { sys::isa_emitter_destroy(self.0) };
        }
    }
    let _guard = Guard(raw);

    let mut targets: HashMap<u32, u32> = HashMap::new();
    for bc in instructions {
        if let Some(lbl) = bc.jump_label() {
            targets.entry(lbl.0).or_insert_with(|| {
                // SAFETY: `raw` is non-null and exclusively owned.
                unsafe { sys::isa_emitter_create_label(raw) }
            });
        }
    }

    for (i, bc) in instructions.iter().enumerate() {
        if let Some(&cpp_lbl) = targets.get(&(i as u32)) {
            // SAFETY: `raw` is non-null and `cpp_lbl` came from `isa_emitter_create_label`.
            let rc = unsafe { sys::isa_emitter_bind(raw, cpp_lbl) };
            assert_eq!(rc, sys::ISA_EMIT_OK as i32);
        }
        let (opcode, mut args, num_args) = bc.emit_args();
        if let Some(label_idx) = bc.jump_label_arg_index() {
            let target_insn = args[label_idx] as u32;
            args[label_idx] = i64::from(targets[&target_insn]);
        }
        // SAFETY: `raw` is non-null and `args` holds `num_args` elements on the stack.
        let rc = unsafe { sys::isa_emitter_emit(raw, opcode, args.as_ptr(), num_args) };
        assert_eq!(
            rc,
            sys::ISA_EMIT_OK as i32,
            "C++ emitter rejected {bc:?}: rc={rc}"
        );
    }

    let mut buf: *mut u8 = ptr::null_mut();
    let mut len: usize = 0;
    // SAFETY: `raw` is non-null; `buf` and `len` are valid out-pointers.
    let rc = unsafe { sys::isa_emitter_build(raw, &mut buf, &mut len) };
    assert_eq!(rc, sys::ISA_BUILD_OK as i32, "C++ emitter build failed");
    assert!(!buf.is_null());
    // SAFETY: `buf` points to `len` initialized bytes from `isa_emitter_build`.
    let bytes = unsafe { std::slice::from_raw_parts(buf, len) }.to_vec();
    // SAFETY: `buf` was allocated by `isa_emitter_build` and is freed once here.
    unsafe { sys::isa_emitter_free_buf(buf) };
    bytes
}

fn write_opcode_header(op: u16, buf: &mut [u8; 16]) -> Option<usize> {
    let lo = (op & 0xFF) as u8;
    let hi = (op >> 8) as u8;
    if lo >= MIN_PREFIX_OPCODE {
        buf[0] = lo;
        buf[1] = hi;
        Some(2)
    } else if hi == 0 {
        buf[0] = lo;
        Some(1)
    } else {
        None
    }
}

type JumpSpec = (fn(Label) -> Bytecode, Option<&'static str>);

fn all_17_jump_builders() -> [JumpSpec; 17] {
    [
        (insn::Jmp::new, None),
        (insn::Jeqz::new, None),
        (insn::Jnez::new, None),
        (insn::Jstricteqz::new, Some("jnstricteqz")),
        (insn::Jnstricteqz::new, Some("jstricteqz")),
        (insn::Jeqnull::new, Some("jnenull")),
        (insn::Jnenull::new, Some("jeqnull")),
        (insn::Jstricteqnull::new, Some("jnstricteqnull")),
        (insn::Jnstricteqnull::new, Some("jstricteqnull")),
        (insn::Jequndefined::new, Some("jneundefined")),
        (insn::Jneundefined::new, Some("jequndefined")),
        (insn::Jstrictequndefined::new, Some("jnstrictequndefined")),
        (insn::Jnstrictequndefined::new, Some("jstrictequndefined")),
        (|l| insn::Jeq::new(Reg(5), l), Some("jne")),
        (|l| insn::Jne::new(Reg(5), l), Some("jeq")),
        (|l| insn::Jstricteq::new(Reg(5), l), Some("jnstricteq")),
        (|l| insn::Jnstricteq::new(Reg(5), l), Some("jstricteq")),
    ]
}

#[test]
fn min_prefix_opcode_matches_cpp_oracle() {
    // SAFETY: stateless C++ constant query with no preconditions.
    let prefix_min = unsafe { sys::isa_min_prefix_opcode() };
    assert_eq!(prefix_min, MIN_PREFIX_OPCODE);
}

#[test]
fn exhaustive_all_u16_opcodes_match_cpp_oracle() {
    let payload_patterns: [[u8; 16]; 5] = [
        [0x00; 16],
        [0xFF; 16],
        [0x7F; 16],
        [0x80; 16],
        [
            0x12, 0x34, 0x56, 0x78, 0x9A, 0xBC, 0xDE, 0xF0, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66,
            0x77, 0x88,
        ],
    ];
    let test_entity_ids: [u32; 10] = [
        0,
        1,
        0x7F,
        0xFF,
        0x0100,
        0x7FFF,
        0xFFFF,
        0x0001_0000,
        0xDEAD_BEEF,
        u32::MAX,
    ];

    let mut assigned_count = 0usize;
    let mut jump_mnemonics = BTreeSet::new();

    for op_u32 in 0u32..=0xFFFF {
        let op = op_u32 as u16;
        // SAFETY: stateless C++ lookup pre-validated in `isa_bridge.cpp`.
        let cpp_size = unsafe { sys::isa_get_size_by_opcode(op) };

        let mut base_buf = [0u8; 16];
        let Some(hdr_len) = write_opcode_header(op, &mut base_buf) else {
            assert_eq!(
                cpp_size, 0,
                "unrepresentable opcode {op:#06x} cannot have non-zero size"
            );
            continue;
        };

        if cpp_size == 0 {
            assert_eq!(
                Bytecode::decode_modern(&base_buf),
                Err(ModernDecodeFault::InvalidOpcode),
                "unassigned opcode {op:#06x} must report InvalidOpcode"
            );
            assert_eq!(
                decode(&base_buf[..hdr_len]),
                Err(DecodeError::InvalidOpcode(0)),
                "unassigned opcode {op:#06x} must fail decode at offset 0"
            );
            let mut probe = base_buf;
            assert_eq!(
                relocate_entity_id(&mut probe, 0, EntityId(1)),
                Err(RelocationError::InvalidInstruction),
                "unassigned opcode {op:#06x} must fail relocate_entity_id"
            );
            continue;
        }

        assigned_count += 1;
        assert!(cpp_size >= hdr_len && cpp_size <= 16);

        for trunc_len in 1..cpp_size {
            assert_eq!(
                decode(&base_buf[..trunc_len]),
                Err(DecodeError::Truncated(0)),
                "opcode {op:#06x} truncated to {trunc_len}/{cpp_size} bytes"
            );
        }

        for (pat_idx, pat) in payload_patterns.iter().enumerate() {
            let mut buf = *pat;
            let _ = write_opcode_header(op, &mut buf);

            // SAFETY: `buf` has 16 readable bytes >= `cpp_size`.
            let cpp_opcode = unsafe { sys::isa_get_opcode(buf.as_ptr()) };
            assert_eq!(cpp_opcode, op);
            // SAFETY: `buf` has 16 readable bytes >= `cpp_size`.
            let cpp_sz_bytes = unsafe { sys::isa_get_size_from_bytes(buf.as_ptr()) };
            assert_eq!(cpp_sz_bytes, cpp_size);

            // SAFETY: `buf` has >= `cpp_size` readable bytes and `op` is assigned.
            let (cpp_bc, cpp_jmp) = unsafe { oracle::oracle_decode_one(buf.as_ptr(), op) }
                .expect("assigned opcode must decode in C++ oracle");
            let (rs_bc, rs_sz, rs_jmp) = Bytecode::decode_modern(&buf[..cpp_size])
                .expect("assigned opcode must decode in pure Rust");

            assert_eq!(rs_sz, cpp_size, "size mismatch on opcode {op:#06x}");
            assert_eq!(rs_bc, cpp_bc, "Bytecode mismatch on opcode {op:#06x}");
            assert_eq!(rs_jmp, cpp_jmp, "jump offset mismatch on opcode {op:#06x}");

            if rs_bc.is_jump() {
                jump_mnemonics.insert(rs_bc.mnemonic());
            }

            if pat_idx == 0 {
                // SAFETY: all `isa_*_opcode` functions are pure queries over `uint16_t`.
                unsafe {
                    assert_eq!(rs_bc.is_jump(), sys::isa_is_jump_opcode(op) != 0);
                    assert_eq!(rs_bc.can_throw(), sys::isa_can_throw_opcode(op) != 0);
                    assert_eq!(
                        rs_bc.is_terminator(),
                        sys::isa_is_terminator_opcode(op) != 0
                    );
                    assert_eq!(rs_bc.is_range(), sys::isa_is_range_opcode(op) != 0);
                    assert_eq!(
                        rs_bc.is_return_or_throw(),
                        sys::isa_is_return_or_throw_opcode(op) != 0
                    );
                    assert_eq!(rs_bc.is_suspend(), sys::isa_is_suspend_opcode(op) != 0);

                    for bit in 0..32 {
                        let mask = 1u32 << bit;
                        if let Some(flag) = BytecodeFlags::from_bits(mask) {
                            assert_eq!(
                                rs_bc.has_flag(flag),
                                sys::isa_has_flag_opcode(op, mask) != 0,
                                "flag {flag:?} mismatch on opcode {op:#06x} ({})",
                                rs_bc.mnemonic()
                            );
                        }
                        if let Some(ex) = ExceptionType::from_bits(mask) {
                            assert_eq!(
                                rs_bc.is_throw_ex(ex),
                                sys::isa_is_throw_ex_opcode(op, mask) != 0,
                                "exception {ex:?} mismatch on opcode {op:#06x} ({})",
                                rs_bc.mnemonic()
                            );
                        }
                    }
                }

                // SAFETY: `isa_get_format` is pre-validated for all `u16` inputs.
                let fmt = unsafe { sys::isa_get_format(op) };
                for ord in 0u32..4 {
                    // SAFETY: `fmt` was returned by `isa_get_format` for assigned `op`.
                    let cpp_has = unsafe { sys::isa_has_id(fmt, ord as usize) != 0 };
                    if !cpp_has {
                        let mut rs_buf = buf[..cpp_size].to_vec();
                        assert_eq!(
                            relocate_entity_id(&mut rs_buf, ord, EntityId(1)),
                            Err(RelocationError::MissingOperand(ord))
                        );
                        assert_eq!(rs_buf, &buf[..cpp_size]);
                    } else {
                        for &test_id in &test_entity_ids {
                            let mut cpp_buf = buf[..cpp_size].to_vec();
                            let mut rs_buf = buf[..cpp_size].to_vec();
                            // SAFETY: valid instruction slice of length `cpp_size` and valid ID ordinal.
                            unsafe { sys::isa_update_id(cpp_buf.as_mut_ptr(), test_id, ord) };
                            // SAFETY: `cpp_buf` has `cpp_size` valid bytes and valid ID ordinal.
                            let roundtripped =
                                unsafe { sys::isa_get_id(cpp_buf.as_ptr(), ord as usize) };
                            let rs_res = relocate_entity_id(&mut rs_buf, ord, EntityId(test_id));
                            if roundtripped == test_id {
                                assert_eq!(
                                    rs_res,
                                    Ok(()),
                                    "relocate_entity_id rejected fitting id {test_id:#x} on {op:#06x} ord {ord}"
                                );
                                assert_eq!(
                                    rs_buf, cpp_buf,
                                    "relocate_entity_id bytes differ from C++ on {op:#06x} ord {ord}"
                                );
                            } else {
                                assert_eq!(
                                    rs_res,
                                    Err(RelocationError::IdOutOfRange(test_id)),
                                    "relocate_entity_id accepted overflowing id {test_id:#x} on {op:#06x} ord {ord}"
                                );
                                assert_eq!(
                                    rs_buf,
                                    &buf[..cpp_size],
                                    "failed relocation mutated caller slice"
                                );
                            }
                        }
                    }
                }
            }

            if !rs_bc.is_jump() {
                let full_dec = decode(&buf[..cpp_size]).unwrap();
                assert_eq!(full_dec, vec![(cpp_bc, 0)]);

                let (rs_enc, rs_offs) = encode(&[rs_bc]).unwrap();
                let cpp_enc = cpp_oracle_encode(&[rs_bc]);
                assert_eq!(rs_offs, vec![0]);
                assert_eq!(
                    rs_enc, cpp_enc,
                    "pure-Rust encode != C++ emitter for {rs_bc:?} (from opcode {op:#06x})"
                );
            }
        }
    }

    assert_eq!(
        assigned_count, 332,
        "expected 332 concrete assigned opcodes in 24.0.0.0"
    );
    assert_eq!(
        jump_mnemonics.len(),
        17,
        "expected exactly 17 jump mnemonics in isa.yaml: {jump_mnemonics:?}"
    );
}

#[test]
fn encode_boundary_operands_and_jumps_match_cpp_byte_for_byte() {
    let reg_edges: [u16; 9] = [0, 1, 7, 8, 15, 16, 127, 128, 255];
    let reg16_edges: [u16; 13] = [0, 1, 7, 8, 15, 16, 127, 128, 255, 256, 32767, 32768, 65535];
    let u8_edges: [i64; 9] = [0, 1, 7, 8, 15, 16, 127, 128, 255];
    let u16_edges: [i64; 13] = [0, 1, 7, 8, 15, 16, 127, 128, 255, 256, 32767, 32768, 65535];
    let i32_edges: [i64; 21] = [
        i64::from(i32::MIN),
        -32769,
        -32768,
        -129,
        -128,
        -9,
        -8,
        -1,
        0,
        1,
        7,
        8,
        15,
        16,
        127,
        128,
        255,
        256,
        32767,
        32768,
        i64::from(i32::MAX),
    ];
    let f64_specials: [i64; 7] = [
        0.0_f64.to_bits() as i64,
        (-0.0_f64).to_bits() as i64,
        1.5_f64.to_bits() as i64,
        f64::INFINITY.to_bits() as i64,
        f64::NEG_INFINITY.to_bits() as i64,
        0x7ff8_0000_0000_0001_u64 as i64,
        0x7ff0_0000_0000_0001_u64 as i64,
    ];

    let mut non_jump_batch: Vec<Bytecode> = Vec::new();
    for &r1 in &reg16_edges {
        for &r2 in &[0u16, 15, 16, 255, 256, 65535] {
            non_jump_batch.push(insn::Mov::new(Reg(r1), Reg(r2)));
        }
    }
    for &r in &reg_edges {
        non_jump_batch.push(insn::Lda::new(Reg(r)));
        non_jump_batch.push(insn::Sta::new(Reg(r)));
    }
    for &imm in &i32_edges {
        non_jump_batch.push(insn::Ldai::new(Imm(imm)));
    }
    for &bits in &f64_specials {
        non_jump_batch.push(insn::Fldai::new(Imm(bits)));
    }
    for &a in &u8_edges {
        for &b in &[0i64, 7, 8, 15, 16, 255] {
            non_jump_batch.push(insn::Ldlexvar::new(Imm(a), Imm(b)));
            non_jump_batch.push(insn::Stlexvar::new(Imm(a), Imm(b)));
        }
    }
    for &u in &u16_edges {
        non_jump_batch.push(insn::WideLdlexvar::new(Imm(u), Imm(65535 - u)));
        non_jump_batch.push(insn::Ldobjbyindex::new(Imm(0), Imm(u)));
        non_jump_batch.push(insn::LdaStr::new(EntityId(u as u32)));
    }
    for &r in &reg_edges {
        non_jump_batch.push(insn::Add2::new(Imm(r as i64), Reg(r)));
        non_jump_batch.push(insn::Callthisrange::new(Imm(0), Imm(3), Reg(r)));
        non_jump_batch.push(insn::CallruntimeDefinesendableclass::new(
            Imm(0),
            EntityId(1024),
            EntityId(2048),
            Imm(4),
            Reg(r),
        ));
    }

    let (rs_bytes, rs_offsets) = encode(&non_jump_batch).unwrap();
    let cpp_bytes = cpp_oracle_encode(&non_jump_batch);
    assert_eq!(rs_offsets.len(), non_jump_batch.len());
    assert_eq!(rs_bytes, cpp_bytes, "non-jump boundary batch differs");

    for filler in [0usize, 10, 80, 250, 4000] {
        for (idx, (mk, _)) in all_17_jump_builders().into_iter().enumerate() {
            let mut fwd = Vec::with_capacity(filler + 2);
            fwd.push(mk(Label((filler + 1) as u32)));
            fwd.resize(filler + 1, insn::Ldundefined::new());
            fwd.push(insn::Returnundefined::new());
            let (rs_fwd, _) = encode(&fwd).unwrap();
            let cpp_fwd = cpp_oracle_encode(&fwd);
            assert_eq!(
                rs_fwd, cpp_fwd,
                "forward jump mnemonic #{idx} filler={filler} differs from C++"
            );

            let mut bwd = Vec::with_capacity(filler + 3);
            bwd.push(insn::Nop::new());
            bwd.resize(filler + 1, insn::Ldundefined::new());
            bwd.push(mk(Label(0)));
            bwd.push(insn::Returnundefined::new());
            let (rs_bwd, _) = encode(&bwd).unwrap();
            let cpp_bwd = cpp_oracle_encode(&bwd);
            assert_eq!(
                rs_bwd, cpp_bwd,
                "backward jump mnemonic #{idx} filler={filler} differs from C++"
            );
        }
    }

    let far_filler = 40_000usize;
    for mk in [
        insn::Jmp::new as fn(Label) -> Bytecode,
        insn::Jeqz::new,
        insn::Jnez::new,
    ] {
        let mut prog = Vec::with_capacity(far_filler + 2);
        prog.push(mk(Label((far_filler + 1) as u32)));
        prog.resize(far_filler + 1, insn::Ldundefined::new());
        prog.push(insn::Returnundefined::new());
        let (rs_far, _) = encode(&prog).unwrap();
        let cpp_far = cpp_oracle_encode(&prog);
        assert_eq!(rs_far, cpp_far, "native imm32 far jump differs from C++");
    }
}

#[test]
fn pure_rust_version_matches_cpp_oracle_exhaustively() {
    // SAFETY: valid 4-byte stack buffers passed to stateless C99 version queries.
    unsafe {
        let mut cpp_cur = [0u8; 4];
        sys::isa_get_version(cpp_cur.as_mut_ptr());
        assert_eq!(*Version::current().as_bytes(), cpp_cur);

        let mut cpp_min = [0u8; 4];
        sys::isa_get_min_version(cpp_min.as_mut_ptr());
        assert_eq!(*Version::min_supported().as_bytes(), cpp_min);

        let count = sys::isa_incompatible_version_count();
        let rs_incompat = Version::incompatible_versions();
        assert_eq!(rs_incompat.len(), count);
        for (i, v) in rs_incompat.iter().enumerate() {
            let mut cpp_v = [0u8; 4];
            sys::isa_incompatible_version_at(i, cpp_v.as_mut_ptr());
            assert_eq!(*v.as_bytes(), cpp_v);
            assert!(v.is_blocked());
            assert_eq!(sys::isa_is_version_incompatible(cpp_v.as_ptr()), 1);
        }

        for api in 0u8..=255 {
            let mut cpp_out = [0u8; 4];
            let rc = sys::isa_get_version_by_api(api, cpp_out.as_mut_ptr());
            let rs_api = Version::for_api(api);
            if rc == 0 {
                assert_eq!(rs_api, Some(Version::from(cpp_out)), "api={api}");
            } else {
                assert_eq!(rs_api, None, "api={api}");
            }

            for (sub_str, sub_c) in [
                ("", c""),
                ("beta1", c"beta1"),
                ("beta2", c"beta2"),
                ("beta3", c"beta3"),
                ("rc1", c"rc1"),
            ] {
                let mut cpp_sub = [0u8; 4];
                let sub_rc =
                    sys::isa_get_version_by_api_sub(api, sub_c.as_ptr(), cpp_sub.as_mut_ptr());
                assert_eq!(sub_rc, 0);
                assert_eq!(
                    Version::for_api_sub(api, sub_str),
                    Some(Version::from(cpp_sub)),
                    "api={api} sub={sub_str}"
                );
            }
            assert_eq!(Version::for_api_sub(api, "bad\0sub"), None);
        }

        for probe in [
            [0, 0, 0, 1],
            [0, 0, 0, 2],
            [9, 0, 0, 0],
            [11, 0, 0, 0],
            [11, 0, 1, 0],
            [11, 0, 2, 0],
            [12, 0, 6, 0],
            [24, 0, 0, 0],
            [24, 0, 0, 1],
            [255, 255, 255, 255],
        ] {
            let v = Version::from(probe);
            assert_eq!(
                v.is_in_supported_range(),
                sys::isa_is_version_compatible(probe.as_ptr()) != 0,
                "probe={probe:?}"
            );
            assert_eq!(
                v.is_blocked(),
                sys::isa_is_version_incompatible(probe.as_ptr()) != 0,
                "probe={probe:?}"
            );
        }
    }
}
