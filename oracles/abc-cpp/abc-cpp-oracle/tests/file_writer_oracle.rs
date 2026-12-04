//! Differential oracle test suite for the 100% Pure Safe Rust `.abc` container
//! writer (`erek_abc_file::Builder` & `erek_abc_file::encode_with_options`) vs.
//! the `[dev-dependencies]` C++ `erek_abc_file_sys` (`AbcBuilder` / `ItemContainer`).
//!
//! Asserts **byte-for-byte binary equality** (`rust_bytes == cpp_bytes`) across
//! classes, foreign items, field initial values, method sorting/overloads,
//! code/try-catch staging, instruction entity relocation, all annotation scalar
//! & array & entity tags, dual-bucket parameter annotations, method handles,
//! DWARF/LNP debug streams, untagged ES module records & phase tables,
//! deduplication passes, double-`finalize()` idempotency, multi-`IndexHeader`
//! region splitting (`> 65,534` entries), and versions `9.0.0.0`..`24.0.0.0`.

use std::ffi::{CString, c_char};
use std::sync::Mutex;

use erek_abc_file::{
    AccessFlags, AnnotationElemDef, AnnotationElemDefEx, AnnotationElemValue, Builder,
    CatchBlockDef, CodeEntity, EncodeOptions, FunctionKind, MethodHandleType, ModuleRecordDef,
    SourceLang, StringId, Type, Version, decode, encode_with_options, validate_checksum,
};
use erek_abc_file_sys as sys;
use erek_abc_isa::{Bytecode, EntityId, Imm, Reg};

/// Upstream C++ `ItemContainer` mutates process-global static `api_` / `sub_api_`
/// state (`ItemContainer::SetApi` / `SetSubApi`). Serialize C++ oracle builder
/// invocations across parallel `cargo test` threads while Pure-Rust `Builder`
/// runs lock-free.
static CPP_ORACLE_LOCK: Mutex<()> = Mutex::new(());

unsafe extern "C" fn ffi_relocate_code_id(
    code: *mut u8,
    code_size: usize,
    byte_offset: u32,
    operand: u32,
    new_id: u32,
) -> std::ffi::c_int {
    let start = byte_offset as usize;
    if code.is_null() || start >= code_size {
        return 0;
    }
    // SAFETY: `abc_builder_finalize_with_code_ids` passes a valid mutable code
    // buffer of `code_size` bytes and `start < code_size`.
    let bytes = unsafe { std::slice::from_raw_parts_mut(code, code_size) };
    i32::from(
        erek_abc_isa::relocate_entity_id(&mut bytes[start..], operand, EntityId(new_id)).is_ok(),
    )
}

fn cstr(s: &str) -> CString {
    CString::new(s).expect("valid CString without interior NUL")
}

/// Encode `&str` to CESU-8 / MUTF-8 `CString` for C++ `abc_builder_*` entry
/// points (which expect pre-encoded MUTF-8 bytes, matching `ItemContainer`).
fn cstr_mutf8(s: &str) -> CString {
    let mut out = Vec::with_capacity(s.len());
    for ch in s.chars() {
        let cp = ch as u32;
        if cp == 0 {
            out.extend_from_slice(&[0xC0, 0x80]);
        } else if cp <= 0x7F {
            out.push(cp as u8);
        } else if cp <= 0x7FF {
            out.push((0xC0 | (cp >> 6)) as u8);
            out.push((0x80 | (cp & 0x3F)) as u8);
        } else if cp <= 0xFFFF {
            out.push((0xE0 | (cp >> 12)) as u8);
            out.push((0x80 | ((cp >> 6) & 0x3F)) as u8);
            out.push((0x80 | (cp & 0x3F)) as u8);
        } else {
            let u = cp - 0x1_0000;
            let hi = 0xD800 + (u >> 10);
            let lo = 0xDC00 + (u & 0x3FF);
            for unit in [hi, lo] {
                out.push((0xE0 | (unit >> 12)) as u8);
                out.push((0x80 | ((unit >> 6) & 0x3F)) as u8);
                out.push((0x80 | (unit & 0x3F)) as u8);
            }
        }
    }
    CString::new(out).expect("MUTF-8 never contains 0x00")
}

fn ref_ty() -> Type {
    Type::Reference(StringId::new(0))
}

#[derive(Clone, Copy)]
enum VerifyLevel {
    HeaderOnly,
    DecodeOnly,
    DecodeAndReencode,
}

/// Assert byte-for-byte equality between Pure-Rust and C++ `AbcBuilder` outputs,
/// and validate checksum + C++ `abc_file_open` + Pure-Rust `decode` / `encode`.
fn assert_oracle_parity(label: &str, rust_bytes: &[u8], cpp_bytes: &[u8], level: VerifyLevel) {
    if rust_bytes != cpp_bytes {
        let min_len = rust_bytes.len().min(cpp_bytes.len());
        let first_diff = (12..min_len)
            .find(|&i| rust_bytes[i] != cpp_bytes[i])
            .or_else(|| (0..min_len).find(|&i| rust_bytes[i] != cpp_bytes[i]));
        panic!(
            "{label}: Pure-Rust writer output differs from C++ AbcBuilder!\n\
             rust_len = {}, cpp_len = {}, first_diff_offset = {:?}\n\
             rust_head = {:02x?}\n\
             cpp_head  = {:02x?}\n\
             rust_around = {:02x?}\n\
             cpp_around  = {:02x?}",
            rust_bytes.len(),
            cpp_bytes.len(),
            first_diff,
            &rust_bytes[..rust_bytes.len().min(64)],
            &cpp_bytes[..cpp_bytes.len().min(64)],
            first_diff.map(|i| &rust_bytes[i.saturating_sub(8)..rust_bytes.len().min(i + 24)]),
            first_diff.map(|i| &cpp_bytes[i.saturating_sub(8)..cpp_bytes.len().min(i + 24)]),
        );
    }
    assert!(
        validate_checksum(rust_bytes),
        "{label}: Adler-32 checksum validation failed"
    );

    // SAFETY: `rust_bytes` is a valid live byte slice; handle is closed before return.
    unsafe {
        let fh = sys::abc_file_open(rust_bytes.as_ptr(), rust_bytes.len());
        assert!(!fh.is_null(), "{label}: C++ abc_file_open rejected output");
        assert_eq!(
            sys::abc_file_validate_checksum(fh),
            1,
            "{label}: C++ abc_file_validate_checksum rejected output"
        );
        sys::abc_file_close(fh);
    }

    match level {
        VerifyLevel::HeaderOnly => {}
        VerifyLevel::DecodeOnly => {
            let _file =
                decode(rust_bytes).unwrap_or_else(|e| panic!("{label}: decode failed: {e}"));
        }
        VerifyLevel::DecodeAndReencode => {
            let file = decode(rust_bytes).unwrap_or_else(|e| panic!("{label}: decode failed: {e}"));
            let reencoded = encode_with_options(&file, EncodeOptions::default())
                .unwrap_or_else(|e| panic!("{label}: re-encode failed: {e}"));
            assert!(validate_checksum(&reencoded));
            let roundtripped =
                decode(&reencoded).unwrap_or_else(|e| panic!("{label}: re-decode failed: {e}"));
            assert_eq!(file.version, roundtripped.version);
            assert_eq!(file.classes.len(), roundtripped.classes.len());
        }
    }
}

// ---------------------------------------------------------------------------
// 1. Classes, inheritance, foreign classes/fields/methods, global class order,
//    and cross-version (`9.0.0.0` .. `24.0.0.0`) layout parity
// ---------------------------------------------------------------------------

#[test]
fn oracle_classes_inheritance_foreign_and_versions() {
    let versions: &[[u8; 4]] = &[
        [9, 0, 0, 0],
        [11, 0, 2, 0],
        [12, 0, 2, 0],
        [12, 0, 6, 0],
        [13, 0, 1, 0],
        [24, 0, 0, 0],
    ];

    for &ver in versions {
        let label = format!(
            "classes_foreign_v{}.{}.{}.{}",
            ver[0], ver[1], ver[2], ver[3]
        );

        // --- Pure-Rust Builder ---
        let mut rb = Builder::new();
        rb.set_file_version(Version::new(ver[0], ver[1], ver[2], ver[3]))
            .unwrap();

        // Intentionally interleave `"LA;"` (0x4C), `"_GLOBAL"` (`add_global_class`, 0x5F),
        // `"LZ;"`, and foreign classes to exercise `class_map` MUTF-8 key ordering.
        let r_cls_z = rb.add_class("LZ;");
        let r_global = rb.add_global_class();
        let r_cls_a = rb.add_class("LA;");
        let r_ext_base = rb.add_foreign_class("LExtBase;");
        let r_ext_iface = rb.add_foreign_class("LExtIFace;");
        let r_local_iface = rb.add_class("LLocalIFace;");

        rb.class_set_source_lang(r_global, SourceLang::EcmaScript);
        rb.class_set_access_flags(r_cls_a, AccessFlags::PUBLIC | AccessFlags::FINAL);
        rb.class_set_source_lang(r_cls_a, SourceLang::EcmaScript);
        rb.class_set_super_class(r_cls_a, r_ext_base);
        rb.class_add_interface(r_cls_a, r_ext_iface);
        rb.class_add_interface(r_cls_a, r_local_iface);
        let r_sf = rb.add_string("src/a.ets");
        rb.class_set_source_file(r_cls_a, r_sf);

        // Leave `r_cls_z` with default `PandaAssembly` source_lang (omits SOURCE_LANG tag)
        // and inherit from regular class `r_cls_a`.
        rb.class_set_super_class(r_cls_z, r_cls_a);

        // Reference + primitive fields and foreign fields/methods.
        let _ = rb.class_add_field(r_cls_a, "count", Type::I32, AccessFlags::PUBLIC);
        let _ = rb.class_add_field_ex(
            r_cls_a,
            "parentRef",
            ref_ty(),
            r_ext_base,
            AccessFlags::PRIVATE,
        );
        let _ = rb.add_foreign_field(r_ext_base, "extCounter", Type::I64);

        let r_proto_plain = rb.create_proto(Type::Tagged, &[Type::Tagged, Type::I32]);
        let r_proto_ex = rb.create_proto_ex(
            &ref_ty(),
            Some(r_cls_a),
            &[ref_ty(), Type::F64, ref_ty()],
            &[Some(r_ext_base), None, Some(r_local_iface)],
        );
        let _ = rb.add_foreign_method(
            r_ext_base,
            "extHelper",
            r_proto_ex,
            AccessFlags::PUBLIC | AccessFlags::STATIC,
        );

        let r_m_main = rb.class_add_method(
            r_global,
            "func_main_0",
            r_proto_plain,
            AccessFlags::PUBLIC | AccessFlags::STATIC,
            &[0x65],
            1,
            2,
        );
        rb.method_set_source_lang(r_m_main, SourceLang::EcmaScript);

        let _r_m_ref = rb.class_add_method(
            r_cls_a,
            "build",
            r_proto_ex,
            AccessFlags::PUBLIC,
            &[0x65],
            2,
            3,
        );

        let rust_bytes = rb.finalize().expect("Pure-Rust finalize");

        // --- C++ Oracle AbcBuilder ---
        let cpp_bytes = {
            let _guard = CPP_ORACLE_LOCK.lock().unwrap();
            // SAFETY: All pointers & handles are valid and confined to `b`'s lifetime.
            unsafe {
                let b = sys::abc_builder_new();
                assert!(!b.is_null());
                assert_eq!(sys::abc_builder_set_file_version(b, ver.as_ptr()), 1);

                let c_lz = cstr("LZ;");
                let c_la = cstr("LA;");
                let c_ext_base = cstr("LExtBase;");
                let c_ext_iface = cstr("LExtIFace;");
                let c_local_iface = cstr("LLocalIFace;");
                let c_sf = cstr("src/a.ets");
                let c_count = cstr("count");
                let c_parent_ref = cstr("parentRef");
                let c_ext_counter = cstr("extCounter");
                let c_ext_helper = cstr("extHelper");
                let c_main = cstr("func_main_0");
                let c_build = cstr("build");

                let cls_z = sys::abc_builder_add_class(b, c_lz.as_ptr());
                let global = sys::abc_builder_add_global_class(b);
                let cls_a = sys::abc_builder_add_class(b, c_la.as_ptr());
                let ext_base = sys::abc_builder_add_foreign_class(b, c_ext_base.as_ptr());
                let ext_iface = sys::abc_builder_add_foreign_class(b, c_ext_iface.as_ptr());
                let local_iface = sys::abc_builder_add_class(b, c_local_iface.as_ptr());

                sys::abc_builder_class_set_source_lang(b, global, sys::SourceLang_ECMASCRIPT);
                sys::abc_builder_class_set_access_flags(
                    b,
                    cls_a,
                    (AccessFlags::PUBLIC | AccessFlags::FINAL).bits(),
                );
                sys::abc_builder_class_set_source_lang(b, cls_a, sys::SourceLang_ECMASCRIPT);
                sys::abc_builder_class_set_super_class(b, cls_a, ext_base);
                sys::abc_builder_class_add_interface(b, cls_a, ext_iface);
                sys::abc_builder_class_add_interface(b, cls_a, local_iface);
                let sf = sys::abc_builder_add_string(b, c_sf.as_ptr());
                sys::abc_builder_class_set_source_file(b, cls_a, sf);

                sys::abc_builder_class_set_super_class(b, cls_z, cls_a);

                sys::abc_builder_class_add_field(
                    b,
                    cls_a,
                    c_count.as_ptr(),
                    sys::Type_TypeId_I32,
                    AccessFlags::PUBLIC.bits(),
                );
                sys::abc_builder_class_add_field_ex(
                    b,
                    cls_a,
                    c_parent_ref.as_ptr(),
                    sys::Type_TypeId_REFERENCE,
                    ext_base,
                    AccessFlags::PRIVATE.bits(),
                );
                sys::abc_builder_add_foreign_field(
                    b,
                    ext_base,
                    c_ext_counter.as_ptr(),
                    sys::Type_TypeId_I64,
                );

                let plain_params = [sys::Type_TypeId_TAGGED, sys::Type_TypeId_I32];
                let proto_plain = sys::abc_builder_create_proto(
                    b,
                    sys::Type_TypeId_TAGGED,
                    plain_params.as_ptr(),
                    plain_params.len() as u32,
                );
                let ex_params = [
                    sys::AbcProtoParam {
                        type_id: sys::Type_TypeId_REFERENCE,
                        class_handle: ext_base,
                    },
                    sys::AbcProtoParam {
                        type_id: sys::Type_TypeId_F64,
                        class_handle: u32::MAX,
                    },
                    sys::AbcProtoParam {
                        type_id: sys::Type_TypeId_REFERENCE,
                        class_handle: local_iface,
                    },
                ];
                let proto_ex = sys::abc_builder_create_proto_ex(
                    b,
                    sys::Type_TypeId_REFERENCE,
                    cls_a,
                    ex_params.as_ptr(),
                    ex_params.len() as u32,
                );
                sys::abc_builder_add_foreign_method(
                    b,
                    ext_base,
                    c_ext_helper.as_ptr(),
                    proto_ex,
                    (AccessFlags::PUBLIC | AccessFlags::STATIC).bits(),
                );

                let insn = [0x65u8];
                let m_main = sys::abc_builder_class_add_method_with_proto(
                    b,
                    global,
                    c_main.as_ptr(),
                    proto_plain,
                    (AccessFlags::PUBLIC | AccessFlags::STATIC).bits(),
                    insn.as_ptr(),
                    1,
                    1,
                    2,
                );
                sys::abc_builder_method_set_source_lang(b, m_main, sys::SourceLang_ECMASCRIPT);

                sys::abc_builder_class_add_method_with_proto(
                    b,
                    cls_a,
                    c_build.as_ptr(),
                    proto_ex,
                    AccessFlags::PUBLIC.bits(),
                    insn.as_ptr(),
                    1,
                    2,
                    3,
                );

                let mut out_len = 0u32;
                let ptr = sys::abc_builder_finalize(b, &mut out_len);
                assert!(!ptr.is_null());
                let out = std::slice::from_raw_parts(ptr, out_len as usize).to_vec();
                sys::abc_builder_free(b);
                out
            }
        };

        assert_oracle_parity(
            &label,
            &rust_bytes,
            &cpp_bytes,
            VerifyLevel::DecodeAndReencode,
        );
    }
}

// ---------------------------------------------------------------------------
// 2. Field initial values (SLEB128 i32, 8-byte aligned i64/f64, f32, shared
//    String & LiteralArray ID scalars) and MethodCompByName overload sorting
// ---------------------------------------------------------------------------

#[test]
fn oracle_field_values_alignment_and_method_overload_sorting() {
    for &ver in &[[9u8, 0, 0, 0], [12, 0, 6, 0], [24, 0, 0, 0]] {
        let label = format!("fields_methods_v{}", ver[0]);

        let mut rb = Builder::new();
        rb.set_file_version(Version::new(ver[0], ver[1], ver[2], ver[3]))
            .unwrap();
        let r_cls = rb.add_global_class();
        let r_cls2 = rb.add_class("LSecond;");
        rb.class_set_source_lang(r_cls, SourceLang::EcmaScript);
        rb.class_set_source_lang(r_cls2, SourceLang::EcmaScript);

        let r_shared_str = rb.add_string("{\"hello\":\"world\"}");
        let r_shared_la = rb.add_literal_array("shared_lit");
        rb.literal_array_add_integer(r_shared_la, 0xDEAD_BEEF);

        let f_i32_neg = rb.class_add_field(r_cls, "f_i32_neg", Type::I32, AccessFlags::STATIC);
        rb.field_set_value_i32(f_i32_neg, -123_456);
        let f_i32_min = rb.class_add_field(r_cls, "f_i32_min", Type::I32, AccessFlags::STATIC);
        rb.field_set_value_i32(f_i32_min, i32::MIN);
        let f_i64_a = rb.class_add_field(r_cls, "f_i64_a", Type::I64, AccessFlags::STATIC);
        rb.field_set_value_i64(f_i64_a, -0x1234_5678_9ABC_DEF0);
        let f_f32 = rb.class_add_field(r_cls, "f_f32", Type::F32, AccessFlags::STATIC);
        rb.field_set_value_f32(f_f32, -42.25);
        let f_f64 = rb.class_add_field(r_cls, "f_f64", Type::F64, AccessFlags::STATIC);
        rb.field_set_value_f64(f_f64, std::f64::consts::PI);
        // Two fields sharing the exact same String & LiteralArray IDs to exercise
        // `GetOrCreateIdValueItem` deduplication!
        let f_str1 = rb.class_add_field(r_cls, "f_str1", Type::U32, AccessFlags::STATIC);
        let f_str2 = rb.class_add_field(r_cls, "f_str2", Type::U32, AccessFlags::STATIC);
        rb.field_set_value_string(f_str1, r_shared_str).unwrap();
        rb.field_set_value_string(f_str2, r_shared_str).unwrap();
        let f_la1 = rb.class_add_field(r_cls, "typeSummaryOffset", Type::U32, AccessFlags::STATIC);
        let f_la2 = rb.class_add_field(r_cls2, "typeSummaryOffset", Type::U32, AccessFlags::STATIC);
        rb.field_set_value_literalarray(f_la1, r_shared_la).unwrap();
        rb.field_set_value_literalarray(f_la2, r_shared_la).unwrap();

        // Method names chosen to test `(utf16_len, mutf8_bytes)` multiset order:
        // - `"z"` (utf16_len = 1) vs `"a"` (utf16_len = 1) vs `"é"` (utf16_len = 1, 2-byte MUTF-8)
        // - `"\u{1F600}"` (astral emoji -> surrogate pair -> utf16_len = 2, 6-byte CESU-8!)
        // - `"aa"` (utf16_len = 2, 2-byte ASCII)
        // - two overloaded `"dup"` methods (tie-broken by insertion order!)
        // - codeless external/abstract method (`&[]`)
        // - `CONSTRUCTOR` high-bit flag (`0x0001_0000`) overwritten by `SetHeaderIndex(0)`!
        let p0 = rb.create_proto(Type::Tagged, &[]);
        let p1 = rb.create_proto(Type::Tagged, &[Type::I32]);
        let method_specs = [
            (
                "aa",
                p0,
                AccessFlags::PUBLIC,
                &[0x65u8][..],
                Some(FunctionKind::Function),
            ),
            (
                "\u{1F600}",
                p0,
                AccessFlags::PUBLIC,
                &[0x65u8][..],
                Some(FunctionKind::AsyncFunction),
            ),
            (
                "z",
                p0,
                AccessFlags::PUBLIC | AccessFlags::CONSTRUCTOR,
                &[0x65u8][..],
                None,
            ),
            (
                "é",
                p0,
                AccessFlags::PUBLIC,
                &[0x65u8][..],
                Some(FunctionKind::GeneratorFunction),
            ),
            ("a", p0, AccessFlags::PUBLIC, &[][..], None),
            ("dup", p0, AccessFlags::PUBLIC, &[0x65u8][..], None),
            (
                "dup",
                p1,
                AccessFlags::PUBLIC | AccessFlags::STATIC,
                &[0x65u8][..],
                None,
            ),
        ];
        for &(name, proto, flags, code, fkind) in &method_specs {
            let m = rb.class_add_method(r_cls, name, proto, flags, code, 1, 0);
            rb.method_set_source_lang(m, SourceLang::EcmaScript);
            if let Some(fk) = fkind {
                rb.method_set_function_kind(m, fk);
            }
        }
        let rust_bytes = rb.finalize().expect("Pure-Rust finalize");

        let cpp_bytes = {
            let _guard = CPP_ORACLE_LOCK.lock().unwrap();
            // SAFETY: Valid C++ AbcBuilder FFI sequence.
            unsafe {
                let b = sys::abc_builder_new();
                assert_eq!(sys::abc_builder_set_file_version(b, ver.as_ptr()), 1);
                let cls = sys::abc_builder_add_global_class(b);
                let c_sec = cstr("LSecond;");
                let cls2 = sys::abc_builder_add_class(b, c_sec.as_ptr());
                sys::abc_builder_class_set_source_lang(b, cls, sys::SourceLang_ECMASCRIPT);
                sys::abc_builder_class_set_source_lang(b, cls2, sys::SourceLang_ECMASCRIPT);

                let c_json = cstr("{\"hello\":\"world\"}");
                let c_la = cstr("shared_lit");
                let shared_str = sys::abc_builder_add_string(b, c_json.as_ptr());
                let shared_la = sys::abc_builder_add_literal_array(b, c_la.as_ptr());
                sys::abc_builder_literal_array_add_u8(b, shared_la, sys::LiteralTag_INTEGER);
                sys::abc_builder_literal_array_add_u32(b, shared_la, 0xDEAD_BEEF);

                let mk_field = |owner: u32, fname: &str, tid: u8| {
                    let cn = cstr(fname);
                    sys::abc_builder_class_add_field(
                        b,
                        owner,
                        cn.as_ptr(),
                        tid,
                        AccessFlags::STATIC.bits(),
                    )
                };
                let fi32_neg = mk_field(cls, "f_i32_neg", sys::Type_TypeId_I32);
                sys::abc_builder_field_set_value_i32(b, fi32_neg, -123_456);
                let fi32_min = mk_field(cls, "f_i32_min", sys::Type_TypeId_I32);
                sys::abc_builder_field_set_value_i32(b, fi32_min, i32::MIN);
                let fi64 = mk_field(cls, "f_i64_a", sys::Type_TypeId_I64);
                sys::abc_builder_field_set_value_i64(b, fi64, -0x1234_5678_9ABC_DEF0);
                let ff32 = mk_field(cls, "f_f32", sys::Type_TypeId_F32);
                sys::abc_builder_field_set_value_f32(b, ff32, -42.25);
                let ff64 = mk_field(cls, "f_f64", sys::Type_TypeId_F64);
                sys::abc_builder_field_set_value_f64(b, ff64, std::f64::consts::PI);
                let fstr1 = mk_field(cls, "f_str1", sys::Type_TypeId_U32);
                let fstr2 = mk_field(cls, "f_str2", sys::Type_TypeId_U32);
                assert_eq!(
                    sys::abc_builder_field_set_value_string(b, fstr1, shared_str),
                    0
                );
                assert_eq!(
                    sys::abc_builder_field_set_value_string(b, fstr2, shared_str),
                    0
                );
                let fla1 = mk_field(cls, "typeSummaryOffset", sys::Type_TypeId_U32);
                let fla2 = mk_field(cls2, "typeSummaryOffset", sys::Type_TypeId_U32);
                assert_eq!(
                    sys::abc_builder_field_set_value_literalarray(b, fla1, shared_la),
                    0
                );
                assert_eq!(
                    sys::abc_builder_field_set_value_literalarray(b, fla2, shared_la),
                    0
                );

                let cp0 =
                    sys::abc_builder_create_proto(b, sys::Type_TypeId_TAGGED, std::ptr::null(), 0);
                let p1_args = [sys::Type_TypeId_I32];
                let cp1 =
                    sys::abc_builder_create_proto(b, sys::Type_TypeId_TAGGED, p1_args.as_ptr(), 1);
                let cpp_specs = [
                    (
                        "aa",
                        cp0,
                        AccessFlags::PUBLIC,
                        &[0x65u8][..],
                        Some(FunctionKind::Function),
                    ),
                    (
                        "\u{1F600}",
                        cp0,
                        AccessFlags::PUBLIC,
                        &[0x65u8][..],
                        Some(FunctionKind::AsyncFunction),
                    ),
                    (
                        "z",
                        cp0,
                        AccessFlags::PUBLIC | AccessFlags::CONSTRUCTOR,
                        &[0x65u8][..],
                        None,
                    ),
                    (
                        "é",
                        cp0,
                        AccessFlags::PUBLIC,
                        &[0x65u8][..],
                        Some(FunctionKind::GeneratorFunction),
                    ),
                    ("a", cp0, AccessFlags::PUBLIC, &[][..], None),
                    ("dup", cp0, AccessFlags::PUBLIC, &[0x65u8][..], None),
                    (
                        "dup",
                        cp1,
                        AccessFlags::PUBLIC | AccessFlags::STATIC,
                        &[0x65u8][..],
                        None,
                    ),
                ];
                for &(name, cproto, flags, code, fkind) in &cpp_specs {
                    let cname = cstr_mutf8(name);
                    let code_ptr = if code.is_empty() {
                        std::ptr::null()
                    } else {
                        code.as_ptr()
                    };
                    let m = sys::abc_builder_class_add_method_with_proto(
                        b,
                        cls,
                        cname.as_ptr(),
                        cproto,
                        flags.bits(),
                        code_ptr,
                        code.len() as u32,
                        1,
                        0,
                    );
                    sys::abc_builder_method_set_source_lang(b, m, sys::SourceLang_ECMASCRIPT);
                    if let Some(fk) = fkind {
                        sys::abc_builder_method_set_function_kind(b, m, fk as u8);
                    }
                }

                let mut out_len = 0u32;
                let ptr = sys::abc_builder_finalize(b, &mut out_len);
                assert!(!ptr.is_null());
                let out = std::slice::from_raw_parts(ptr, out_len as usize).to_vec();
                sys::abc_builder_free(b);
                out
            }
        };

        assert_oracle_parity(
            &label,
            &rust_bytes,
            &cpp_bytes,
            VerifyLevel::DecodeAndReencode,
        );
    }
}

// ---------------------------------------------------------------------------
// 3. CodeItem try/catch staging (both pre- and post-`method_set_code`) and
//    `relocate_code_id` across all entity kinds (including multi-operand insns)
// ---------------------------------------------------------------------------

#[test]
fn oracle_code_try_catch_staging_and_relocate_code_id() {
    let placeholder = EntityId(u16::MAX as u32);
    let (caller_insns, offsets) = erek_abc_isa::encode(&[
        Bytecode::LdaStr(placeholder),
        Bytecode::Definefunc(Imm(0), placeholder, Imm(0)),
        Bytecode::Definefunc(Imm(1), placeholder, Imm(0)),
        Bytecode::Createarraywithbuffer(Imm(2), placeholder),
        Bytecode::Defineclasswithbuffer(Imm(3), placeholder, placeholder, Imm(0), Reg(0)),
        Bytecode::Returnundefined,
    ])
    .expect("encode caller bytecodes");

    let (ret_insns, _) = erek_abc_isa::encode(&[
        Bytecode::Ldundefined,
        Bytecode::Returnundefined,
        Bytecode::Returnundefined,
    ])
    .expect("encode try/catch body");

    // --- Pure-Rust Builder ---
    let mut rb = Builder::new();
    rb.set_api(12, "beta1");
    let r_global = rb.add_global_class();
    rb.class_set_source_lang(r_global, SourceLang::EcmaScript);
    let r_err_local = rb.add_class("LLocalError;");
    let r_err_ext = rb.add_foreign_class("LExtError;");
    let r_proto = rb.create_proto(Type::Tagged, &[]);

    let r_str = rb.add_string("hello_reloc");
    let r_callee = rb.class_add_method(
        r_global,
        "callee",
        r_proto,
        AccessFlags::PUBLIC,
        &ret_insns,
        1,
        0,
    );
    rb.method_set_source_lang(r_callee, SourceLang::EcmaScript);
    let r_ext_callee = rb.add_foreign_method(
        r_err_ext,
        "extCallee",
        r_proto,
        AccessFlags::PUBLIC | AccessFlags::STATIC,
    );
    let r_la = rb.add_literal_array("buf_0");
    rb.literal_array_add_integer(r_la, 77);
    let r_ctor = rb.class_add_method(
        r_err_local,
        "ctor",
        r_proto,
        AccessFlags::PUBLIC,
        &[0x65],
        1,
        0,
    );
    rb.method_set_source_lang(r_ctor, SourceLang::EcmaScript);
    let r_la_cls = rb.add_literal_array("cls_buf");
    rb.literal_array_add_integer(r_la_cls, 88);

    // Stage try block BEFORE `method_set_code` AND a second try block AFTER `method_set_code`!
    let r_caller = rb.class_add_method(r_global, "caller", r_proto, AccessFlags::PUBLIC, &[], 2, 0);
    rb.method_set_source_lang(r_caller, SourceLang::EcmaScript);
    let r_code = rb.create_code(&caller_insns, 2, 0);
    rb.code_add_try_block(
        r_code,
        offsets[0],
        offsets[2] - offsets[0],
        &[
            CatchBlockDef {
                type_class: Some(r_err_local),
                handler_pc: offsets[4],
                code_size: offsets[5] - offsets[4],
            },
            CatchBlockDef {
                type_class: None,
                handler_pc: offsets[5],
                code_size: 1,
            },
        ],
    );
    rb.method_set_code(r_caller, r_code);
    rb.code_add_try_block(
        r_code,
        offsets[2],
        offsets[4] - offsets[2],
        &[CatchBlockDef {
            type_class: Some(r_err_ext),
            handler_pc: offsets[5],
            code_size: 1,
        }],
    );

    rb.relocate_code_id(r_caller, offsets[0], 0, CodeEntity::String(r_str))
        .unwrap();
    rb.relocate_code_id(r_caller, offsets[1], 0, CodeEntity::Method(r_callee))
        .unwrap();
    rb.relocate_code_id(r_caller, offsets[2], 0, CodeEntity::Method(r_ext_callee))
        .unwrap();
    rb.relocate_code_id(r_caller, offsets[3], 0, CodeEntity::LiteralArray(r_la))
        .unwrap();
    rb.relocate_code_id(r_caller, offsets[4], 0, CodeEntity::Method(r_ctor))
        .unwrap();
    rb.relocate_code_id(r_caller, offsets[4], 1, CodeEntity::LiteralArray(r_la_cls))
        .unwrap();

    let rust_bytes = rb.finalize().expect("Pure-Rust finalize");

    // --- C++ Oracle AbcBuilder ---
    let cpp_bytes = {
        let _guard = CPP_ORACLE_LOCK.lock().unwrap();
        // SAFETY: Valid C++ AbcBuilder FFI sequence.
        unsafe {
            let b = sys::abc_builder_new();
            let c_sub = cstr("beta1");
            sys::abc_builder_set_api(b, 12, c_sub.as_ptr());
            let global = sys::abc_builder_add_global_class(b);
            sys::abc_builder_class_set_source_lang(b, global, sys::SourceLang_ECMASCRIPT);
            let c_local_err = cstr("LLocalError;");
            let c_ext_err = cstr("LExtError;");
            let err_local = sys::abc_builder_add_class(b, c_local_err.as_ptr());
            let err_ext = sys::abc_builder_add_foreign_class(b, c_ext_err.as_ptr());
            let proto =
                sys::abc_builder_create_proto(b, sys::Type_TypeId_TAGGED, std::ptr::null(), 0);

            let c_s = cstr("hello_reloc");
            let s = sys::abc_builder_add_string(b, c_s.as_ptr());
            let c_callee = cstr("callee");
            let callee = sys::abc_builder_class_add_method_with_proto(
                b,
                global,
                c_callee.as_ptr(),
                proto,
                AccessFlags::PUBLIC.bits(),
                ret_insns.as_ptr(),
                ret_insns.len() as u32,
                1,
                0,
            );
            sys::abc_builder_method_set_source_lang(b, callee, sys::SourceLang_ECMASCRIPT);
            let c_ext_callee = cstr("extCallee");
            let ext_callee = sys::abc_builder_add_foreign_method(
                b,
                err_ext,
                c_ext_callee.as_ptr(),
                proto,
                (AccessFlags::PUBLIC | AccessFlags::STATIC).bits(),
            );
            let c_buf0 = cstr("buf_0");
            let la = sys::abc_builder_add_literal_array(b, c_buf0.as_ptr());
            sys::abc_builder_literal_array_add_u8(b, la, sys::LiteralTag_INTEGER);
            sys::abc_builder_literal_array_add_u32(b, la, 77);
            let c_ctor = cstr("ctor");
            let one_ret = [0x65u8];
            let ctor = sys::abc_builder_class_add_method_with_proto(
                b,
                err_local,
                c_ctor.as_ptr(),
                proto,
                AccessFlags::PUBLIC.bits(),
                one_ret.as_ptr(),
                1,
                1,
                0,
            );
            sys::abc_builder_method_set_source_lang(b, ctor, sys::SourceLang_ECMASCRIPT);
            let c_cls_buf = cstr("cls_buf");
            let la_cls = sys::abc_builder_add_literal_array(b, c_cls_buf.as_ptr());
            sys::abc_builder_literal_array_add_u8(b, la_cls, sys::LiteralTag_INTEGER);
            sys::abc_builder_literal_array_add_u32(b, la_cls, 88);

            let c_caller = cstr("caller");
            let caller = sys::abc_builder_class_add_method_with_proto(
                b,
                global,
                c_caller.as_ptr(),
                proto,
                AccessFlags::PUBLIC.bits(),
                std::ptr::null(),
                0,
                2,
                0,
            );
            sys::abc_builder_method_set_source_lang(b, caller, sys::SourceLang_ECMASCRIPT);
            let code = sys::abc_builder_create_code(
                b,
                2,
                0,
                caller_insns.as_ptr(),
                caller_insns.len() as u32,
            );
            let catches_pre = [
                sys::AbcCatchBlockDef {
                    type_class_handle: err_local,
                    handler_pc: offsets[4],
                    code_size: offsets[5] - offsets[4],
                },
                sys::AbcCatchBlockDef {
                    type_class_handle: u32::MAX,
                    handler_pc: offsets[5],
                    code_size: 1,
                },
            ];
            sys::abc_builder_code_add_try_block(
                b,
                code,
                offsets[0],
                offsets[2] - offsets[0],
                catches_pre.as_ptr(),
                catches_pre.len() as u32,
            );
            sys::abc_builder_method_set_code(b, caller, code);
            let catches_post = [sys::AbcCatchBlockDef {
                type_class_handle: err_ext,
                handler_pc: offsets[5],
                code_size: 1,
            }];
            sys::abc_builder_code_add_try_block(
                b,
                code,
                offsets[2],
                offsets[4] - offsets[2],
                catches_post.as_ptr(),
                1,
            );

            assert_eq!(
                sys::abc_builder_relocate_code_id(
                    b,
                    caller,
                    offsets[0],
                    0,
                    sys::AbcCodeEntityKind_ABC_CODE_STRING,
                    s,
                ),
                1
            );
            assert_eq!(
                sys::abc_builder_relocate_code_id(
                    b,
                    caller,
                    offsets[1],
                    0,
                    sys::AbcCodeEntityKind_ABC_CODE_METHOD,
                    callee,
                ),
                1
            );
            assert_eq!(
                sys::abc_builder_relocate_code_id(
                    b,
                    caller,
                    offsets[2],
                    0,
                    sys::AbcCodeEntityKind_ABC_CODE_METHOD,
                    ext_callee,
                ),
                1
            );
            assert_eq!(
                sys::abc_builder_relocate_code_id(
                    b,
                    caller,
                    offsets[3],
                    0,
                    sys::AbcCodeEntityKind_ABC_CODE_LITERAL_ARRAY,
                    la,
                ),
                1
            );
            assert_eq!(
                sys::abc_builder_relocate_code_id(
                    b,
                    caller,
                    offsets[4],
                    0,
                    sys::AbcCodeEntityKind_ABC_CODE_METHOD,
                    ctor,
                ),
                1
            );
            assert_eq!(
                sys::abc_builder_relocate_code_id(
                    b,
                    caller,
                    offsets[4],
                    1,
                    sys::AbcCodeEntityKind_ABC_CODE_LITERAL_ARRAY,
                    la_cls,
                ),
                1
            );

            let mut out_len = 0u32;
            let ptr = sys::abc_builder_finalize_with_code_ids(
                b,
                &mut out_len,
                Some(ffi_relocate_code_id),
            );
            assert!(!ptr.is_null());
            let out = std::slice::from_raw_parts(ptr, out_len as usize).to_vec();
            sys::abc_builder_free(b);
            out
        }
    };

    assert_oracle_parity(
        "code_trycatch_reloc",
        &rust_bytes,
        &cpp_bytes,
        VerifyLevel::DecodeOnly,
    );

    // Also test `CodeEntity::Class` and `CodeEntity::Field` (regular + foreign)
    // byte-for-byte against `AbcCodeEntityKind_ABC_CODE_CLASS` and `ABC_CODE_FIELD`
    // at API 9 (`[9, 0, 0, 0]`, where `FIELD` index tables are emitted!).
    let (raw_ops, raw_offs) = erek_abc_isa::encode(&[
        Bytecode::LdaStr(placeholder),
        Bytecode::LdaStr(placeholder),
        Bytecode::LdaStr(placeholder),
        Bytecode::LdaStr(placeholder),
        Bytecode::Returnundefined,
    ])
    .unwrap();

    let mut rb_cf = Builder::new();
    rb_cf.set_file_version(Version::new(9, 0, 0, 0)).unwrap();
    let rg = rb_cf.add_global_class();
    let rc_reg = rb_cf.add_class("LTarget;");
    let rc_ext = rb_cf.add_foreign_class("LExtTarget;");
    let rf_reg = rb_cf.class_add_field(rc_reg, "fReg", Type::I32, AccessFlags::PUBLIC);
    let rf_ext = rb_cf.add_foreign_field(rc_ext, "fExt", Type::I64);
    let rp = rb_cf.create_proto(Type::Void, &[]);
    let rm = rb_cf.class_add_method(rg, "probe", rp, AccessFlags::STATIC, &raw_ops, 1, 0);
    rb_cf
        .relocate_code_id(rm, raw_offs[0], 0, CodeEntity::Class(rc_reg))
        .unwrap();
    rb_cf
        .relocate_code_id(rm, raw_offs[1], 0, CodeEntity::Class(rc_ext))
        .unwrap();
    rb_cf
        .relocate_code_id(rm, raw_offs[2], 0, CodeEntity::Field(rf_reg))
        .unwrap();
    rb_cf
        .relocate_code_id(rm, raw_offs[3], 0, CodeEntity::Field(rf_ext))
        .unwrap();
    let rust_cf_bytes = rb_cf.finalize().unwrap();

    let cpp_cf_bytes = {
        let _guard = CPP_ORACLE_LOCK.lock().unwrap();
        // SAFETY: Valid C++ AbcBuilder FFI sequence.
        unsafe {
            let b = sys::abc_builder_new();
            let v9 = [9u8, 0, 0, 0];
            assert_eq!(sys::abc_builder_set_file_version(b, v9.as_ptr()), 1);
            let cg = sys::abc_builder_add_global_class(b);
            let c_t = cstr("LTarget;");
            let c_et = cstr("LExtTarget;");
            let cc_reg = sys::abc_builder_add_class(b, c_t.as_ptr());
            let cc_ext = sys::abc_builder_add_foreign_class(b, c_et.as_ptr());
            let c_fr = cstr("fReg");
            let c_fe = cstr("fExt");
            let cf_reg = sys::abc_builder_class_add_field(
                b,
                cc_reg,
                c_fr.as_ptr(),
                sys::Type_TypeId_I32,
                AccessFlags::PUBLIC.bits(),
            );
            let cf_ext =
                sys::abc_builder_add_foreign_field(b, cc_ext, c_fe.as_ptr(), sys::Type_TypeId_I64);
            let cp = sys::abc_builder_create_proto(b, sys::Type_TypeId_VOID, std::ptr::null(), 0);
            let c_probe = cstr("probe");
            let cm = sys::abc_builder_class_add_method_with_proto(
                b,
                cg,
                c_probe.as_ptr(),
                cp,
                AccessFlags::STATIC.bits(),
                raw_ops.as_ptr(),
                raw_ops.len() as u32,
                1,
                0,
            );
            sys::abc_builder_relocate_code_id(
                b,
                cm,
                raw_offs[0],
                0,
                sys::AbcCodeEntityKind_ABC_CODE_CLASS,
                cc_reg,
            );
            sys::abc_builder_relocate_code_id(
                b,
                cm,
                raw_offs[1],
                0,
                sys::AbcCodeEntityKind_ABC_CODE_CLASS,
                cc_ext,
            );
            sys::abc_builder_relocate_code_id(
                b,
                cm,
                raw_offs[2],
                0,
                sys::AbcCodeEntityKind_ABC_CODE_FIELD,
                cf_reg,
            );
            sys::abc_builder_relocate_code_id(
                b,
                cm,
                raw_offs[3],
                0,
                sys::AbcCodeEntityKind_ABC_CODE_FIELD,
                cf_ext,
            );
            let mut out_len = 0u32;
            let ptr = sys::abc_builder_finalize_with_code_ids(
                b,
                &mut out_len,
                Some(ffi_relocate_code_id),
            );
            assert!(!ptr.is_null());
            let out = std::slice::from_raw_parts(ptr, out_len as usize).to_vec();
            sys::abc_builder_free(b);
            out
        }
    };

    assert_oracle_parity(
        "code_reloc_class_field_v9",
        &rust_cf_bytes,
        &cpp_cf_bytes,
        VerifyLevel::HeaderOnly,
    );
}

// ---------------------------------------------------------------------------
// 4. Annotations (all scalar, 64-bit, scalar-array, entity-ref & entity-array
//    tags, nested annotations), dual-bucket ParamAnnotations, and MethodHandles
// ---------------------------------------------------------------------------

#[test]
fn oracle_annotations_all_tags_param_annotations_and_method_handles() {
    // --- Pure-Rust Builder ---
    let mut rb = Builder::new();
    rb.set_api(12, "beta1");
    let r_global = rb.add_global_class();
    rb.class_set_source_lang(r_global, SourceLang::EcmaScript);
    let r_ann_cls = rb.add_class("LMyAnn;");
    let r_ref_cls = rb.add_class("LRefType;");
    let r_ext_cls = rb.add_foreign_class("LExtRef;");

    let r_field = rb.class_add_field(r_ref_cls, "ENUM_A", Type::I32, AccessFlags::PUBLIC);
    let r_ext_field = rb.add_foreign_field(r_ext_cls, "EXT_ENUM", Type::I32);

    let r_proto = rb.create_proto_ex(
        &Type::Tagged,
        None,
        &[Type::Tagged, ref_ty()],
        &[None, Some(r_ref_cls)],
    );
    let r_m = rb.class_add_method(
        r_global,
        "annotatedFn",
        r_proto,
        AccessFlags::PUBLIC,
        &[0x65],
        1,
        2,
    );
    rb.method_set_source_lang(r_m, SourceLang::EcmaScript);
    let r_ext_m = rb.add_foreign_method(
        r_ext_cls,
        "extTarget",
        r_proto,
        AccessFlags::PUBLIC | AccessFlags::STATIC,
    );

    let r_la = rb.add_literal_array("ann_la");
    rb.literal_array_add_bool(r_la, true);
    rb.literal_array_add_integer(r_la, 1024);
    rb.literal_array_add_method_affiliate(r_la, 3);

    // All 9 MethodHandle types across regular and foreign fields/methods!
    let r_mh_0 = rb.create_method_handle(MethodHandleType::PutStatic as u8, r_field.as_raw());
    let r_mh_1 = rb.create_method_handle(MethodHandleType::GetStatic as u8, r_ext_field.as_raw());
    let r_mh_2 = rb.create_method_handle(MethodHandleType::PutInstance as u8, r_field.as_raw());
    let r_mh_3 = rb.create_method_handle(MethodHandleType::GetInstance as u8, r_ext_field.as_raw());
    let r_mh_4 = rb.create_method_handle(MethodHandleType::InvokeStatic as u8, r_m.as_raw());
    let r_mh_5 = rb.create_method_handle(MethodHandleType::InvokeInstance as u8, r_ext_m.as_raw());
    let r_mh_6 = rb.create_method_handle(MethodHandleType::InvokeConstructor as u8, r_m.as_raw());
    let r_mh_7 = rb.create_method_handle(MethodHandleType::InvokeDirect as u8, r_ext_m.as_raw());
    let r_mh_8 = rb.create_method_handle(MethodHandleType::InvokeInterface as u8, r_m.as_raw());
    let _ = (r_mh_1, r_mh_2, r_mh_3, r_mh_4, r_mh_5, r_mh_6, r_mh_7);

    let r_str_val = rb.add_string("ann_str_payload");
    let r_inner_key = rb.add_string("inner_u32");
    let r_inner_ann = rb.create_annotation(
        r_ann_cls,
        &[AnnotationElemDef {
            name: r_inner_key,
            tag: b'6',
            value: 0xCAFE_BABE,
        }],
    );

    // Note upstream tag mapping:
    // Scalars: '1'=U1, '2'=I8, '3'=U8, '4'=I16, '5'=U16, '6'=I32, '7'=U32,
    //          '8'=I64, '9'=U64, 'A'=F32, 'B'=F64, 'C'=String, 'D'=Record(Class),
    //          'E'=Method, 'F'=Enum(Field), 'G'=Annotation, 'J'=MethodHandle,
    //          '#'=LiteralArray, '*'=StringNullptr
    // Scalar arrays: 'K'=U1[], 'L'=I8[], 'M'=U8[], 'N'=I16[], 'O'=U16[],
    //                'P'=I32[], 'Q'=U32[], 'R'=I64[], 'S'=U64[], 'T'=F32[], 'U'=F64[]
    // Entity arrays: 'V'=String[], 'W'=Record(Class)[], 'X'=Method[],
    //                'Y'=Enum(Field)[], 'Z'=Annotation[], '@'=MethodHandle[]
    let elem_specs: &[(&str, u8, AnnotationElemValue)] = &[
        ("e_u1", b'1', AnnotationElemValue::Scalar(1)),
        (
            "e_i8",
            b'2',
            AnnotationElemValue::Scalar((-5i8 as u8) as u32),
        ),
        ("e_u8", b'3', AnnotationElemValue::Scalar(250)),
        (
            "e_i16",
            b'4',
            AnnotationElemValue::Scalar((-1234i16 as u16) as u32),
        ),
        ("e_u16", b'5', AnnotationElemValue::Scalar(60000)),
        (
            "e_i32",
            b'6',
            AnnotationElemValue::Scalar(-999_999i32 as u32),
        ),
        ("e_u32", b'7', AnnotationElemValue::Scalar(0x89AB_CDEF)),
        (
            "e_i64",
            b'8',
            AnnotationElemValue::Scalar64(-0x0102_0304_0506_0708i64 as u64),
        ),
        (
            "e_u64",
            b'9',
            AnnotationElemValue::Scalar64(0xFEDC_BA98_7654_3210),
        ),
        ("e_f32", b'A', AnnotationElemValue::Scalar(1.5f32.to_bits())),
        (
            "e_f64",
            b'B',
            AnnotationElemValue::Scalar64((-2.75f64).to_bits()),
        ),
        (
            "e_str",
            b'C',
            AnnotationElemValue::EntityRef(r_str_val.as_raw()),
        ),
        (
            "e_cls",
            b'D',
            AnnotationElemValue::EntityRef(r_ref_cls.as_raw()),
        ),
        ("e_mth", b'E', AnnotationElemValue::EntityRef(r_m.as_raw())),
        (
            "e_enm",
            b'F',
            AnnotationElemValue::EntityRef(r_field.as_raw()),
        ),
        (
            "e_ann",
            b'G',
            AnnotationElemValue::EntityRef(r_inner_ann.as_raw()),
        ),
        (
            "e_mh0",
            b'J',
            AnnotationElemValue::EntityRef(r_mh_0.as_raw()),
        ),
        (
            "e_mh8",
            b'J',
            AnnotationElemValue::EntityRef(r_mh_8.as_raw()),
        ),
        ("e_lit", b'#', AnnotationElemValue::EntityRef(r_la.as_raw())),
        ("e_nul", b'*', AnnotationElemValue::Scalar(0)),
        ("a_u1", b'K', AnnotationElemValue::Array(vec![0, 1, 1])),
        ("a_i8", b'L', AnnotationElemValue::Array(vec![0xFF, 0x7F])),
        ("a_u8", b'M', AnnotationElemValue::Array(vec![10, 20, 30])),
        ("a_i16", b'N', AnnotationElemValue::Array(vec![0xFFFE, 7])),
        ("a_u16", b'O', AnnotationElemValue::Array(vec![1000, 2000])),
        (
            "a_i32",
            b'P',
            AnnotationElemValue::Array(vec![0xFFFF_FFFF, 42]),
        ),
        ("a_u32", b'Q', AnnotationElemValue::Array(vec![11, 22, 33])),
        (
            "a_i64",
            b'R',
            AnnotationElemValue::Array64(vec![u64::MAX, 123_456_789]),
        ),
        (
            "a_u64",
            b'S',
            AnnotationElemValue::Array64(vec![0x1111_2222_3333_4444]),
        ),
        (
            "a_f32",
            b'T',
            AnnotationElemValue::Array(vec![3.25f32.to_bits()]),
        ),
        (
            "a_f64",
            b'U',
            AnnotationElemValue::Array64(vec![6.5f64.to_bits()]),
        ),
        (
            "a_str",
            b'V',
            AnnotationElemValue::EntityArray(vec![r_str_val.as_raw()]),
        ),
        (
            "a_cls",
            b'W',
            AnnotationElemValue::EntityArray(vec![r_ref_cls.as_raw(), r_ext_cls.as_raw()]),
        ),
        (
            "a_mth",
            b'X',
            AnnotationElemValue::EntityArray(vec![r_m.as_raw(), r_ext_m.as_raw()]),
        ),
        (
            "a_enm",
            b'Y',
            AnnotationElemValue::EntityArray(vec![r_field.as_raw(), r_ext_field.as_raw()]),
        ),
        (
            "a_ann",
            b'Z',
            AnnotationElemValue::EntityArray(vec![r_inner_ann.as_raw()]),
        ),
        (
            "a_mh",
            b'@',
            AnnotationElemValue::EntityArray(vec![r_mh_0.as_raw(), r_mh_8.as_raw()]),
        ),
    ];

    let mut r_ex_defs = Vec::with_capacity(elem_specs.len());
    for (ename, tag, val) in elem_specs {
        let nh = rb.add_string(ename);
        let cloned_val = match val {
            AnnotationElemValue::Scalar(v) => AnnotationElemValue::Scalar(*v),
            AnnotationElemValue::Scalar64(v) => AnnotationElemValue::Scalar64(*v),
            AnnotationElemValue::Array(v) => AnnotationElemValue::Array(v.clone()),
            AnnotationElemValue::Array64(v) => AnnotationElemValue::Array64(v.clone()),
            AnnotationElemValue::EntityRef(v) => AnnotationElemValue::EntityRef(*v),
            AnnotationElemValue::EntityArray(v) => AnnotationElemValue::EntityArray(v.clone()),
        };
        r_ex_defs.push(AnnotationElemDefEx {
            name: nh,
            tag: *tag,
            value: cloned_val,
        });
    }
    let r_rich_ann = rb.create_annotation_ex(r_ann_cls, &r_ex_defs);

    rb.class_add_annotation(r_global, r_rich_ann);
    rb.class_add_runtime_annotation(r_ref_cls, r_inner_ann);
    rb.class_add_type_annotation(r_ref_cls, r_inner_ann);
    rb.class_add_runtime_type_annotation(r_ref_cls, r_inner_ann);

    rb.method_add_annotation(r_m, r_rich_ann);
    rb.method_add_runtime_annotation(r_m, r_inner_ann);
    rb.field_add_annotation(r_field, r_inner_ann);
    rb.field_add_runtime_type_annotation(r_field, r_rich_ann);

    // Dual-bucket parameter annotations (compile-time on param 0, runtime on param 1)
    let p0 = rb.method_add_param(r_m, Type::Tagged);
    let p1 = rb.method_add_param_ex(r_m, ref_ty(), Some(r_ref_cls));
    assert_eq!(p0.as_raw(), 0);
    assert_eq!(p1.as_raw(), 1);
    rb.method_param_add_annotation(r_m, p0, r_inner_ann);
    rb.method_seal_param_annotations(r_m, false).unwrap();
    rb.method_param_add_runtime_annotation(r_m, p1, r_rich_ann);
    rb.method_seal_param_annotations(r_m, true).unwrap();

    let rust_bytes = rb.finalize().expect("Pure-Rust finalize");

    // --- C++ Oracle AbcBuilder ---
    let cpp_bytes = {
        let _guard = CPP_ORACLE_LOCK.lock().unwrap();
        // SAFETY: Valid C++ AbcBuilder FFI sequence; `backing_arrays` keeps array slices alive.
        unsafe {
            let b = sys::abc_builder_new();
            let c_sub = cstr("beta1");
            sys::abc_builder_set_api(b, 12, c_sub.as_ptr());
            let global = sys::abc_builder_add_global_class(b);
            sys::abc_builder_class_set_source_lang(b, global, sys::SourceLang_ECMASCRIPT);
            let c_ann = cstr("LMyAnn;");
            let c_ref = cstr("LRefType;");
            let c_ext = cstr("LExtRef;");
            let ann_cls = sys::abc_builder_add_class(b, c_ann.as_ptr());
            let ref_cls = sys::abc_builder_add_class(b, c_ref.as_ptr());
            let ext_cls = sys::abc_builder_add_foreign_class(b, c_ext.as_ptr());

            let c_f = cstr("ENUM_A");
            let c_ef = cstr("EXT_ENUM");
            let field = sys::abc_builder_class_add_field(
                b,
                ref_cls,
                c_f.as_ptr(),
                sys::Type_TypeId_I32,
                AccessFlags::PUBLIC.bits(),
            );
            let ext_field =
                sys::abc_builder_add_foreign_field(b, ext_cls, c_ef.as_ptr(), sys::Type_TypeId_I32);

            let p_args = [
                sys::AbcProtoParam {
                    type_id: sys::Type_TypeId_TAGGED,
                    class_handle: u32::MAX,
                },
                sys::AbcProtoParam {
                    type_id: sys::Type_TypeId_REFERENCE,
                    class_handle: ref_cls,
                },
            ];
            let proto = sys::abc_builder_create_proto_ex(
                b,
                sys::Type_TypeId_TAGGED,
                u32::MAX,
                p_args.as_ptr(),
                p_args.len() as u32,
            );
            let c_m = cstr("annotatedFn");
            let insn = [0x65u8];
            let m = sys::abc_builder_class_add_method_with_proto(
                b,
                global,
                c_m.as_ptr(),
                proto,
                AccessFlags::PUBLIC.bits(),
                insn.as_ptr(),
                1,
                1,
                2,
            );
            sys::abc_builder_method_set_source_lang(b, m, sys::SourceLang_ECMASCRIPT);
            let c_em = cstr("extTarget");
            let ext_m = sys::abc_builder_add_foreign_method(
                b,
                ext_cls,
                c_em.as_ptr(),
                proto,
                (AccessFlags::PUBLIC | AccessFlags::STATIC).bits(),
            );

            let c_la = cstr("ann_la");
            let la = sys::abc_builder_add_literal_array(b, c_la.as_ptr());
            sys::abc_builder_literal_array_add_u8(b, la, sys::LiteralTag_BOOL);
            sys::abc_builder_literal_array_add_bool(b, la, 1);
            sys::abc_builder_literal_array_add_u8(b, la, sys::LiteralTag_INTEGER);
            sys::abc_builder_literal_array_add_u32(b, la, 1024);
            sys::abc_builder_literal_array_add_u8(b, la, sys::LiteralTag_METHODAFFILIATE);
            sys::abc_builder_literal_array_add_u16(b, la, 3);

            let mh_0 = sys::abc_builder_create_method_handle(b, 0, field);
            let _mh_1 = sys::abc_builder_create_method_handle(b, 1, ext_field);
            let _mh_2 = sys::abc_builder_create_method_handle(b, 2, field);
            let _mh_3 = sys::abc_builder_create_method_handle(b, 3, ext_field);
            let _mh_4 = sys::abc_builder_create_method_handle(b, 4, m);
            let _mh_5 = sys::abc_builder_create_method_handle(b, 5, ext_m);
            let _mh_6 = sys::abc_builder_create_method_handle(b, 6, m);
            let _mh_7 = sys::abc_builder_create_method_handle(b, 7, ext_m);
            let mh_8 = sys::abc_builder_create_method_handle(b, 8, m);

            let c_sv = cstr("ann_str_payload");
            let str_val = sys::abc_builder_add_string(b, c_sv.as_ptr());
            let c_ik = cstr("inner_u32");
            let inner_key = sys::abc_builder_add_string(b, c_ik.as_ptr());
            let inner_def = [sys::AbcAnnotationElemDef {
                name_string_handle: inner_key,
                tag: b'6' as c_char,
                value: 0xCAFE_BABE,
            }];
            let inner_ann = sys::abc_builder_create_annotation(b, ann_cls, inner_def.as_ptr(), 1);
            assert_eq!(mh_0, r_mh_0.as_raw());
            assert_eq!(mh_8, r_mh_8.as_raw());
            assert_eq!(inner_ann, r_inner_ann.as_raw());

            let mut backing_arrays: Vec<Vec<u64>> = Vec::new();
            let mut ffi_defs: Vec<sys::AbcAnnotationElemDefEx> =
                Vec::with_capacity(elem_specs.len());
            for (ename, tag, val) in elem_specs {
                let cn = cstr(ename);
                let nh = sys::abc_builder_add_string(b, cn.as_ptr());
                match val {
                    AnnotationElemValue::Scalar(v) => ffi_defs.push(sys::AbcAnnotationElemDefEx {
                        name_string_handle: nh,
                        tag: *tag as c_char,
                        is_array: 0,
                        scalar_value: *v,
                        scalar_value_64: 0,
                        array_values: std::ptr::null(),
                        array_count: 0,
                    }),
                    AnnotationElemValue::Scalar64(v) => {
                        ffi_defs.push(sys::AbcAnnotationElemDefEx {
                            name_string_handle: nh,
                            tag: *tag as c_char,
                            is_array: 2,
                            scalar_value: 0,
                            scalar_value_64: *v,
                            array_values: std::ptr::null(),
                            array_count: 0,
                        })
                    }
                    AnnotationElemValue::EntityRef(v) => {
                        ffi_defs.push(sys::AbcAnnotationElemDefEx {
                            name_string_handle: nh,
                            tag: *tag as c_char,
                            is_array: 3,
                            scalar_value: *v,
                            scalar_value_64: 0,
                            array_values: std::ptr::null(),
                            array_count: 0,
                        })
                    }
                    AnnotationElemValue::Array(items) => {
                        backing_arrays.push(items.iter().map(|&x| u64::from(x)).collect());
                        let slice = backing_arrays.last().unwrap();
                        ffi_defs.push(sys::AbcAnnotationElemDefEx {
                            name_string_handle: nh,
                            tag: *tag as c_char,
                            is_array: 1,
                            scalar_value: 0,
                            scalar_value_64: 0,
                            array_values: slice.as_ptr(),
                            array_count: slice.len() as u32,
                        });
                    }
                    AnnotationElemValue::Array64(items) => {
                        backing_arrays.push(items.clone());
                        let slice = backing_arrays.last().unwrap();
                        ffi_defs.push(sys::AbcAnnotationElemDefEx {
                            name_string_handle: nh,
                            tag: *tag as c_char,
                            is_array: 1,
                            scalar_value: 0,
                            scalar_value_64: 0,
                            array_values: slice.as_ptr(),
                            array_count: slice.len() as u32,
                        });
                    }
                    AnnotationElemValue::EntityArray(items) => {
                        backing_arrays.push(items.iter().map(|&x| u64::from(x)).collect());
                        let slice = backing_arrays.last().unwrap();
                        ffi_defs.push(sys::AbcAnnotationElemDefEx {
                            name_string_handle: nh,
                            tag: *tag as c_char,
                            is_array: 4,
                            scalar_value: 0,
                            scalar_value_64: 0,
                            array_values: slice.as_ptr(),
                            array_count: slice.len() as u32,
                        });
                    }
                }
            }
            let _ = str_val;
            let rich_ann = sys::abc_builder_create_annotation_ex(
                b,
                ann_cls,
                ffi_defs.as_ptr(),
                ffi_defs.len() as u32,
            );

            sys::abc_builder_class_add_annotation(b, global, rich_ann);
            sys::abc_builder_class_add_runtime_annotation(b, ref_cls, inner_ann);
            sys::abc_builder_class_add_type_annotation(b, ref_cls, inner_ann);
            sys::abc_builder_class_add_runtime_type_annotation(b, ref_cls, inner_ann);

            sys::abc_builder_method_add_annotation(b, m, rich_ann);
            sys::abc_builder_method_add_runtime_annotation(b, m, inner_ann);
            sys::abc_builder_field_add_annotation(b, field, inner_ann);
            sys::abc_builder_field_add_runtime_type_annotation(b, field, rich_ann);

            assert_eq!(
                sys::abc_builder_method_add_param(b, m, sys::Type_TypeId_TAGGED),
                0
            );
            assert_eq!(
                sys::abc_builder_method_add_param_ex(b, m, sys::Type_TypeId_REFERENCE, ref_cls),
                1
            );
            sys::abc_builder_method_param_add_annotation(b, m, 0, inner_ann);
            assert_eq!(sys::abc_builder_method_seal_param_annotations(b, m, 0), 1);
            sys::abc_builder_method_param_add_runtime_annotation(b, m, 1, rich_ann);
            assert_eq!(sys::abc_builder_method_seal_param_annotations(b, m, 1), 1);

            let mut out_len = 0u32;
            let ptr = sys::abc_builder_finalize(b, &mut out_len);
            assert!(!ptr.is_null());
            let out = std::slice::from_raw_parts(ptr, out_len as usize).to_vec();
            sys::abc_builder_free(b);
            out
        }
    };

    assert_oracle_parity(
        "annotations_param_mh",
        &rust_bytes,
        &cpp_bytes,
        VerifyLevel::DecodeOnly,
    );
}

// ---------------------------------------------------------------------------
// 5. DebugInfo / LNP state machine, literal-array unique creation order vs.
//    lexicographical keys, ES ModuleData (all 5 tags), and ModuleRequestPhase
// ---------------------------------------------------------------------------

#[test]
fn oracle_debug_lnp_literal_order_and_module_records() {
    for &ver in &[[12u8, 0, 2, 0], [12, 0, 6, 0], [13, 0, 1, 0], [24, 0, 0, 0]] {
        let label = format!(
            "debug_lnp_module_v{}.{}.{}.{}",
            ver[0], ver[1], ver[2], ver[3]
        );

        // --- Pure-Rust Builder ---
        let mut rb = Builder::new();
        rb.set_file_version(Version::new(ver[0], ver[1], ver[2], ver[3]))
            .unwrap();
        let r_global = rb.add_global_class();
        rb.class_set_source_lang(r_global, SourceLang::EcmaScript);
        let r_mod_cls = rb.add_class("L_ESModuleRecord;");
        rb.class_set_access_flags(r_mod_cls, AccessFlags::PUBLIC);
        rb.class_set_source_lang(r_mod_cls, SourceLang::EcmaScript);

        let r_proto = rb.create_proto(Type::Tagged, &[Type::Tagged, Type::Tagged]);
        let code_bytes = [0x64u8, 0x64, 0x64, 0x64, 0x65];
        let r_m = rb.class_add_method(
            r_global,
            "func_main_0",
            r_proto,
            AccessFlags::PUBLIC | AccessFlags::STATIC,
            &code_bytes,
            3,
            2,
        );
        rb.method_set_source_lang(r_m, SourceLang::EcmaScript);

        // Create literal arrays with keys `"10"`, `"2"`, `"mod_blob"`, `"phase_blob"`:
        // `header.literalarray_idx` uses unique handle-creation order (`"10"` before `"2"`),
        // NOT lexicographical `BTreeMap` order!
        let r_la_10 = rb.add_literal_array("10");
        let r_la_2 = rb.add_literal_array("2");
        let r_s_lit = rb.add_string("lit_hello");
        rb.literal_array_add_u8(r_la_10, sys::LiteralTag_DOUBLE);
        rb.literal_array_add_u64(r_la_10, 3.125f64.to_bits());
        rb.literal_array_add_string(r_la_10, r_s_lit);
        rb.literal_array_add_method(r_la_10, r_m);
        rb.literal_array_add_literalarray(r_la_2, r_la_10);
        rb.literal_array_add_integer(r_la_2, 99);

        // ES ModuleData + ModuleRequestPhase literal arrays
        let r_req0 = rb.add_string("./dep_a.ets");
        let r_req1 = rb.add_string("./dep_b.ets");
        let r_imp_x = rb.add_string("x");
        let r_loc_x = rb.add_string("localX");
        let r_ns = rb.add_string("nsB");
        let r_exp_y = rb.add_string("y");
        let r_loc_y = rb.add_string("localY");
        let r_ind_z = rb.add_string("z");

        let r_la_mod = rb.add_literal_array("mod_blob");
        rb.literal_array_add_module_data(
            r_la_mod,
            &[r_req0, r_req1],
            &[
                ModuleRecordDef::RegularImport {
                    local_name: r_loc_x,
                    import_name: r_imp_x,
                    module_request_idx: 0,
                },
                ModuleRecordDef::NamespaceImport {
                    local_name: r_ns,
                    module_request_idx: 1,
                },
                ModuleRecordDef::LocalExport {
                    local_name: r_loc_y,
                    export_name: r_exp_y,
                },
                ModuleRecordDef::IndirectExport {
                    export_name: r_ind_z,
                    import_name: r_imp_x,
                    module_request_idx: 0,
                },
                ModuleRecordDef::StarExport {
                    module_request_idx: 1,
                },
            ],
        )
        .unwrap();

        let r_la_phase = rb.add_literal_array("phase_blob");
        rb.literal_array_add_module_request_phase(r_la_phase, &[0, 1])
            .unwrap();

        let r_f_mod = rb.class_add_field(
            r_mod_cls,
            "index.ets",
            Type::U32,
            AccessFlags::PUBLIC | AccessFlags::STATIC,
        );
        rb.field_set_value_literalarray(r_f_mod, r_la_mod).unwrap();
        let r_f_phase = rb.class_add_field(
            r_mod_cls,
            "moduleRequestPhaseIdx",
            Type::U32,
            AccessFlags::PUBLIC | AccessFlags::STATIC,
        );
        rb.field_set_value_literalarray(r_f_phase, r_la_phase)
            .unwrap();

        // Rich LNP + DebugInfo sequence
        let r_lnp = rb.create_lnp();
        let r_dbg = rb.create_debug_info(r_lnp, 10);
        let r_p0 = rb.add_string("arg0");
        let r_p1 = rb.add_string("arg1");
        rb.debug_add_param(r_dbg, r_p0);
        rb.debug_add_param(r_dbg, r_p1);

        let r_file = rb.add_string("index.ets");
        let r_src = rb.add_string("export let y = 1;\n");
        let r_vname = rb.add_string("tmp");
        let r_vtype = rb.add_string("any");
        let r_vsig = rb.add_string("Lstd/core/Object;");

        rb.lnp_emit_set_file(r_lnp, r_dbg, r_file);
        rb.lnp_emit_set_source_code(r_lnp, r_dbg, r_src);
        rb.lnp_emit_column(r_lnp, r_dbg, 0, 4);
        rb.lnp_emit_start_local(r_lnp, r_dbg, 0, r_vname, r_vtype);
        // Compact special opcode (`line_inc` in `-4..=10`, `pc_inc < 16`):
        rb.lnp_emit_special_opcode(r_lnp, r_dbg, 1, 3);
        // Out-of-range special opcode (`line_inc = -5` -> fallback ADVANCE_PC + ADVANCE_LINE + special(0,0)):
        rb.lnp_emit_special_opcode(r_lnp, r_dbg, 1, -5);
        rb.lnp_emit_start_local_extended(r_lnp, r_dbg, 1, r_vname, r_vtype, r_vsig);
        rb.lnp_emit_column(r_lnp, r_dbg, 1, 18);
        rb.lnp_emit_end_local(r_lnp, 0);
        rb.lnp_emit_advance_pc(r_lnp, r_dbg, 1);
        rb.lnp_emit_advance_line(r_lnp, r_dbg, 25);
        rb.lnp_emit_end_local(r_lnp, 1);
        rb.lnp_emit_end(r_lnp);
        rb.method_set_debug_info(r_m, r_dbg);

        let rust_bytes = rb.finalize().expect("Pure-Rust finalize");

        // --- C++ Oracle AbcBuilder ---
        let cpp_bytes = {
            let _guard = CPP_ORACLE_LOCK.lock().unwrap();
            // SAFETY: Valid C++ AbcBuilder FFI sequence.
            unsafe {
                let b = sys::abc_builder_new();
                assert_eq!(sys::abc_builder_set_file_version(b, ver.as_ptr()), 1);
                let global = sys::abc_builder_add_global_class(b);
                sys::abc_builder_class_set_source_lang(b, global, sys::SourceLang_ECMASCRIPT);
                let c_mod = cstr("L_ESModuleRecord;");
                let mod_cls = sys::abc_builder_add_class(b, c_mod.as_ptr());
                sys::abc_builder_class_set_access_flags(b, mod_cls, AccessFlags::PUBLIC.bits());
                sys::abc_builder_class_set_source_lang(b, mod_cls, sys::SourceLang_ECMASCRIPT);

                let p_args = [sys::Type_TypeId_TAGGED, sys::Type_TypeId_TAGGED];
                let proto =
                    sys::abc_builder_create_proto(b, sys::Type_TypeId_TAGGED, p_args.as_ptr(), 2);
                let c_main = cstr("func_main_0");
                let m = sys::abc_builder_class_add_method_with_proto(
                    b,
                    global,
                    c_main.as_ptr(),
                    proto,
                    (AccessFlags::PUBLIC | AccessFlags::STATIC).bits(),
                    code_bytes.as_ptr(),
                    code_bytes.len() as u32,
                    3,
                    2,
                );
                sys::abc_builder_method_set_source_lang(b, m, sys::SourceLang_ECMASCRIPT);

                let c_10 = cstr("10");
                let c_2 = cstr("2");
                let la_10 = sys::abc_builder_add_literal_array(b, c_10.as_ptr());
                let la_2 = sys::abc_builder_add_literal_array(b, c_2.as_ptr());
                let c_slit = cstr("lit_hello");
                let s_lit = sys::abc_builder_add_string(b, c_slit.as_ptr());
                sys::abc_builder_literal_array_add_u8(b, la_10, sys::LiteralTag_DOUBLE);
                sys::abc_builder_literal_array_add_u64(b, la_10, 3.125f64.to_bits());
                sys::abc_builder_literal_array_add_u8(b, la_10, sys::LiteralTag_STRING);
                sys::abc_builder_literal_array_add_string(b, la_10, s_lit);
                sys::abc_builder_literal_array_add_u8(b, la_10, sys::LiteralTag_METHOD);
                sys::abc_builder_literal_array_add_method(b, la_10, m);
                sys::abc_builder_literal_array_add_u8(b, la_2, sys::LiteralTag_LITERALARRAY);
                sys::abc_builder_literal_array_add_literalarray(b, la_2, la_10);
                sys::abc_builder_literal_array_add_u8(b, la_2, sys::LiteralTag_INTEGER);
                sys::abc_builder_literal_array_add_u32(b, la_2, 99);

                let c_r0 = cstr("./dep_a.ets");
                let c_r1 = cstr("./dep_b.ets");
                let c_ix = cstr("x");
                let c_lx = cstr("localX");
                let c_ns = cstr("nsB");
                let c_ey = cstr("y");
                let c_ly = cstr("localY");
                let c_iz = cstr("z");
                let req0 = sys::abc_builder_add_string(b, c_r0.as_ptr());
                let req1 = sys::abc_builder_add_string(b, c_r1.as_ptr());
                let imp_x = sys::abc_builder_add_string(b, c_ix.as_ptr());
                let loc_x = sys::abc_builder_add_string(b, c_lx.as_ptr());
                let ns = sys::abc_builder_add_string(b, c_ns.as_ptr());
                let exp_y = sys::abc_builder_add_string(b, c_ey.as_ptr());
                let loc_y = sys::abc_builder_add_string(b, c_ly.as_ptr());
                let ind_z = sys::abc_builder_add_string(b, c_iz.as_ptr());

                let c_mod_blob = cstr("mod_blob");
                let la_mod = sys::abc_builder_add_literal_array(b, c_mod_blob.as_ptr());
                let reqs = [req0, req1];
                let recs = [
                    sys::AbcModuleRecordDef {
                        tag: sys::ModuleTag_REGULAR_IMPORT,
                        export_name_handle: u32::MAX,
                        module_request_idx: 0,
                        import_name_handle: imp_x,
                        local_name_handle: loc_x,
                    },
                    sys::AbcModuleRecordDef {
                        tag: sys::ModuleTag_NAMESPACE_IMPORT,
                        export_name_handle: u32::MAX,
                        module_request_idx: 1,
                        import_name_handle: u32::MAX,
                        local_name_handle: ns,
                    },
                    sys::AbcModuleRecordDef {
                        tag: sys::ModuleTag_LOCAL_EXPORT,
                        export_name_handle: exp_y,
                        module_request_idx: 0,
                        import_name_handle: u32::MAX,
                        local_name_handle: loc_y,
                    },
                    sys::AbcModuleRecordDef {
                        tag: sys::ModuleTag_INDIRECT_EXPORT,
                        export_name_handle: ind_z,
                        module_request_idx: 0,
                        import_name_handle: imp_x,
                        local_name_handle: u32::MAX,
                    },
                    sys::AbcModuleRecordDef {
                        tag: sys::ModuleTag_STAR_EXPORT,
                        export_name_handle: u32::MAX,
                        module_request_idx: 1,
                        import_name_handle: u32::MAX,
                        local_name_handle: u32::MAX,
                    },
                ];
                assert_eq!(
                    sys::abc_builder_literal_array_add_module_data(
                        b,
                        la_mod,
                        reqs.as_ptr(),
                        reqs.len() as u32,
                        recs.as_ptr(),
                        recs.len() as u32,
                    ),
                    0
                );

                let c_phase_blob = cstr("phase_blob");
                let la_phase = sys::abc_builder_add_literal_array(b, c_phase_blob.as_ptr());
                let phases = [0u8, 1u8];
                assert_eq!(
                    sys::abc_builder_literal_array_add_module_request_phase(
                        b,
                        la_phase,
                        phases.as_ptr(),
                        phases.len() as u32,
                    ),
                    0
                );

                let c_fmod = cstr("index.ets");
                let f_mod = sys::abc_builder_class_add_field(
                    b,
                    mod_cls,
                    c_fmod.as_ptr(),
                    sys::Type_TypeId_U32,
                    (AccessFlags::PUBLIC | AccessFlags::STATIC).bits(),
                );
                assert_eq!(
                    sys::abc_builder_field_set_value_literalarray(b, f_mod, la_mod),
                    0
                );
                let c_fphase = cstr("moduleRequestPhaseIdx");
                let f_phase = sys::abc_builder_class_add_field(
                    b,
                    mod_cls,
                    c_fphase.as_ptr(),
                    sys::Type_TypeId_U32,
                    (AccessFlags::PUBLIC | AccessFlags::STATIC).bits(),
                );
                assert_eq!(
                    sys::abc_builder_field_set_value_literalarray(b, f_phase, la_phase),
                    0
                );

                let lnp = sys::abc_builder_create_lnp(b);
                let dbg = sys::abc_builder_create_debug_info(b, lnp, 10);
                let c_p0 = cstr("arg0");
                let c_p1 = cstr("arg1");
                let p0 = sys::abc_builder_add_string(b, c_p0.as_ptr());
                let p1 = sys::abc_builder_add_string(b, c_p1.as_ptr());
                sys::abc_builder_debug_add_param(b, dbg, p0);
                sys::abc_builder_debug_add_param(b, dbg, p1);

                let c_file = cstr("index.ets");
                let c_src = cstr("export let y = 1;\n");
                let c_vn = cstr("tmp");
                let c_vt = cstr("any");
                let c_vs = cstr("Lstd/core/Object;");
                let file_h = sys::abc_builder_add_string(b, c_file.as_ptr());
                let src_h = sys::abc_builder_add_string(b, c_src.as_ptr());
                let vn_h = sys::abc_builder_add_string(b, c_vn.as_ptr());
                let vt_h = sys::abc_builder_add_string(b, c_vt.as_ptr());
                let vs_h = sys::abc_builder_add_string(b, c_vs.as_ptr());

                sys::abc_builder_lnp_emit_set_file(b, lnp, dbg, file_h);
                sys::abc_builder_lnp_emit_set_source_code(b, lnp, dbg, src_h);
                sys::abc_builder_lnp_emit_column(b, lnp, dbg, 0, 4);
                sys::abc_builder_lnp_emit_start_local(b, lnp, dbg, 0, vn_h, vt_h);
                sys::abc_builder_lnp_emit_special_opcode(b, lnp, dbg, 1, 3);
                sys::abc_builder_lnp_emit_special_opcode(b, lnp, dbg, 1, -5);
                sys::abc_builder_lnp_emit_start_local_extended(b, lnp, dbg, 1, vn_h, vt_h, vs_h);
                sys::abc_builder_lnp_emit_column(b, lnp, dbg, 1, 18);
                sys::abc_builder_lnp_emit_end_local(b, lnp, 0);
                sys::abc_builder_lnp_emit_advance_pc(b, lnp, dbg, 1);
                sys::abc_builder_lnp_emit_advance_line(b, lnp, dbg, 25);
                sys::abc_builder_lnp_emit_end_local(b, lnp, 1);
                sys::abc_builder_lnp_emit_end(b, lnp);
                sys::abc_builder_method_set_debug_info(b, m, dbg);

                let mut out_len = 0u32;
                let ptr = sys::abc_builder_finalize(b, &mut out_len);
                assert!(!ptr.is_null());
                let out = std::slice::from_raw_parts(ptr, out_len as usize).to_vec();
                sys::abc_builder_free(b);
                out
            }
        };

        assert_oracle_parity(
            &label,
            &rust_bytes,
            &cpp_bytes,
            VerifyLevel::DecodeAndReencode,
        );
    }
}

// ---------------------------------------------------------------------------
// 6. Deduplication passes (`deduplicate_code_and_debug_info`,
//    `deduplicate_annotations`, `deduplicate`) & double-`finalize()` idempotency
// ---------------------------------------------------------------------------

#[test]
fn oracle_deduplication_and_double_finalize_idempotency() {
    for mode in 0..3 {
        let label = format!("dedup_mode_{mode}");

        let mut rb = Builder::new();
        rb.set_api(12, "beta1");
        let r_cls_a = rb.add_class("LA;");
        let r_cls_b = rb.add_class("LB;");
        let r_ann_cls = rb.add_class("LDedupAnn;");
        rb.class_set_source_lang(r_cls_a, SourceLang::EcmaScript);
        rb.class_set_source_lang(r_cls_b, SourceLang::EcmaScript);
        let r_proto = rb.create_proto(Type::Tagged, &[]);

        let r_key = rb.add_string("arr");
        let mk_dup_ann = |rb: &mut Builder| {
            rb.create_annotation_ex(
                r_ann_cls,
                &[AnnotationElemDefEx {
                    name: r_key,
                    tag: b'Q',
                    value: AnnotationElemValue::Array(vec![100, 200, 300]),
                }],
            )
        };

        let r_ann1 = mk_dup_ann(&mut rb);
        let r_ann2 = mk_dup_ann(&mut rb);
        let r_ann3 = mk_dup_ann(&mut rb);
        rb.class_add_annotation(r_cls_a, r_ann1);
        rb.class_add_annotation(r_cls_b, r_ann2);

        let r_f1 = rb.class_add_field(r_cls_a, "f1", Type::I32, AccessFlags::PUBLIC);
        rb.field_add_annotation(r_f1, r_ann3);

        let r_file = rb.add_string("dup.ets");
        for (cls, mname, start_line) in [
            (r_cls_a, "m1", 20u32),
            (r_cls_a, "m2", 20u32), // identical DebugInfo + identical LNP
            (r_cls_b, "m3", 50u32), // distinct DebugInfo line_number, identical LNP!
        ] {
            let m = rb.class_add_method(
                cls,
                mname,
                r_proto,
                AccessFlags::PUBLIC,
                &[0x64, 0x65],
                1,
                0,
            );
            rb.method_set_source_lang(m, SourceLang::EcmaScript);
            let ann = mk_dup_ann(&mut rb);
            rb.method_add_annotation(m, ann);

            let lnp = rb.create_lnp();
            let dbg = rb.create_debug_info(lnp, start_line);
            rb.lnp_emit_set_file(lnp, dbg, r_file);
            rb.lnp_emit_special_opcode(lnp, dbg, 1, 2);
            rb.lnp_emit_end(lnp);
            rb.method_set_debug_info(m, dbg);
        }

        match mode {
            0 => rb.deduplicate_code_and_debug_info(),
            1 => rb.deduplicate_annotations(),
            _ => rb.deduplicate(),
        }
        let rust_first = rb.finalize().unwrap();
        let rust_second = rb.finalize().unwrap();
        assert_eq!(
            rust_first, rust_second,
            "{label}: double finalize must be idempotent"
        );

        // Mutate after finalize and finalize a 3rd time!
        let r_extra = rb.class_add_method(
            r_cls_b,
            "postFinalize",
            r_proto,
            AccessFlags::PUBLIC,
            &[0x65],
            1,
            0,
        );
        rb.method_set_source_lang(r_extra, SourceLang::EcmaScript);
        let rust_third = rb.finalize().unwrap();

        // --- C++ Oracle AbcBuilder ---
        let (cpp_first, cpp_third) = {
            let _guard = CPP_ORACLE_LOCK.lock().unwrap();
            // SAFETY: Valid C++ AbcBuilder FFI sequence.
            unsafe {
                let b = sys::abc_builder_new();
                let c_sub = cstr("beta1");
                sys::abc_builder_set_api(b, 12, c_sub.as_ptr());
                let ca = cstr("LA;");
                let cb = cstr("LB;");
                let cann = cstr("LDedupAnn;");
                let cls_a = sys::abc_builder_add_class(b, ca.as_ptr());
                let cls_b = sys::abc_builder_add_class(b, cb.as_ptr());
                let ann_cls = sys::abc_builder_add_class(b, cann.as_ptr());
                sys::abc_builder_class_set_source_lang(b, cls_a, sys::SourceLang_ECMASCRIPT);
                sys::abc_builder_class_set_source_lang(b, cls_b, sys::SourceLang_ECMASCRIPT);
                let proto =
                    sys::abc_builder_create_proto(b, sys::Type_TypeId_TAGGED, std::ptr::null(), 0);

                let c_key = cstr("arr");
                let key = sys::abc_builder_add_string(b, c_key.as_ptr());
                let arr_vals = [100u64, 200, 300];
                let mk_cpp_ann = || {
                    let def = [sys::AbcAnnotationElemDefEx {
                        name_string_handle: key,
                        tag: b'Q' as c_char,
                        is_array: 1,
                        scalar_value: 0,
                        scalar_value_64: 0,
                        array_values: arr_vals.as_ptr(),
                        array_count: arr_vals.len() as u32,
                    }];
                    sys::abc_builder_create_annotation_ex(b, ann_cls, def.as_ptr(), 1)
                };

                let ann1 = mk_cpp_ann();
                let ann2 = mk_cpp_ann();
                let ann3 = mk_cpp_ann();
                sys::abc_builder_class_add_annotation(b, cls_a, ann1);
                sys::abc_builder_class_add_annotation(b, cls_b, ann2);

                let cf1 = cstr("f1");
                let f1 = sys::abc_builder_class_add_field(
                    b,
                    cls_a,
                    cf1.as_ptr(),
                    sys::Type_TypeId_I32,
                    AccessFlags::PUBLIC.bits(),
                );
                sys::abc_builder_field_add_annotation(b, f1, ann3);

                let cfile = cstr("dup.ets");
                let file_h = sys::abc_builder_add_string(b, cfile.as_ptr());
                let insns = [0x64u8, 0x65];
                for (cls, mname, start_line) in [
                    (cls_a, "m1", 20u32),
                    (cls_a, "m2", 20u32),
                    (cls_b, "m3", 50u32),
                ] {
                    let cm = cstr(mname);
                    let m = sys::abc_builder_class_add_method_with_proto(
                        b,
                        cls,
                        cm.as_ptr(),
                        proto,
                        AccessFlags::PUBLIC.bits(),
                        insns.as_ptr(),
                        2,
                        1,
                        0,
                    );
                    sys::abc_builder_method_set_source_lang(b, m, sys::SourceLang_ECMASCRIPT);
                    let ann = mk_cpp_ann();
                    sys::abc_builder_method_add_annotation(b, m, ann);

                    let lnp = sys::abc_builder_create_lnp(b);
                    let dbg = sys::abc_builder_create_debug_info(b, lnp, start_line);
                    sys::abc_builder_lnp_emit_set_file(b, lnp, dbg, file_h);
                    sys::abc_builder_lnp_emit_special_opcode(b, lnp, dbg, 1, 2);
                    sys::abc_builder_lnp_emit_end(b, lnp);
                    sys::abc_builder_method_set_debug_info(b, m, dbg);
                }

                match mode {
                    0 => sys::abc_builder_deduplicate_code_and_debug_info(b),
                    1 => sys::abc_builder_deduplicate_annotations(b),
                    _ => sys::abc_builder_deduplicate(b),
                }

                let mut len1 = 0u32;
                let ptr1 = sys::abc_builder_finalize(b, &mut len1);
                assert!(!ptr1.is_null());
                let first = std::slice::from_raw_parts(ptr1, len1 as usize).to_vec();

                let mut len2 = 0u32;
                let ptr2 = sys::abc_builder_finalize(b, &mut len2);
                assert!(!ptr2.is_null());
                let second = std::slice::from_raw_parts(ptr2, len2 as usize).to_vec();
                assert_eq!(first, second);

                let c_post = cstr("postFinalize");
                let one_ret = [0x65u8];
                let extra = sys::abc_builder_class_add_method_with_proto(
                    b,
                    cls_b,
                    c_post.as_ptr(),
                    proto,
                    AccessFlags::PUBLIC.bits(),
                    one_ret.as_ptr(),
                    1,
                    1,
                    0,
                );
                sys::abc_builder_method_set_source_lang(b, extra, sys::SourceLang_ECMASCRIPT);

                let mut len3 = 0u32;
                let ptr3 = sys::abc_builder_finalize(b, &mut len3);
                assert!(!ptr3.is_null());
                let third = std::slice::from_raw_parts(ptr3, len3 as usize).to_vec();

                sys::abc_builder_free(b);
                (first, third)
            }
        };

        assert_oracle_parity(
            &format!("{label}_first"),
            &rust_first,
            &cpp_first,
            VerifyLevel::DecodeAndReencode,
        );
        assert_oracle_parity(
            &format!("{label}_third"),
            &rust_third,
            &cpp_third,
            VerifyLevel::DecodeAndReencode,
        );
    }
}

// ---------------------------------------------------------------------------
// 7. Multi-`IndexHeader` region splitting (`> 65,534` entries in
//    `METHOD_STRING_LITERAL`) + `SetHeaderIndex(1)` high-word method flags
// ---------------------------------------------------------------------------

#[test]
fn oracle_multi_index_header_region_splitting_over_65534() {
    // 36,000 strings referenced by class `LA;`::`m0` + 34,000 distinct strings
    // referenced by class `LB;`::`m1` = 70,000 `METHOD_STRING_LITERAL` entries
    // (`> MAX_INDEX_16 = 65,534`), forcing `IndexSection` to split into 2
    // `IndexHeader`s and setting `header_index = 1` on `LB::m1`!
    const N_A: usize = 36_000;
    const N_B: usize = 34_000;

    let placeholder = EntityId(u16::MAX as u32);
    let mut bcs_a = Vec::with_capacity(N_A + 1);
    for _ in 0..N_A {
        bcs_a.push(Bytecode::LdaStr(placeholder));
    }
    bcs_a.push(Bytecode::Returnundefined);
    let (code_a, offs_a) = erek_abc_isa::encode(&bcs_a).expect("encode m0");

    let mut bcs_b = Vec::with_capacity(N_B + 1);
    for _ in 0..N_B {
        bcs_b.push(Bytecode::LdaStr(placeholder));
    }
    bcs_b.push(Bytecode::Returnundefined);
    let (code_b, offs_b) = erek_abc_isa::encode(&bcs_b).expect("encode m1");

    // Pre-build CStrings once so both builders consume identical string bytes fast.
    let total = N_A + N_B;
    let mut cstrings = Vec::with_capacity(total);
    for i in 0..total {
        cstrings.push(cstr(&format!("s_{i:05}")));
    }

    // --- Pure-Rust Builder ---
    let mut rb = Builder::new();
    rb.set_api(12, "beta1");
    let r_cls_a = rb.add_class("LA;");
    let r_cls_b = rb.add_class("LB;");
    rb.class_set_source_lang(r_cls_a, SourceLang::EcmaScript);
    rb.class_set_source_lang(r_cls_b, SourceLang::EcmaScript);
    let r_proto = rb.create_proto(Type::Tagged, &[]);
    let r_m0 = rb.class_add_method(r_cls_a, "m0", r_proto, AccessFlags::PUBLIC, &code_a, 1, 0);
    let r_m1 = rb.class_add_method(r_cls_b, "m1", r_proto, AccessFlags::PUBLIC, &code_b, 1, 0);
    rb.method_set_source_lang(r_m0, SourceLang::EcmaScript);
    rb.method_set_source_lang(r_m1, SourceLang::EcmaScript);

    for i in 0..N_A {
        let sh = rb.add_string(cstrings[i].to_str().unwrap());
        rb.relocate_code_id(r_m0, offs_a[i], 0, CodeEntity::String(sh))
            .unwrap();
    }
    for i in 0..N_B {
        let sh = rb.add_string(cstrings[N_A + i].to_str().unwrap());
        rb.relocate_code_id(r_m1, offs_b[i], 0, CodeEntity::String(sh))
            .unwrap();
    }
    let rust_bytes = rb.finalize().expect("Pure-Rust multi-index finalize");

    // Header offset 52..56 is `num_indexes`: verify 2 `IndexHeader`s were emitted!
    let num_indexes = u32::from_le_bytes(rust_bytes[52..56].try_into().unwrap());
    assert_eq!(
        num_indexes, 2,
        "70,000 strings must split into 2 IndexHeaders"
    );

    // --- C++ Oracle AbcBuilder ---
    let cpp_bytes = {
        let _guard = CPP_ORACLE_LOCK.lock().unwrap();
        // SAFETY: Valid C++ AbcBuilder FFI sequence.
        unsafe {
            let b = sys::abc_builder_new();
            let c_sub = cstr("beta1");
            sys::abc_builder_set_api(b, 12, c_sub.as_ptr());
            let ca = cstr("LA;");
            let cb = cstr("LB;");
            let cls_a = sys::abc_builder_add_class(b, ca.as_ptr());
            let cls_b = sys::abc_builder_add_class(b, cb.as_ptr());
            sys::abc_builder_class_set_source_lang(b, cls_a, sys::SourceLang_ECMASCRIPT);
            sys::abc_builder_class_set_source_lang(b, cls_b, sys::SourceLang_ECMASCRIPT);
            let proto =
                sys::abc_builder_create_proto(b, sys::Type_TypeId_TAGGED, std::ptr::null(), 0);
            let cm0 = cstr("m0");
            let cm1 = cstr("m1");
            let m0 = sys::abc_builder_class_add_method_with_proto(
                b,
                cls_a,
                cm0.as_ptr(),
                proto,
                AccessFlags::PUBLIC.bits(),
                code_a.as_ptr(),
                code_a.len() as u32,
                1,
                0,
            );
            let m1 = sys::abc_builder_class_add_method_with_proto(
                b,
                cls_b,
                cm1.as_ptr(),
                proto,
                AccessFlags::PUBLIC.bits(),
                code_b.as_ptr(),
                code_b.len() as u32,
                1,
                0,
            );
            sys::abc_builder_method_set_source_lang(b, m0, sys::SourceLang_ECMASCRIPT);
            sys::abc_builder_method_set_source_lang(b, m1, sys::SourceLang_ECMASCRIPT);

            for i in 0..N_A {
                let sh = sys::abc_builder_add_string(b, cstrings[i].as_ptr());
                assert_eq!(
                    sys::abc_builder_relocate_code_id(
                        b,
                        m0,
                        offs_a[i],
                        0,
                        sys::AbcCodeEntityKind_ABC_CODE_STRING,
                        sh,
                    ),
                    1
                );
            }
            for i in 0..N_B {
                let sh = sys::abc_builder_add_string(b, cstrings[N_A + i].as_ptr());
                assert_eq!(
                    sys::abc_builder_relocate_code_id(
                        b,
                        m1,
                        offs_b[i],
                        0,
                        sys::AbcCodeEntityKind_ABC_CODE_STRING,
                        sh,
                    ),
                    1
                );
            }

            let mut out_len = 0u32;
            let ptr = sys::abc_builder_finalize_with_code_ids(
                b,
                &mut out_len,
                Some(ffi_relocate_code_id),
            );
            assert!(!ptr.is_null());
            let out = std::slice::from_raw_parts(ptr, out_len as usize).to_vec();
            sys::abc_builder_free(b);
            out
        }
    };

    assert_oracle_parity(
        "multi_index_header_70k",
        &rust_bytes,
        &cpp_bytes,
        VerifyLevel::DecodeAndReencode,
    );
}

// ---------------------------------------------------------------------------
// 8. Corpus-wide 7,435-fixture Pure-Rust `encode` -> C++ `abc_file_open` gate
// ---------------------------------------------------------------------------

#[derive(serde::Deserialize)]
struct CorpusRow {
    abc: String,
}

#[test]
#[ignore = "requires hydrated exports/corpus/index.jsonl"]
fn corpus_all_7435_abc_pure_rust_encode_validated_by_cpp_reader() {
    use rayon::prelude::*;
    use std::path::{Path, PathBuf};

    let corpus_root = std::env::var_os("EREK_CORPUS_ROOT")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../../..")
                .join("exports/corpus")
        });
    let index_path = corpus_root.join("index.jsonl");
    assert!(
        index_path.is_file(),
        "corpus index missing at {}",
        index_path.display()
    );

    let raw_index = std::fs::read_to_string(&index_path).expect("read index.jsonl");
    let rows: Vec<CorpusRow> = raw_index
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("parse CorpusRow"))
        .collect();
    assert_eq!(
        rows.len(),
        7_435,
        "expected 7,435 corpus rows, got {}",
        rows.len()
    );

    rows.par_iter().for_each(|row| {
        let abc_path = corpus_root.join(&row.abc);
        let orig = std::fs::read(&abc_path).unwrap_or_else(|e| panic!("read {}: {e}", row.abc));
        let model = decode(&orig).unwrap_or_else(|e| panic!("decode {}: {e}", row.abc));
        let encoded = encode_with_options(&model, EncodeOptions { verify: false })
            .unwrap_or_else(|e| panic!("Pure-Rust encode {}: {e}", row.abc));
        assert!(
            validate_checksum(&encoded),
            "{}: Adler-32 checksum invalid",
            row.abc
        );

        // Validate every Pure-Rust-written `.abc` through C++ `libpandafile` (`abc_file_open`)!
        // SAFETY: `encoded` outlives `fh` and all C++ queries below.
        unsafe {
            let fh = sys::abc_file_open(encoded.as_ptr(), encoded.len());
            assert!(
                !fh.is_null(),
                "{}: C++ abc_file_open rejected Pure-Rust encoded output",
                row.abc
            );
            assert_eq!(
                sys::abc_file_validate_checksum(fh),
                1,
                "{}: C++ abc_file_validate_checksum rejected output",
                row.abc
            );
            let cpp_classes = sys::abc_file_num_classes(fh) as usize;
            assert_eq!(
                cpp_classes,
                model.classes.len(),
                "{}: C++ class count mismatch after Pure-Rust encode",
                row.abc
            );
            let mut cpp_ver = [0u8; 4];
            sys::abc_file_version(fh, cpp_ver.as_mut_ptr());
            assert_eq!(
                &cpp_ver,
                model.version.as_bytes(),
                "{}: C++ header version mismatch",
                row.abc
            );
            sys::abc_file_close(fh);
        }
    });
}
