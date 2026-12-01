//! C++17 `libpandafile` differential reader oracle suite (`ADR-23`, `ADR-25`, `#49`, `#108`).

use std::collections::BTreeMap;
use std::ffi::{CStr, c_void};
use std::path::PathBuf;
use std::sync::Arc;

use erek_abc_file::{
    AccessFlags, AnnotationElemDefEx, AnnotationElemValue, AnnotationValue, Builder, CatchBlockDef,
    CodeEntity, ES_MODULE_RECORD_DESCRIPTOR, ES_SCOPE_NAMES_RECORD_DESCRIPTOR, FieldValue,
    FileType, FunctionKind, JSON_FILE_CONTENT_FIELD, MODULE_RECORD_IDX_FIELD,
    MODULE_REQUEST_PHASE_FIELD, ModuleRecord, ModuleRecordDef, SCOPE_NAMES_FIELD, SourceLang,
    StringId, TYPE_SUMMARY_OFFSET_FIELD, Type, Version, adler32_abc, decode, decode_lazy,
    file_type, inspect_summary, validate_checksum,
};
use erek_abc_file_sys as sys;
use erek_abc_isa::{Bytecode, EntityId, Imm, Reg, insn};

// ===========================================================================
// 1. Differential Oracle vs. `erek-abc-file-sys` (`abc_file_open`)
// ===========================================================================

/// Synthesize a rich API-12 `.abc` exercising foreign + local classes, super/interfaces,
/// typed & metadata fields, nested annotations + `MethodHandle`, try/catch blocks,
/// DWARF/LNP debug info (lines, columns, locals, params, source file/code), nested
/// literal arrays, ES module records + phase flags, and lone-surrogate raw MUTF-8 strings.
fn build_rich_api12_fixture(include_foreign_call_operand: bool) -> Vec<u8> {
    let mut b = Builder::new();
    b.set_api(12, "beta1");

    // Foreign class, method, and field.
    let foreign_cls = b.add_foreign_class("LForeignPkg/ExtBase;");
    let empty_proto = b.create_proto(Type::Tagged, &[]);
    let foreign_fn = b.add_foreign_method(
        foreign_cls,
        "extHelper",
        empty_proto,
        AccessFlags::PUBLIC | AccessFlags::STATIC,
    );
    let _foreign_fld = b.add_foreign_field(foreign_cls, "extField", Type::I32);

    // Local hierarchy: LBase;, LIfc;, LDerived;.
    let base_cls = b.add_class("LBase;");
    b.class_set_source_lang(base_cls, SourceLang::EcmaScript);
    b.class_set_access_flags(base_cls, AccessFlags::PUBLIC);

    let ifc_cls = b.add_class("LIfc;");
    b.class_set_source_lang(ifc_cls, SourceLang::EcmaScript);
    b.class_set_access_flags(ifc_cls, AccessFlags::PUBLIC | AccessFlags::INTERFACE);

    let derived_cls = b.add_class("LDerived;");
    b.class_set_source_lang(derived_cls, SourceLang::EcmaScript);
    b.class_set_access_flags(derived_cls, AccessFlags::PUBLIC);
    b.class_set_super_class(derived_cls, base_cls);
    b.class_add_interface(derived_cls, ifc_cls);
    let src_file_str = b.add_string("derived.ts");
    b.class_set_source_file(derived_cls, src_file_str);

    // Typed fields on LDerived;.
    let f_i32 = b.class_add_field(derived_cls, "count", Type::I32, AccessFlags::PUBLIC);
    b.field_set_value_i32(f_i32, -42);
    let f_i64 = b.class_add_field(derived_cls, "stamp", Type::I64, AccessFlags::PUBLIC);
    b.field_set_value_i64(f_i64, 0x0123_4567_89AB_CDEF);
    let f_f32 = b.class_add_field(derived_cls, "ratio", Type::F32, AccessFlags::PUBLIC);
    b.field_set_value_f32(f_f32, 1.5);
    let f_f64 = b.class_add_field(derived_cls, "pi", Type::F64, AccessFlags::PUBLIC);
    b.field_set_value_f64(f_f64, 3.125);
    let json_str = b.add_string("{\"ok\":true}");
    let f_json = b.class_add_field(
        derived_cls,
        JSON_FILE_CONTENT_FIELD,
        Type::U32,
        AccessFlags::STATIC,
    );
    b.field_set_value_string(f_json, json_str)
        .expect("json string field");

    // Lone-surrogate raw MUTF-8 string (unpaired U+D800: ED A0 80).
    let lone_surrogate = b
        .add_string_mutf8(&[0xED, 0xA0, 0x80])
        .expect("lone surrogate MUTF-8");

    // Nested literal arrays: child_la referenced inside parent_la.
    let child_la = b.add_literal_array("child_lit");
    b.literal_array_add_integer(child_la, 777);
    b.literal_array_add_string(child_la, lone_surrogate);

    let parent_la = b.add_literal_array("parent_lit");
    b.literal_array_add_bool(parent_la, true);
    b.literal_array_add_literalarray(parent_la, child_la);

    // Type-summary literal array on L_GLOBAL;.
    let global_cls = b.add_global_class();
    b.class_set_source_lang(global_cls, SourceLang::EcmaScript);
    let ts_la = b.add_literal_array("type_summary");
    b.literal_array_add_integer(ts_la, 1);
    let f_ts = b.class_add_field(
        global_cls,
        TYPE_SUMMARY_OFFSET_FIELD,
        Type::U32,
        AccessFlags::STATIC,
    );
    b.field_set_value_literalarray(f_ts, ts_la)
        .expect("typeSummaryOffset");

    // Scope names record & ES module record + moduleRequestPhaseIdx.
    let scope_cls = b.add_class(ES_SCOPE_NAMES_RECORD_DESCRIPTOR);
    b.class_set_source_lang(scope_cls, SourceLang::EcmaScript);
    let scope_la = b.add_literal_array("scopes");
    let scope_name = b.add_string("block_scope_0");
    b.literal_array_add_string(scope_la, scope_name);
    let f_scope = b.class_add_field(scope_cls, SCOPE_NAMES_FIELD, Type::U32, AccessFlags::STATIC);
    b.field_set_value_literalarray(f_scope, scope_la)
        .expect("scopeNames");

    let mod_cls = b.add_class(ES_MODULE_RECORD_DESCRIPTOR);
    b.class_set_source_lang(mod_cls, SourceLang::EcmaScript);
    let req0 = b.add_string("./dep_a.ets");
    let req1 = b.add_string("./dep_b.ets");
    let imp_name = b.add_string("foo");
    let loc_name = b.add_string("localFoo");
    let exp_name = b.add_string("bar");
    let mod_la = b.add_literal_array("mod_data");
    b.literal_array_add_module_data(
        mod_la,
        &[req0, req1],
        &[
            ModuleRecordDef::RegularImport {
                local_name: loc_name,
                import_name: imp_name,
                module_request_idx: 0,
            },
            ModuleRecordDef::LocalExport {
                local_name: loc_name,
                export_name: exp_name,
            },
            ModuleRecordDef::StarExport {
                module_request_idx: 1,
            },
        ],
    )
    .expect("module data");
    let f_mod = b.class_add_field(
        mod_cls,
        MODULE_RECORD_IDX_FIELD,
        Type::U32,
        AccessFlags::STATIC,
    );
    b.field_set_value_literalarray(f_mod, mod_la)
        .expect("moduleRecordIdx");

    let phase_la = b.add_literal_array("mod_phase");
    b.literal_array_add_module_request_phase(phase_la, &[0, 1])
        .expect("moduleRequestPhaseIdx");
    let f_phase = b.class_add_field(
        mod_cls,
        MODULE_REQUEST_PHASE_FIELD,
        Type::U32,
        AccessFlags::STATIC,
    );
    b.field_set_value_literalarray(f_phase, phase_la)
        .expect("phase field");

    // Helper method on LDerived;.
    let helper_insns = [Bytecode::Ldai(Imm(123)), Bytecode::Return];
    let (helper_bytes, _) = erek_abc_isa::encode(&helper_insns).expect("encode helper");
    let helper_m = b.class_add_method(
        derived_cls,
        "compute",
        empty_proto,
        AccessFlags::PUBLIC,
        &helper_bytes,
        1,
        1,
    );
    b.method_set_source_lang(helper_m, SourceLang::EcmaScript);
    b.method_set_function_kind(helper_m, FunctionKind::Function);

    // Main method on L_GLOBAL; with entity relocations, try/catch blocks, and full LNP debug info.
    let placeholder = EntityId(0);
    let main_insns = [
        insn::LdaStr::new(placeholder),
        insn::Definefunc::new(Imm(0), placeholder, Imm(0)),
        insn::Createarraywithbuffer::new(Imm(0), placeholder),
        Bytecode::Sta(Reg(0)),
        Bytecode::Lda(Reg(0)),
        Bytecode::Return,
        Bytecode::Returnundefined,
    ];
    let (main_bytes, main_offs) = erek_abc_isa::encode(&main_insns).expect("encode main");
    let main_code = b.create_code(&main_bytes, 2, 3);
    // Try covers instructions [0..4), typed catch at instruction 5, catch-all at instruction 6.
    b.code_add_try_block(
        main_code,
        main_offs[0],
        main_offs[4] - main_offs[0],
        &[
            CatchBlockDef {
                type_class: Some(derived_cls),
                handler_pc: main_offs[5],
                code_size: main_offs[6] - main_offs[5],
            },
            CatchBlockDef {
                type_class: None,
                handler_pc: main_offs[6],
                code_size: main_bytes.len() as u32 - main_offs[6],
            },
        ],
    );

    let main_m = b.class_add_method(
        global_cls,
        "func_main_0",
        empty_proto,
        AccessFlags::PUBLIC | AccessFlags::STATIC,
        &[],
        2,
        3,
    );
    b.method_set_code(main_m, main_code);
    b.method_set_source_lang(main_m, SourceLang::EcmaScript);
    b.method_set_function_kind(main_m, FunctionKind::Function);

    b.relocate_code_id(main_m, main_offs[0], 0, CodeEntity::String(lone_surrogate))
        .expect("reloc string");
    b.relocate_code_id(main_m, main_offs[1], 0, CodeEntity::Method(helper_m))
        .expect("reloc method");
    b.relocate_code_id(main_m, main_offs[2], 0, CodeEntity::LiteralArray(parent_la))
        .expect("reloc literal array");

    if include_foreign_call_operand {
        // Also add a method referencing the foreign method so foreign index fallback is exercised.
        let caller_insns = [
            insn::Definefunc::new(Imm(0), placeholder, Imm(0)),
            Bytecode::Returnundefined,
        ];
        let (caller_bytes, caller_offs) =
            erek_abc_isa::encode(&caller_insns).expect("encode caller");
        let foreign_caller_m = b.class_add_method(
            global_cls,
            "call_ext",
            empty_proto,
            AccessFlags::PUBLIC | AccessFlags::STATIC,
            &caller_bytes,
            1,
            0,
        );
        b.method_set_source_lang(foreign_caller_m, SourceLang::EcmaScript);
        b.relocate_code_id(
            foreign_caller_m,
            caller_offs[0],
            0,
            CodeEntity::Method(foreign_fn),
        )
        .expect("reloc foreign method");
    } else {
        let _ = foreign_fn;
    }

    // Full LNP debug info on `func_main_0`.
    let lnp = b.create_lnp();
    let dbg = b.create_debug_info(lnp, 10);
    let p0_name = b.add_string("funcObj");
    let p1_name = b.add_string("newTarget");
    let p2_name = b.add_string("thisVal");
    b.debug_add_param(dbg, p0_name);
    b.debug_add_param(dbg, p1_name);
    b.debug_add_param(dbg, p2_name);
    let sf_main = b.add_string("index.ets");
    let sc_main = b.add_string("export function main() { return 123; }");
    let var_name = b.add_string("tmpArr");
    let var_type = b.add_string("any");
    let var_sig = b.add_string("Lstd/core/Object;");
    b.lnp_emit_set_file(lnp, dbg, sf_main);
    b.lnp_emit_set_source_code(lnp, dbg, sc_main);
    b.lnp_emit_column(lnp, dbg, 0, 4);
    b.lnp_emit_start_local_extended(lnp, dbg, 0, var_name, var_type, var_sig);
    b.lnp_emit_special_opcode(lnp, dbg, main_offs[3], 5);
    b.lnp_emit_column(lnp, dbg, 0, 12);
    b.lnp_emit_advance_pc(lnp, dbg, main_offs[5] - main_offs[3]);
    b.lnp_emit_end_local(lnp, 0);
    b.lnp_emit_end(lnp);
    b.method_set_debug_info(main_m, dbg);

    // Rich annotations (nested scalar Annotation, ArrayAnnotation, MethodHandle, I64, F64, LiteralArray).
    let ann_cls = b.add_foreign_class("LMyAnno;");
    let k_nested = b.add_string("nested");
    let k_arr_ann = b.add_string("annArr");
    let k_mh = b.add_string("mh");
    let k_i64 = b.add_string("big");
    let k_f64 = b.add_string("flt");
    let k_la = b.add_string("lit");
    let k_leaf = b.add_string("leafVal");

    let leaf_ann = b.create_annotation_ex(
        ann_cls,
        &[AnnotationElemDefEx {
            name: k_leaf,
            tag: b'7', // U32
            value: AnnotationElemValue::Scalar(999),
        }],
    );
    let mh_item = b.create_method_handle(4, helper_m.as_raw()); // InvokeStatic = 4
    let outer_ann = b.create_annotation_ex(
        ann_cls,
        &[
            AnnotationElemDefEx {
                name: k_nested,
                tag: b'G', // Annotation
                value: AnnotationElemValue::EntityRef(leaf_ann.as_raw()),
            },
            AnnotationElemDefEx {
                name: k_arr_ann,
                tag: b'Z', // ArrayAnnotation
                value: AnnotationElemValue::EntityArray(vec![leaf_ann.as_raw()]),
            },
            AnnotationElemDefEx {
                name: k_mh,
                tag: b'J', // MethodHandle
                value: AnnotationElemValue::EntityRef(mh_item.as_raw()),
            },
            AnnotationElemDefEx {
                name: k_i64,
                tag: b'8', // I64
                value: AnnotationElemValue::Scalar64((-123_456_789_012i64) as u64),
            },
            AnnotationElemDefEx {
                name: k_f64,
                tag: b'B', // F64
                value: AnnotationElemValue::Scalar64(2.75f64.to_bits()),
            },
            AnnotationElemDefEx {
                name: k_la,
                tag: b'#', // LiteralArray
                value: AnnotationElemValue::EntityRef(child_la.as_raw()),
            },
        ],
    );
    b.class_add_annotation(derived_cls, outer_ann);

    b.finalize().expect("finalize rich API-12 fixture")
}

/// Build an API-9 `.abc` fixture with a typed `ProtoItem` (reference + primitives),
/// dual-bucket `ParamAnnotations`, and all 4 wire class annotation retention tags
/// (`RUNTIME_ANNOTATION = 2`, `ANNOTATION = 3`, `RUNTIME_TYPE_ANNOTATION = 5`,
/// `TYPE_ANNOTATION = 6`).
fn build_api9_proto_and_4bucket_fixture() -> Vec<u8> {
    let mut b = Builder::new();
    b.set_api(9, "");
    let ref_cls = b.add_class("LArgRef;");
    b.class_set_source_lang(ref_cls, SourceLang::EcmaScript);
    let ret_cls = b.add_class("LRetRef;");
    b.class_set_source_lang(ret_cls, SourceLang::EcmaScript);

    let cls = b.add_global_class();
    b.class_set_source_lang(cls, SourceLang::EcmaScript);

    let proto = b.create_proto_ex(
        &Type::Reference(StringId::new(0)),
        Some(ret_cls),
        &[Type::I32, Type::Reference(StringId::new(0)), Type::F64],
        &[None, Some(ref_cls), None],
    );
    let m = b.class_add_method(
        cls,
        "typed_entry",
        proto,
        AccessFlags::PUBLIC | AccessFlags::STATIC,
        &[0x65],
        4,
        3,
    );
    b.method_set_source_lang(m, SourceLang::EcmaScript);
    let p0 = b.method_add_param(m, Type::I32);
    let p1 = b.method_add_param_ex(m, Type::Reference(StringId::new(0)), Some(ref_cls));
    let _p2 = b.method_add_param(m, Type::F64);

    let k_val = b.add_string("v");
    let ann_p0 = b.create_annotation_ex(
        cls,
        &[AnnotationElemDefEx {
            name: k_val,
            tag: b'7',
            value: AnnotationElemValue::Scalar(101),
        }],
    );
    b.method_param_add_annotation(m, p0, ann_p0);
    b.method_seal_param_annotations(m, false)
        .expect("seal compile-time param anns");

    let ann_p1 = b.create_annotation_ex(
        cls,
        &[AnnotationElemDefEx {
            name: k_val,
            tag: b'7',
            value: AnnotationElemValue::Scalar(202),
        }],
    );
    b.method_param_add_runtime_annotation(m, p1, ann_p1);
    b.method_seal_param_annotations(m, true)
        .expect("seal runtime param anns");

    // Attach 4 distinct annotations to `cls`, then patch their ClassTag bytes
    // to exercise all 4 wire retention buckets (`2`, `3`, `5`, `6`).
    for tag_val in [1001u32, 1002, 1003, 1004] {
        let ann = b.create_annotation_ex(
            cls,
            &[AnnotationElemDefEx {
                name: k_val,
                tag: b'7',
                value: AnnotationElemValue::Scalar(tag_val),
            }],
        );
        b.class_add_annotation(cls, ann);
    }

    let mut bytes = b.finalize().expect("finalize API-9 fixture");

    // Locate L_GLOBAL;'s 4 consecutive `[0x03 (ClassTag::ANNOTATION)][u32 off]`
    // tagged values via C++ `abc_class_enumerate_annotations` and rewrite tags
    // to `[2 (RUNTIME), 3 (ANNOTATION), 5 (RUNTIME_TYPE), 6 (TYPE)]` + recompute checksum!
    let mut ann_offs: Vec<u32> = Vec::new();
    unsafe extern "C" fn collect_ann_off(off: u32, ctx: *mut std::ffi::c_void) -> std::ffi::c_int {
        // SAFETY: `ctx` points to `ann_offs` on our stack for this synchronous callback.
        unsafe { (&mut *(ctx as *mut Vec<u32>)).push(off) };
        0
    }
    // SAFETY: `bytes` is a valid finalized `.abc` slice; handles are closed before mutation.
    unsafe {
        let f = sys::abc_file_open(bytes.as_ptr(), bytes.len());
        assert!(!f.is_null());
        let cls_off = sys::abc_file_get_class_id(f, c"L_GLOBAL;".as_ptr().cast());
        assert_ne!(cls_off, u32::MAX);
        let ca = sys::abc_class_open(f, cls_off);
        assert!(!ca.is_null());
        assert_eq!(
            sys::abc_class_enumerate_annotations(
                ca,
                Some(collect_ann_off),
                (&mut ann_offs as *mut Vec<u32>).cast(),
            ),
            0
        );
        sys::abc_class_close(ca);
        sys::abc_file_close(f);
    }
    assert_eq!(ann_offs.len(), 4);
    let desired_tags = [3u8, 4u8, 5u8, 6u8];
    for (&off, &new_tag) in ann_offs.iter().zip(desired_tags.iter()) {
        let mut needle = [0u8; 5];
        needle[0] = 4; // ClassTag::ANNOTATION
        needle[1..5].copy_from_slice(&off.to_le_bytes());
        let hits: Vec<usize> = bytes
            .windows(5)
            .enumerate()
            .filter_map(|(i, w)| (w == needle).then_some(i))
            .collect();
        assert_eq!(hits.len(), 1, "unique ClassTag::ANNOTATION entry for {off}");
        bytes[hits[0]] = new_tag;
    }
    let csum = adler32_abc(&bytes[12..]);
    bytes[8..12].copy_from_slice(&csum.to_le_bytes());
    bytes
}

#[test]
fn differential_oracle_matches_cpp_libpandafile_accessors() {
    // --- Part A: Rich API-12 container ---
    let data = build_rich_api12_fixture(true);
    assert!(validate_checksum(&data));
    assert_eq!(file_type(&data), FileType::Dynamic);

    let rust_eager = decode(&data).expect("pure-Rust decode");
    let rust_lazy = decode_lazy(Arc::from(data.as_slice())).expect("pure-Rust decode_lazy");
    let summary = inspect_summary(&data, true).expect("pure-Rust inspect_summary");

    // SAFETY: `data` outlives `cpp_file` and all C++ child accessors opened below.
    unsafe {
        let cpp_typ = sys::abc_file_get_type(data.as_ptr(), data.len() as i32);
        assert_eq!(FileType::try_from(cpp_typ).unwrap(), file_type(&data));

        let cpp_file = sys::abc_file_open(data.as_ptr(), data.len());
        assert!(!cpp_file.is_null(), "C++ abc_file_open must succeed");
        assert_eq!(sys::abc_file_validate_checksum(cpp_file), 1);
        assert_eq!(sys::abc_file_checksum(cpp_file), rust_eager.checksum);
        assert_eq!(sys::abc_file_size(cpp_file), rust_eager.size);

        let mut raw_ver = [0u8; 4];
        sys::abc_file_version(cpp_file, raw_ver.as_mut_ptr());
        assert_eq!(Version::from(raw_ver), rust_eager.version);

        let cpp_num_classes = sys::abc_file_num_classes(cpp_file);
        assert_eq!(cpp_num_classes as usize, rust_eager.classes.len());
        assert_eq!(cpp_num_classes as usize, rust_lazy.classes.len());
        assert_eq!(cpp_num_classes as usize, summary.classes);

        // Compare every class header, flags, super_class, interfaces, methods, and fields!
        for idx in 0..cpp_num_classes {
            let cls_off = sys::abc_file_class_offset(cpp_file, idx);
            let is_ext = sys::abc_file_is_external(cpp_file, cls_off) != 0;
            if is_ext {
                let mut len_buf = [0u8; 128];
                let n = sys::abc_file_get_string(
                    cpp_file,
                    cls_off,
                    len_buf.as_mut_ptr().cast(),
                    len_buf.len(),
                );
                let desc = std::str::from_utf8(&len_buf[..n]).expect("ascii foreign desc");
                let r_cls = rust_eager
                    .class_by_str(desc)
                    .expect("foreign class in Rust");
                assert!(r_cls.is_external);
                continue;
            }

            let ca = sys::abc_class_open(cpp_file, cls_off);
            assert!(!ca.is_null());
            let desc_ptr = sys::abc_class_get_descriptor(ca);
            let desc_cstr = CStr::from_ptr(desc_ptr.cast());
            let desc_str = desc_cstr.to_str().expect("class descriptor utf8");
            let r_cls = rust_eager
                .class_by_str(desc_str)
                .unwrap_or_else(|| panic!("missing class {desc_str}"));
            assert!(!r_cls.is_external);
            assert_eq!(r_cls.access_flags.bits(), sys::abc_class_access_flags(ca));
            assert_eq!(
                sys::abc_class_get_ifaces_number(ca) as usize,
                r_cls.interfaces.len()
            );

            let mut cpp_method_offs: Vec<u32> = Vec::new();
            unsafe extern "C" fn push_u32(off: u32, ctx: *mut std::ffi::c_void) {
                // SAFETY: `ctx` points to `Vec<u32>` for this synchronous call.
                unsafe { (&mut *(ctx as *mut Vec<u32>)).push(off) };
            }
            assert_eq!(
                sys::abc_class_enumerate_methods(
                    ca,
                    Some(push_u32),
                    (&mut cpp_method_offs as *mut Vec<u32>).cast(),
                ),
                0
            );
            assert_eq!(cpp_method_offs.len(), r_cls.methods.len());
            for (&m_off, r_m) in cpp_method_offs.iter().zip(r_cls.methods.iter()) {
                assert_eq!(r_m.offset, m_off);
                let ma = sys::abc_method_open(cpp_file, m_off);
                assert!(!ma.is_null());
                assert_eq!(r_m.access_flags.bits(), sys::abc_method_access_flags(ma));
                let code_off = sys::abc_method_code_off(ma);
                if code_off != u32::MAX {
                    let body = r_m.body.as_ref().expect("Rust method body");
                    let code_acc = sys::abc_code_open(cpp_file, code_off);
                    assert!(!code_acc.is_null());
                    assert_eq!(body.num_vregs, sys::abc_code_num_vregs(code_acc));
                    assert_eq!(body.num_args, sys::abc_code_num_args(code_acc));
                    assert_eq!(
                        body.try_blocks.len(),
                        sys::abc_code_tries_size(code_acc) as usize
                    );
                    sys::abc_code_close(code_acc);
                }
                sys::abc_method_close(ma);
            }

            let mut cpp_field_offs: Vec<u32> = Vec::new();
            assert_eq!(
                sys::abc_class_enumerate_fields(
                    ca,
                    Some(push_u32),
                    (&mut cpp_field_offs as *mut Vec<u32>).cast(),
                ),
                0
            );
            assert_eq!(cpp_field_offs.len(), r_cls.fields.len());
            for (&f_off, r_f) in cpp_field_offs.iter().zip(r_cls.fields.iter()) {
                assert_eq!(r_f.offset, f_off);
                let fa = sys::abc_field_open(cpp_file, f_off);
                assert!(!fa.is_null());
                assert_eq!(r_f.access_flags.bits(), sys::abc_field_access_flags(fa));
                match r_f.initial_value {
                    Some(FieldValue::I32(v)) => {
                        let mut out = 0i32;
                        assert_eq!(sys::abc_field_get_value_i32(fa, &mut out), 1);
                        assert_eq!(out, v);
                    }
                    Some(FieldValue::I64(v)) => {
                        let mut out = 0i64;
                        assert_eq!(sys::abc_field_get_value_i64(fa, &mut out), 1);
                        assert_eq!(out, v);
                    }
                    Some(FieldValue::F32(v)) => {
                        let mut out = 0f32;
                        assert_eq!(sys::abc_field_get_value_f32(fa, &mut out), 1);
                        assert_eq!(out.to_bits(), v.to_bits());
                    }
                    Some(FieldValue::F64(v)) => {
                        let mut out = 0f64;
                        assert_eq!(sys::abc_field_get_value_f64(fa, &mut out), 1);
                        assert_eq!(out.to_bits(), v.to_bits());
                    }
                    _ => {}
                }
                sys::abc_field_close(fa);
            }
            sys::abc_class_close(ca);
        }

        // Compare C++ DebugInfoExtractor on `func_main_0` against pure-Rust `MethodDebugInfo`.
        let g_cls = rust_eager.class_by_str("L_GLOBAL;").unwrap();
        let r_main = g_cls
            .methods
            .iter()
            .find(|m| rust_eager.strings.resolve(m.name) == Some("func_main_0"))
            .unwrap();
        let r_dbg = r_main.debug.as_ref().expect("Rust MethodDebugInfo");
        let cpp_dbg = sys::abc_debug_info_open(cpp_file);
        assert!(!cpp_dbg.is_null());
        let cpp_sf = CStr::from_ptr(sys::abc_debug_get_source_file(cpp_dbg, r_main.offset))
            .to_str()
            .unwrap();
        let cpp_sc = CStr::from_ptr(sys::abc_debug_get_source_code(cpp_dbg, r_main.offset))
            .to_str()
            .unwrap();
        assert_eq!(
            r_dbg
                .source_file
                .and_then(|s| rust_eager.strings.resolve(s)),
            Some(cpp_sf)
        );
        assert_eq!(
            r_dbg
                .source_code
                .and_then(|s| rust_eager.strings.resolve(s)),
            Some(cpp_sc)
        );

        let mut cpp_lines: Vec<(u32, u32)> = Vec::new();
        unsafe extern "C" fn push_line(
            entry: *const sys::AbcLineEntry,
            ctx: *mut std::ffi::c_void,
        ) -> std::ffi::c_int {
            // SAFETY: `entry` and `ctx` are valid for this synchronous callback.
            unsafe {
                let e = &*entry;
                (&mut *(ctx as *mut Vec<(u32, u32)>)).push((e.offset, e.line));
            }
            0
        }
        sys::abc_debug_get_line_table(
            cpp_dbg,
            r_main.offset,
            Some(push_line),
            (&mut cpp_lines as *mut Vec<(u32, u32)>).cast(),
        );
        assert_eq!(cpp_lines.len(), r_dbg.line_table.len());
        for ((_, cpp_line), r_row) in cpp_lines.iter().zip(r_dbg.line_table.iter()) {
            assert_eq!(r_row.line, *cpp_line);
        }

        let mut cpp_cols: Vec<(u32, u32)> = Vec::new();
        unsafe extern "C" fn push_col(
            entry: *const sys::AbcColumnEntry,
            ctx: *mut std::ffi::c_void,
        ) -> std::ffi::c_int {
            // SAFETY: `entry` and `ctx` are valid for this synchronous callback.
            unsafe {
                let e = &*entry;
                (&mut *(ctx as *mut Vec<(u32, u32)>)).push((e.offset, e.column));
            }
            0
        }
        sys::abc_debug_get_column_table(
            cpp_dbg,
            r_main.offset,
            Some(push_col),
            (&mut cpp_cols as *mut Vec<(u32, u32)>).cast(),
        );
        assert_eq!(cpp_cols.len(), r_dbg.column_table.len());
        for ((_, cpp_col), r_row) in cpp_cols.iter().zip(r_dbg.column_table.iter()) {
            assert_eq!(r_row.column, *cpp_col);
        }

        sys::abc_debug_info_close(cpp_dbg);
        sys::abc_file_close(cpp_file);
    }

    // Verify semantic contents decoded by pure Rust on the rich API-12 fixture:
    // - Lone-surrogate string preserved losslessly (`lossy_count == 1`).
    assert_eq!(rust_eager.strings.lossy_count(), 1);
    assert_eq!(summary.lossy_strings, 1);
    let mod_cls = rust_eager
        .class_by_str(ES_MODULE_RECORD_DESCRIPTOR)
        .expect("module record class");
    let mod_fld = mod_cls
        .fields
        .iter()
        .find(|f| rust_eager.strings.resolve(f.name) == Some(MODULE_RECORD_IDX_FIELD))
        .unwrap();
    let Some(FieldValue::ModuleData(mod_data)) = &mod_fld.initial_value else {
        panic!("expected FieldValue::ModuleData");
    };
    assert_eq!(mod_data.requests.len(), 2);
    assert!(matches!(
        mod_data.records.as_slice(),
        [
            ModuleRecord::RegularImport { .. },
            ModuleRecord::LocalExport { .. },
            ModuleRecord::StarExport {
                module_request_idx: 1
            },
        ]
    ));
    let phase_fld = mod_cls
        .fields
        .iter()
        .find(|f| rust_eager.strings.resolve(f.name) == Some(MODULE_REQUEST_PHASE_FIELD))
        .unwrap();
    assert!(matches!(
        &phase_fld.initial_value,
        Some(FieldValue::ModuleRequestPhase(p)) if p.flags == [0, 1]
    ));

    // --- Part B: API-9 typed Proto + ParamAnnotations + all 4 wire annotation buckets ---
    let api9 = build_api9_proto_and_4bucket_fixture();
    let f9 = decode(&api9).expect("pure-Rust decode API-9");
    let g9 = f9.class_by_str("L_GLOBAL;").expect("L_GLOBAL;");

    // Verify all 4 wire retention buckets matched C++ enumeration!
    assert_eq!(g9.annotations.runtime.len(), 1);
    assert_eq!(g9.annotations.compile_time.len(), 1);
    assert_eq!(g9.annotations.runtime_type.len(), 1);
    assert_eq!(g9.annotations.compile_time_type.len(), 1);
    assert_eq!(
        g9.annotations.runtime[0].elements[0].value,
        AnnotationValue::U32(1001)
    );
    assert_eq!(
        g9.annotations.compile_time[0].elements[0].value,
        AnnotationValue::U32(1002)
    );
    assert_eq!(
        g9.annotations.runtime_type[0].elements[0].value,
        AnnotationValue::U32(1003)
    );
    assert_eq!(
        g9.annotations.compile_time_type[0].elements[0].value,
        AnnotationValue::U32(1004)
    );

    let m9 = &g9.methods[0];
    assert!(matches!(
        m9.return_type,
        Some(Type::Reference(sid)) if f9.strings.resolve(sid) == Some("LRetRef;")
    ));
    assert_eq!(m9.arg_types.len(), 3);
    assert_eq!(m9.arg_types[0], Type::I32);
    assert!(matches!(
        m9.arg_types[1],
        Type::Reference(sid) if f9.strings.resolve(sid) == Some("LArgRef;")
    ));
    assert_eq!(m9.arg_types[2], Type::F64);
    assert_eq!(m9.param_annotations.compile_time[0].len(), 1);
    assert_eq!(m9.param_annotations.runtime[1].len(), 1);

    // Verify C++ proto & 4-bucket enumerators agree on `api9`!
    // SAFETY: `api9` outlives `cpp_f9` and its child accessors.
    unsafe {
        let cpp_f9 = sys::abc_file_open(api9.as_ptr(), api9.len());
        assert!(!cpp_f9.is_null());
        let cls_off = sys::abc_file_get_class_id(cpp_f9, c"L_GLOBAL;".as_ptr().cast());
        let ca = sys::abc_class_open(cpp_f9, cls_off);
        assert!(!ca.is_null());

        unsafe extern "C" fn count_ann(_off: u32, ctx: *mut std::ffi::c_void) -> std::ffi::c_int {
            // SAFETY: `ctx` points to a stack `usize`.
            unsafe { *(ctx as *mut usize) += 1 };
            0
        }
        let (mut c_ct, mut c_rt, mut c_ty, mut c_rty) = (0usize, 0usize, 0usize, 0usize);
        sys::abc_class_enumerate_annotations(ca, Some(count_ann), (&mut c_ct as *mut usize).cast());
        sys::abc_class_enumerate_runtime_annotations(
            ca,
            Some(count_ann),
            (&mut c_rt as *mut usize).cast(),
        );
        sys::abc_class_enumerate_type_annotations(
            ca,
            Some(count_ann),
            (&mut c_ty as *mut usize).cast(),
        );
        sys::abc_class_enumerate_runtime_type_annotations(
            ca,
            Some(count_ann),
            (&mut c_rty as *mut usize).cast(),
        );
        assert_eq!((c_ct, c_rt, c_ty, c_rty), (1, 1, 1, 1));

        let ma = sys::abc_method_open(cpp_f9, m9.offset);
        assert_eq!(sys::abc_method_has_valid_proto(ma), 1);
        let pa = sys::abc_proto_open(cpp_f9, sys::abc_method_get_proto_id(ma));
        assert_eq!(sys::abc_proto_num_args(pa), 3);
        assert_eq!(sys::abc_proto_get_ref_num(pa), 2);
        sys::abc_proto_close(pa);
        sys::abc_method_close(ma);
        sys::abc_class_close(ca);
        sys::abc_file_close(cpp_f9);
    }
}

// --- Proto queries vs. C++ ProtoDataAccessor ---

unsafe extern "C" fn collect_type(raw: u8, ctx: *mut c_void) {
    // SAFETY: synchronous enumeration below passes a live Vec<u8>.
    unsafe { &mut *ctx.cast::<Vec<u8>>() }.push(raw);
}

#[test]
fn proto_queries_preserve_arguments_in_any_order() {
    let mut builder = Builder::new();
    builder.set_api(9, "");
    let class = builder.add_global_class();
    let args = [Type::I32, Type::F64, Type::Bool, Type::I64, Type::U8];
    let proto = builder.create_proto(Type::Tagged, &args);
    let (code, _) = erek_abc_isa::encode(&[erek_abc_isa::Bytecode::Returnundefined]).unwrap();
    builder.class_add_method(
        class,
        "f",
        proto,
        AccessFlags::STATIC,
        &code,
        0,
        args.len() as u32,
    );
    let bytes = builder.finalize().unwrap();
    let file = decode(&bytes).unwrap();
    let method = file.all_methods().next().unwrap().1;
    assert_eq!(method.arg_types, args);

    // SAFETY: bytes and all nested accessor owners outlive the queries; all
    // handles are checked and closed after use.
    unsafe {
        let file_handle = sys::abc_file_open(bytes.as_ptr(), bytes.len());
        assert!(!file_handle.is_null());
        let method_handle = sys::abc_method_open(file_handle, method.offset);
        assert!(!method_handle.is_null());
        let proto = sys::abc_proto_open(file_handle, sys::abc_method_get_proto_id(method_handle));
        assert!(!proto.is_null());
        for _ in 0..3 {
            // GetRefNum lazily enumerates the accessor on its first call.
            assert_eq!(sys::abc_proto_get_ref_num(proto), 0);
            assert_eq!(sys::abc_proto_num_args(proto), args.len() as u32);
            let mut types = Vec::<u8>::new();
            assert_eq!(
                sys::abc_proto_enumerate_types(
                    proto,
                    Some(collect_type),
                    (&mut types as *mut Vec<u8>).cast(),
                ),
                0
            );
            let expected = [
                sys::Type_TypeId_TAGGED,
                sys::Type_TypeId_I32,
                sys::Type_TypeId_F64,
                sys::Type_TypeId_U1,
                sys::Type_TypeId_I64,
                sys::Type_TypeId_U8,
            ];
            assert_eq!(types, expected);
            assert_eq!(sys::abc_proto_num_args(proto), args.len() as u32);
            assert_eq!(sys::abc_proto_get_arg_type(proto, 1), sys::Type_TypeId_F64);
        }
        sys::abc_proto_close(proto);
        sys::abc_method_close(method_handle);
        sys::abc_file_close(file_handle);
    }
}

// --- D2 LNP DebugInfoExtractor vs. Pure-Rust LNP decoder ---

// ---------------------------------------------------------------------------
// 1. D2: Differential test against vendored C++ `abc_debug_info_open`
// ---------------------------------------------------------------------------

#[derive(Debug, PartialEq, Eq)]
struct CppMethodDebug {
    source_file: Option<String>,
    source_code: Option<String>,
    lines: Vec<(u32, u32)>,
    columns: Vec<(u32, u32)>,
    locals: Vec<(String, String, String, i32, u32, u32)>,
    params: Vec<(String, String)>,
}

fn extract_cpp_debug(bytes: &[u8], method_off: u32, byte_offsets: &[u32]) -> CppMethodDebug {
    let to_idx = |off: u32| -> u32 {
        if byte_offsets.is_empty() {
            off
        } else {
            byte_offsets.binary_search(&off).unwrap_or_else(|i| i) as u32
        }
    };

    unsafe extern "C" fn line_cb(entry: *const sys::AbcLineEntry, ctx: *mut c_void) -> i32 {
        // SAFETY: synchronous callback with live `Vec<(u32, u32)>` and valid `entry`.
        unsafe {
            let out = &mut *ctx.cast::<Vec<(u32, u32)>>();
            let e = &*entry;
            out.push((e.offset, e.line));
        }
        0
    }
    unsafe extern "C" fn col_cb(entry: *const sys::AbcColumnEntry, ctx: *mut c_void) -> i32 {
        // SAFETY: synchronous callback with live `Vec<(u32, u32)>` and valid `entry`.
        unsafe {
            let out = &mut *ctx.cast::<Vec<(u32, u32)>>();
            let e = &*entry;
            out.push((e.offset, e.column));
        }
        0
    }
    type RawLoc = (String, String, String, i32, u32, u32);
    unsafe extern "C" fn loc_cb(info: *const sys::AbcLocalVarInfo, ctx: *mut c_void) -> i32 {
        // SAFETY: synchronous callback with live `Vec<RawLoc>` and valid `info`.
        unsafe {
            let out = &mut *ctx.cast::<Vec<RawLoc>>();
            let i = &*info;
            let cstr = |p: *const std::os::raw::c_char| {
                if p.is_null() {
                    String::new()
                } else {
                    CStr::from_ptr(p).to_string_lossy().into_owned()
                }
            };
            out.push((
                cstr(i.name),
                cstr(i.type_),
                cstr(i.type_signature),
                i.reg_number,
                i.start_offset,
                i.end_offset,
            ));
        }
        0
    }
    unsafe extern "C" fn param_cb(info: *const sys::AbcParamInfo, ctx: *mut c_void) -> i32 {
        // SAFETY: synchronous callback with live `Vec<(String, String)>` and valid `info`.
        unsafe {
            let out = &mut *ctx.cast::<Vec<(String, String)>>();
            let i = &*info;
            let cstr = |p: *const std::os::raw::c_char| {
                if p.is_null() {
                    String::new()
                } else {
                    CStr::from_ptr(p).to_string_lossy().into_owned()
                }
            };
            out.push((cstr(i.name), cstr(i.signature)));
        }
        0
    }

    // SAFETY: `bytes` outlives `f` and `dbg`; handles are checked for null and closed.
    unsafe {
        let f = sys::abc_file_open(bytes.as_ptr(), bytes.len());
        assert!(!f.is_null(), "abc_file_open");
        let dbg = sys::abc_debug_info_open(f);
        assert!(!dbg.is_null(), "abc_debug_info_open");

        let opt_cstr = |p: *const std::os::raw::c_char| -> Option<String> {
            if p.is_null() {
                None
            } else {
                let s = CStr::from_ptr(p).to_string_lossy().into_owned();
                (!s.is_empty()).then_some(s)
            }
        };
        let source_file = opt_cstr(sys::abc_debug_get_source_file(dbg, method_off));
        let source_code = opt_cstr(sys::abc_debug_get_source_code(dbg, method_off));

        let mut lines: Vec<(u32, u32)> = Vec::new();
        sys::abc_debug_get_line_table(dbg, method_off, Some(line_cb), (&raw mut lines).cast());
        for row in &mut lines {
            row.0 = to_idx(row.0);
        }

        let mut columns: Vec<(u32, u32)> = Vec::new();
        sys::abc_debug_get_column_table(dbg, method_off, Some(col_cb), (&raw mut columns).cast());
        for col in &mut columns {
            col.0 = to_idx(col.0);
        }

        let mut locals: Vec<RawLoc> = Vec::new();
        sys::abc_debug_get_local_vars(dbg, method_off, Some(loc_cb), (&raw mut locals).cast());
        for loc in &mut locals {
            loc.4 = to_idx(loc.4);
            loc.5 = to_idx(loc.5);
        }

        let mut params: Vec<(String, String)> = Vec::new();
        sys::abc_debug_get_parameter_info(
            dbg,
            method_off,
            Some(param_cb),
            (&raw mut params).cast(),
        );

        sys::abc_debug_info_close(dbg);
        sys::abc_file_close(f);

        CppMethodDebug {
            source_file,
            source_code,
            lines,
            columns,
            locals,
            params,
        }
    }
}

#[test]
fn d2_pure_rust_lnp_decoder_matches_cpp_extractor_field_for_field() {
    let mut b = Builder::new();
    b.set_api(9, "");
    let cls = b.add_class("LWidget;");
    b.class_set_source_lang(cls, SourceLang::EcmaScript);
    let cls_sf = b.add_string("widget_default.ts");
    b.class_set_source_file(cls, cls_sf);
    let ext_ref = b.add_foreign_class("LRefArg;");

    let mut pool = erek_abc_file::StringPool::default();
    let ref_sid = pool.get_or_intern("LRefArg;");

    // 8 1-byte instructions (`nop` x7 + `returnundefined`).
    let insns = vec![
        Bytecode::Nop,
        Bytecode::Nop,
        Bytecode::Nop,
        Bytecode::Nop,
        Bytecode::Nop,
        Bytecode::Nop,
        Bytecode::Nop,
        Bytecode::Returnundefined,
    ];
    let (code, offsets) = erek_abc_isa::encode(&insns).unwrap();

    // Instance method with Reference return + (I32, Reference, F64) args:
    // param 0 = implicit `this` (signature LWidget;), param 1 = x (I), param 2 = absent (""), param 3 = z (D).
    let inst_proto = b.create_proto_ex(
        &Type::Reference(ref_sid),
        Some(ext_ref),
        &[Type::I32, Type::Reference(ref_sid), Type::F64],
        &[None, Some(ext_ref), None],
    );
    let m_inst = b.class_add_method(cls, "inst", inst_proto, AccessFlags::PUBLIC, &code, 4, 4);
    b.method_set_source_lang(m_inst, SourceLang::EcmaScript);

    let lnp1 = b.create_lnp();
    let dbg1 = b.create_debug_info(lnp1, 10);
    let p_this = b.add_string("this");
    let p_x = b.add_string("x");
    let p_y = b.add_string("refParam");
    let p_z = b.add_string("z");
    b.debug_add_param(dbg1, p_this);
    b.debug_add_param(dbg1, p_x);
    b.debug_add_param(dbg1, p_y);
    b.debug_add_param(dbg1, p_z);

    let override_sf = b.add_string("override.ts");
    let sc = b.add_string("export class Widget {}");
    let v_a = b.add_string("locA");
    let t_a = b.add_string("i32");
    let v_b = b.add_string("locB");
    let t_b = b.add_string("Box");
    let s_b = b.add_string("LBox<LI32;>;");
    let v_unclosed = b.add_string("openVar");

    b.lnp_emit_set_file(lnp1, dbg1, override_sf);
    b.lnp_emit_set_source_code(lnp1, dbg1, sc);
    b.lnp_emit_column(lnp1, dbg1, 0, 4);
    b.lnp_emit_start_local(lnp1, dbg1, 0, v_a, t_a);
    b.lnp_emit_special_opcode(lnp1, dbg1, 2, 3); // pc=2, line=13
    b.lnp_emit_column(lnp1, dbg1, 0, 12);
    b.lnp_emit_start_local_extended(lnp1, dbg1, 1, v_b, t_b, s_b);
    b.lnp_emit_end_local(lnp1, 0);
    b.lnp_emit_advance_pc(lnp1, dbg1, 3); // pc=5
    b.lnp_emit_advance_line(lnp1, dbg1, -5); // line=8
    b.lnp_emit_special_opcode(lnp1, dbg1, 0, 0); // emit row (pc=5, line=8)
    b.lnp_emit_start_local(lnp1, dbg1, 2, v_unclosed, t_a); // left unclosed until END_SEQUENCE
    b.lnp_emit_end_local(lnp1, 1);
    b.lnp_emit_advance_pc(lnp1, dbg1, 2); // pc=7 (end of openVar)
    b.lnp_emit_end(lnp1);
    b.method_set_debug_info(m_inst, dbg1);

    // Static method inheriting class `source_file` (no SET_FILE in LNP).
    let stat_proto = b.create_proto(Type::Bool, &[Type::U16]);
    let m_stat = b.class_add_method(
        cls,
        "stat",
        stat_proto,
        AccessFlags::PUBLIC | AccessFlags::STATIC,
        &code,
        2,
        1,
    );
    b.method_set_source_lang(m_stat, SourceLang::EcmaScript);
    let lnp2 = b.create_lnp();
    let dbg2 = b.create_debug_info(lnp2, 50);
    let p_ch = b.add_string("ch");
    b.debug_add_param(dbg2, p_ch);
    b.lnp_emit_special_opcode(lnp2, dbg2, 4, -2); // pc=4, line=48
    b.lnp_emit_end(lnp2);
    b.method_set_debug_info(m_stat, dbg2);

    let bytes = b.finalize().expect("finalize");
    let file = decode(&bytes).expect("Rust decode");

    for (_, m) in file.all_methods() {
        let rust_dbg = m.debug.as_ref().expect("method debug info");
        let rust_view = CppMethodDebug {
            source_file: rust_dbg
                .source_file
                .and_then(|s| file.strings.resolve(s).map(str::to_owned)),
            source_code: rust_dbg
                .source_code
                .and_then(|s| file.strings.resolve(s).map(str::to_owned)),
            lines: rust_dbg
                .line_table
                .iter()
                .map(|e| (e.index, e.line))
                .collect(),
            columns: rust_dbg
                .column_table
                .iter()
                .map(|e| (e.index, e.column))
                .collect(),
            locals: rust_dbg
                .local_vars
                .iter()
                .map(|v| {
                    (
                        file.strings.resolve(v.name).unwrap().to_owned(),
                        file.strings.resolve(v.type_name).unwrap().to_owned(),
                        file.strings.resolve(v.type_signature).unwrap().to_owned(),
                        v.reg_number,
                        v.start,
                        v.end,
                    )
                })
                .collect(),
            params: rust_dbg
                .params
                .iter()
                .map(|p| {
                    (
                        file.strings.resolve(p.name).unwrap().to_owned(),
                        file.strings.resolve(p.signature).unwrap().to_owned(),
                    )
                })
                .collect(),
        };
        let cpp_view = extract_cpp_debug(&bytes, m.offset, &offsets);
        assert_eq!(rust_view, cpp_view, "mismatch on method {:#x}", m.offset);
    }

    // Streaming summary must match decode counts on both fast and verify paths.
    let fast = inspect_summary(&bytes, false).expect("fast summary");
    let verified = inspect_summary(&bytes, true).expect("verified summary");
    assert_eq!(fast.strings, file.strings.len());
    assert_eq!(verified.strings, file.strings.len());
    assert_eq!(fast.debug_infos, 2);
}

// --- Legacy 0.0.0.2 archaeology probe ---

unsafe extern "C" fn push_off(offset: u32, ctx: *mut c_void) {
    // SAFETY: `ctx` points to the caller's live `Vec<u32>` during synchronous enumeration.
    let vec = unsafe { &mut *ctx.cast::<Vec<u32>>() };
    vec.push(offset);
}

/// Open an abc file and return `(version, [(method_off, code_bytes)])`.
fn dump_methods(data: &[u8]) -> ([u8; 4], Vec<(u32, Vec<u8>)>) {
    // SAFETY: `data` outlives `f`; every opened handle is checked for null and
    // closed before its parent handle is closed.
    unsafe {
        let f = sys::abc_file_open(data.as_ptr(), data.len());
        assert!(!f.is_null(), "abc_file_open failed");
        let mut version = [0u8; 4];
        sys::abc_file_version(f, version.as_mut_ptr());

        let mut out = Vec::new();
        let num_classes = sys::abc_file_num_classes(f);
        for i in 0..num_classes {
            let class_off = sys::abc_file_class_offset(f, i);
            if class_off == u32::MAX {
                continue;
            }
            if sys::abc_file_is_external(f, class_off) != 0 {
                continue;
            }
            let cr = sys::abc_class_open(f, class_off);
            if cr.is_null() {
                continue;
            }
            let mut moffs: Vec<u32> = Vec::new();
            assert_eq!(
                sys::abc_class_enumerate_methods(
                    cr,
                    Some(push_off),
                    (&raw mut moffs).cast::<c_void>()
                ),
                0
            );
            for m in moffs {
                let mr = sys::abc_method_open(f, m);
                if mr.is_null() {
                    continue;
                }
                let code_off = sys::abc_method_code_off(mr);
                sys::abc_method_close(mr);
                if code_off == u32::MAX {
                    continue;
                }
                let code = sys::abc_code_open(f, code_off);
                if code.is_null() {
                    continue;
                }
                let ptr = sys::abc_code_instructions(code);
                let len = sys::abc_code_code_size(code) as usize;
                let bytes = if ptr.is_null() || len == 0 {
                    Vec::new()
                } else {
                    std::slice::from_raw_parts(ptr, len).to_vec()
                };
                sys::abc_code_close(code);
                out.push((m, bytes));
            }
            sys::abc_class_close(cr);
        }
        sys::abc_file_close(f);
        (version, out)
    }
}

#[test]
#[ignore = "archaeology probe: needs ANCIENT_PROBE_DIR with extracted .abc files"]
fn ancient_opcode_probe() {
    let dir = PathBuf::from(
        std::env::var("ANCIENT_PROBE_DIR").unwrap_or_else(|_| "/tmp/ancient-probe".to_string()),
    );
    let dump_dir = dir.join("dump");
    std::fs::create_dir_all(&dump_dir).unwrap();

    let mut entries: Vec<_> = std::fs::read_dir(&dir)
        .unwrap()
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "abc"))
        .collect();
    entries.sort();

    // opcode byte (and second byte for prefixed) -> count of methods hitting it
    let mut first_byte_hits: BTreeMap<(u8, u8), u32> = BTreeMap::new();

    for path in entries {
        let data = std::fs::read(&path).unwrap();
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        let (version, methods) = dump_methods(&data);
        println!("== {name} version {}.{:.2?}", version[0], &version[1..]);
        let mut decode_fail = 0usize;
        for (moff, code) in &methods {
            let dump = dump_dir.join(format!("{name}__{moff:#x}.bin"));
            std::fs::write(&dump, code).unwrap();
            match erek_abc_isa::decode(code) {
                Ok(_) => {}
                Err(erek_abc_isa::DecodeError::InvalidOpcode(off)) => {
                    decode_fail += 1;
                    let b0 = code[off];
                    let b1 = code.get(off + 1).copied().unwrap_or(0);
                    *first_byte_hits.entry((b0, b1)).or_insert(0) += 1;
                    let ctx: Vec<String> = code[off.saturating_sub(4)..(off + 8).min(code.len())]
                        .iter()
                        .map(|b| format!("{b:02x}"))
                        .collect();
                    println!(
                        "  method {moff:#x}: invalid opcode {b0:#04x} at offset {off} (ctx: {})",
                        ctx.join(" ")
                    );
                }
                Err(e) => {
                    decode_fail += 1;
                    println!("  method {moff:#x}: other decode error: {e}");
                }
            }
        }
        println!(
            "  {} methods, {decode_fail} failing bytecode decode",
            methods.len()
        );
    }

    println!("\n== first-failing byte histogram (byte0, byte1) -> method count ==");
    for ((b0, b1), n) in &first_byte_hits {
        println!("  {b0:#04x} {b1:#04x}: {n}");
    }
}

/// Post-fix red->green check: every extracted 0.0.0.2 module must now decode.
#[test]
#[ignore = "archaeology probe: needs ANCIENT_PROBE_DIR with extracted .abc files"]
fn ancient_files_decode_green() {
    let dir = PathBuf::from(
        std::env::var("ANCIENT_PROBE_DIR").unwrap_or_else(|_| "/tmp/ancient-probe".to_string()),
    );
    // Local archaeology instrument: skip (never fail) where the probe
    // directory is absent — the coverage job runs #[ignore]d tests with
    // --include-ignored on runners that have no probe data.
    let mut entries: Vec<_> = match std::fs::read_dir(&dir) {
        Ok(rd) => rd
            .filter_map(|e| e.ok())
            .map(|e| e.path())
            .filter(|p| p.extension().is_some_and(|x| x == "abc"))
            .collect(),
        Err(_) => {
            eprintln!("ancient probe: no dir at {dir:?}, skipping (local-only instrument)");
            return;
        }
    };
    entries.sort();

    let mut failures = Vec::new();
    let mut ok = 0usize;
    for path in entries {
        let data = std::fs::read(&path).unwrap();
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        match erek_abc_file::decode(&data) {
            Ok(f) => {
                ok += 1;
                let methods: usize = f.classes.values().map(|c| c.methods.len()).sum();
                println!("OK  {name}: {} classes, {methods} methods", f.classes.len());
            }
            Err(e) => {
                failures.push(format!("{name}: {e}"));
                println!("ERR {name}: {e}");
            }
        }
    }
    assert!(
        failures.is_empty(),
        "{} legacy files failed to decode:\n{}",
        failures.len(),
        failures.join("\n")
    );
    println!("green: {ok} legacy .abc files decoded");
}
