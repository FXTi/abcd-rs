//! V-I1 pins (`q-P3`): the vendor-name strings hardcoded in `erek-abc-file`
//! must track the vendor's own C++ constants exposed by `erek-abc-file-sys`.

use erek_abc_file_sys as sys;
use std::ffi::CStr;

fn cstr(raw: *const std::os::raw::c_char) -> String {
    // SAFETY: the bridge returns pointers to process-lifetime static
    // std::strings, always NUL-terminated.
    unsafe { CStr::from_ptr(raw) }.to_str().unwrap().to_owned()
}

#[test]
fn type_summary_offset_field_matches_vendor() {
    // SAFETY: pure FFI getter returning a static NUL-terminated vendor C string.
    let vendor = cstr(unsafe { sys::abc_vendor_type_summary_field_name() });
    assert_eq!(
        erek_abc_file::TYPE_SUMMARY_OFFSET_FIELD,
        vendor,
        "vendor renamed typeSummaryOffset (ark::TYPE_SUMMARY_FIELD_NAME)"
    );
}

#[test]
fn module_request_phase_field_matches_vendor() {
    // SAFETY: pure FFI getter returning a static NUL-terminated vendor C string.
    let vendor = cstr(unsafe { sys::abc_vendor_module_request_phase_idx() });
    assert_eq!(
        erek_abc_file::MODULE_REQUEST_PHASE_FIELD,
        vendor,
        "vendor renamed moduleRequestPhaseIdx (ark::MODULE_REQUEST_PAHSE_IDX)"
    );
}

#[test]
fn scope_names_record_descriptor_matches_vendor() {
    // SAFETY: pure FFI getter returning a static NUL-terminated vendor C string.
    let vendor = cstr(unsafe { sys::abc_vendor_scope_names_record() });
    assert_eq!(
        erek_abc_file::ES_SCOPE_NAMES_RECORD_DESCRIPTOR,
        format!("L{vendor};"),
        "vendor renamed _ESScopeNamesRecord (ark::SCOPE_NAME_RECORD)"
    );
}

#[test]
fn scope_names_field_matches_vendor() {
    // SAFETY: pure FFI getter returning a static NUL-terminated vendor C string.
    let vendor = cstr(unsafe { sys::abc_vendor_scope_names_field_name() });
    assert_eq!(
        erek_abc_file::SCOPE_NAMES_FIELD,
        vendor,
        "vendor renamed scopeNames (ark::SCOPE_NAMES)"
    );
}

#[test]
fn file_type_discriminants_match_sys_and_vendor() {
    assert_eq!(
        erek_abc_file::FileType::Invalid as i8,
        sys::FileType::Invalid as i8
    );
    assert_eq!(
        erek_abc_file::FileType::Dynamic as i8,
        sys::FileType::Dynamic as i8
    );
    assert_eq!(
        erek_abc_file::FileType::Static as i8,
        sys::FileType::Static as i8
    );
    for raw in i8::MIN..=i8::MAX {
        assert_eq!(
            erek_abc_file::FileType::try_from(raw).map(|t| t as i8),
            sys::FileType::try_from(raw).map(|t| t as i8),
            "FileType discriminant mismatch at raw i8 {raw}"
        );
    }
}

#[test]
fn annotation_value_type_all_tags_match_sys_and_vendor() {
    use erek_abc_file::{
        AccessFlags, Annotation, AnnotationElem, AnnotationValue, Annotations, Class, Field, File,
        FileType, FunctionKind, LiteralValue, Method, MethodHandleType, ParamAnnotations,
        ResolvedMethodHandle, SourceLang, StringPool, Type, Version, decode, encode,
    };
    use std::collections::BTreeMap;
    use sys::AnnotationValueType as Sys;

    let mut strings = StringPool::new();
    let cls_desc = strings.get_or_intern("LTestRecord;");
    let cls_name = strings.get_or_intern("TestRecord");
    let ann_desc = strings.get_or_intern("LTestAnn;");
    let nested_ann_desc = strings.get_or_intern("LNestedAnn;");
    let str_val = strings.get_or_intern("hello");
    let rec_val = strings.get_or_intern("LOtherRecord;");
    let method_name = strings.get_or_intern("targetMethod");
    let field_name = strings.get_or_intern("ENUM_CONST");
    let nested_elem_name = strings.get_or_intern("k");

    let nested_ann = Annotation {
        class_descriptor: nested_ann_desc,
        elements: vec![AnnotationElem {
            name: nested_elem_name,
            value: AnnotationValue::I32(7),
        }],
    };
    let mh = ResolvedMethodHandle {
        handle_type: MethodHandleType::InvokeStatic,
        entity: method_name,
        target_method: None,
        target_field: None,
        entity_offset: 0,
    };

    let cases: Vec<(Sys, AnnotationValue)> = vec![
        (Sys::U1, AnnotationValue::Bool(true)),
        (Sys::I8, AnnotationValue::I8(-5)),
        (Sys::U8, AnnotationValue::U8(5)),
        (Sys::I16, AnnotationValue::I16(-300)),
        (Sys::U16, AnnotationValue::U16(300)),
        (Sys::I32, AnnotationValue::I32(-70_000)),
        (Sys::U32, AnnotationValue::U32(70_000)),
        (Sys::I64, AnnotationValue::I64(-5_000_000_000)),
        (Sys::U64, AnnotationValue::U64(5_000_000_000)),
        (Sys::F32, AnnotationValue::F32(1.5)),
        (Sys::F64, AnnotationValue::F64(2.5)),
        (Sys::String, AnnotationValue::String(str_val)),
        (Sys::Record, AnnotationValue::Record(rec_val)),
        (
            Sys::Method,
            AnnotationValue::Method {
                name: method_name,
                method: None,
                offset: 0,
            },
        ),
        (
            Sys::Enum,
            AnnotationValue::Enum {
                name: field_name,
                field: None,
                offset: 0,
            },
        ),
        (
            Sys::Annotation,
            AnnotationValue::Annotation(Box::new(nested_ann.clone())),
        ),
        (Sys::Void, AnnotationValue::Void),
        (Sys::MethodHandle, AnnotationValue::MethodHandle(mh)),
        (Sys::StringNullptr, AnnotationValue::StringNullptr),
        (
            Sys::LiteralArray,
            AnnotationValue::LiteralArray(vec![LiteralValue::Integer(42)]),
        ),
        (
            Sys::ArrayU1,
            AnnotationValue::Array {
                tag: Sys::ArrayU1 as u8,
                values: vec![AnnotationValue::Bool(true)],
            },
        ),
        (
            Sys::ArrayI8,
            AnnotationValue::Array {
                tag: Sys::ArrayI8 as u8,
                values: vec![AnnotationValue::I8(-1)],
            },
        ),
        (
            Sys::ArrayU8,
            AnnotationValue::Array {
                tag: Sys::ArrayU8 as u8,
                values: vec![AnnotationValue::U8(1)],
            },
        ),
        (
            Sys::ArrayI16,
            AnnotationValue::Array {
                tag: Sys::ArrayI16 as u8,
                values: vec![AnnotationValue::I16(-2)],
            },
        ),
        (
            Sys::ArrayU16,
            AnnotationValue::Array {
                tag: Sys::ArrayU16 as u8,
                values: vec![AnnotationValue::U16(2)],
            },
        ),
        (
            Sys::ArrayI32,
            AnnotationValue::Array {
                tag: Sys::ArrayI32 as u8,
                values: vec![AnnotationValue::I32(-3)],
            },
        ),
        (
            Sys::ArrayU32,
            AnnotationValue::Array {
                tag: Sys::ArrayU32 as u8,
                values: vec![AnnotationValue::U32(3)],
            },
        ),
        (
            Sys::ArrayI64,
            AnnotationValue::Array {
                tag: Sys::ArrayI64 as u8,
                values: vec![AnnotationValue::I64(-4)],
            },
        ),
        (
            Sys::ArrayU64,
            AnnotationValue::Array {
                tag: Sys::ArrayU64 as u8,
                values: vec![AnnotationValue::U64(4)],
            },
        ),
        (
            Sys::ArrayF32,
            AnnotationValue::Array {
                tag: Sys::ArrayF32 as u8,
                values: vec![AnnotationValue::F32(3.5)],
            },
        ),
        (
            Sys::ArrayF64,
            AnnotationValue::Array {
                tag: Sys::ArrayF64 as u8,
                values: vec![AnnotationValue::F64(4.5)],
            },
        ),
        (
            Sys::ArrayString,
            AnnotationValue::Array {
                tag: Sys::ArrayString as u8,
                values: vec![AnnotationValue::String(str_val)],
            },
        ),
        (
            Sys::ArrayRecord,
            AnnotationValue::Array {
                tag: Sys::ArrayRecord as u8,
                values: vec![AnnotationValue::Record(rec_val)],
            },
        ),
        (
            Sys::ArrayMethod,
            AnnotationValue::Array {
                tag: Sys::ArrayMethod as u8,
                values: vec![AnnotationValue::Method {
                    name: method_name,
                    method: None,
                    offset: 0,
                }],
            },
        ),
        (
            Sys::ArrayEnum,
            AnnotationValue::Array {
                tag: Sys::ArrayEnum as u8,
                values: vec![AnnotationValue::Enum {
                    name: field_name,
                    field: None,
                    offset: 0,
                }],
            },
        ),
        (
            Sys::ArrayAnnotation,
            AnnotationValue::Array {
                tag: Sys::ArrayAnnotation as u8,
                values: vec![AnnotationValue::Annotation(Box::new(nested_ann))],
            },
        ),
        (
            Sys::ArrayMethodHandle,
            AnnotationValue::Array {
                tag: Sys::ArrayMethodHandle as u8,
                values: vec![AnnotationValue::MethodHandle(mh)],
            },
        ),
    ];

    let elements: Vec<AnnotationElem> = cases
        .iter()
        .enumerate()
        .map(|(i, (_, val))| AnnotationElem {
            name: strings.get_or_intern(format!("e_{i:02}")),
            value: val.clone(),
        })
        .collect();

    let mut classes = BTreeMap::new();
    classes.insert(
        cls_desc,
        Class {
            descriptor: cls_desc,
            name: cls_name,
            access_flags: AccessFlags::PUBLIC,
            source_lang: SourceLang::EcmaScript,
            source_file: None,
            is_external: false,
            super_class: None,
            interfaces: Vec::new(),
            methods: vec![Method {
                name: method_name,
                offset: 0,
                access_flags: AccessFlags::PUBLIC | AccessFlags::STATIC,
                function_kind: FunctionKind::None,
                source_lang: SourceLang::EcmaScript,
                is_external: false,
                return_type: Some(Type::Void),
                arg_types: Vec::new(),
                body: None,
                annotations: Annotations::default(),
                param_annotations: ParamAnnotations::default(),
                debug: None,
            }],
            fields: vec![Field {
                name: field_name,
                offset: 0,
                field_type: Type::I32,
                access_flags: AccessFlags::PUBLIC | AccessFlags::STATIC,
                is_external: false,
                initial_value: None,
                annotations: Annotations::default(),
            }],
            annotations: Annotations {
                compile_time: vec![Annotation {
                    class_descriptor: ann_desc,
                    elements,
                }],
                ..Annotations::default()
            },
        },
    );

    let file = File {
        file_type: FileType::Dynamic,
        version: Version::new(12, 0, 6, 0),
        checksum: 0,
        size: 0,
        strings,
        classes,
        literal_arrays: Vec::new(),
        literal_array_header_offsets: Vec::new(),
    };

    let encoded = encode(&file).expect("encode all 37 concrete AnnotationValueType variants");
    let roundtripped =
        decode(&encoded).expect("decode all 37 concrete AnnotationValueType variants");
    assert_eq!(
        roundtripped
            .class_by_str("LTestRecord;")
            .expect("decoded LTestRecord;")
            .annotations
            .compile_time[0]
            .elements
            .len(),
        cases.len()
    );

    unsafe extern "C" fn collect_ann_off(off: u32, ctx: *mut std::ffi::c_void) -> i32 {
        // SAFETY: `ctx` points to a valid `Vec<u32>` on this stack frame.
        unsafe { (*(ctx as *mut Vec<u32>)).push(off) };
        0
    }

    let ann_off = unsafe {
        // SAFETY: `encoded` outlives all C++ `libpandafile` queries below.
        let fh = sys::abc_file_open(encoded.as_ptr(), encoded.len());
        assert!(
            !fh.is_null(),
            "C++ abc_file_open rejected annotation pin file"
        );
        let n_classes = sys::abc_file_num_classes(fh);

        let mut ann_offs: Vec<u32> = Vec::new();
        for idx in 0..n_classes {
            let coff = sys::abc_file_class_offset(fh, idx);
            if sys::abc_file_is_external(fh, coff) != 0 {
                continue;
            }
            let ca = sys::abc_class_open(fh, coff);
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
        }
        assert_eq!(ann_offs.len(), 1);

        let aa = sys::abc_annotation_open(fh, ann_offs[0]);
        assert!(!aa.is_null());
        assert_eq!(sys::abc_annotation_count(aa) as usize, cases.len());
        for (i, (expected_sys_tag, _)) in cases.iter().enumerate() {
            let mut elem = sys::AbcAnnotationElem {
                name_off: 0,
                tag: 0,
                value: 0,
            };
            assert_eq!(sys::abc_annotation_get_element(aa, i as u32, &mut elem), 0);
            assert_eq!(
                elem.tag, *expected_sys_tag as u8,
                "AnnotationValueType wire tag mismatch at index {i} ({expected_sys_tag:?})"
            );
        }
        sys::abc_annotation_close(aa);
        sys::abc_file_close(fh);
        ann_offs[0]
    };

    // Pin the remaining two sentinel variants (`Sys::Array = b'H'` and `Sys::Unknown = b'0'`):
    // In `AnnotationItem` wire layout, `class_idx: u16 + count: u16 + count * 8B (name_off, value)`
    // is immediately followed by `element_types: [u8; count]`. Patching `element_types[20]`
    // (an array slot with a valid array offset) and `element_types[0]` exercises both branches.
    let types_base = ann_off as usize + 4 + cases.len() * 8;
    assert_eq!(encoded[types_base], Sys::U1 as u8);
    assert_eq!(encoded[types_base + 20], Sys::ArrayU1 as u8);

    let mut with_untyped_array = encoded.clone();
    with_untyped_array[types_base + 20] = Sys::Array as u8;
    let csum = erek_abc_file::adler32_abc(&with_untyped_array[12..]);
    with_untyped_array[8..12].copy_from_slice(&csum.to_le_bytes());
    let err_arr = decode(&with_untyped_array).expect_err("untyped Sys::Array tag must fail decode");
    assert!(
        err_arr.to_string().contains("has no defined element size"),
        "expected Sys::Array branch error, got: {err_arr}"
    );

    let mut with_unknown = encoded.clone();
    with_unknown[types_base] = Sys::Unknown as u8;
    let csum = erek_abc_file::adler32_abc(&with_unknown[12..]);
    with_unknown[8..12].copy_from_slice(&csum.to_le_bytes());
    let err_unk = decode(&with_unknown).expect_err("Sys::Unknown tag must fail decode");
    assert!(
        err_unk.to_string().contains("unknown tag 0x30"),
        "expected Sys::Unknown branch error, got: {err_unk}"
    );
}
