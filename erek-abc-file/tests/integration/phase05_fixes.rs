//! Regression tests for bridge and encoder invariants:
//! - local-variable scopes must survive an encode roundtrip
//! - unresolvable annotation references must fail, not encode as 0
//! - entity annotation array elements resolve to real handles
//! - nested literal-array references resolve through the handle table
//! - embedded-NUL strings encode as MUTF-8 (C0 80) instead of panicking
//! - 64-bit annotation array elements (`I64`, `U64`, `F64`) round-trip cleanly

use erek_abc_file::{
    AccessFlags, Annotation, AnnotationElem, AnnotationElemDefEx, AnnotationElemValue,
    AnnotationValue, Annotations, Builder, Error, LiteralArray, LiteralArrayIdx, LiteralValue,
    SourceLang, Type, decode, encode,
};

/// Build a method carrying debug info with a local variable whose scope
/// spans several instructions: start at pc 1, end at pc 3 (of 4 one-byte
/// instructions).
fn build_local_var_scope() -> Vec<u8> {
    let mut b = Builder::new();
    b.set_api(12, "beta1");
    let cls = b.add_global_class();
    b.class_set_source_lang(cls, SourceLang::EcmaScript);

    let proto = b.create_proto(Type::Tagged, &[]);
    let m = b.class_add_method(
        cls,
        "func_with_local",
        proto,
        AccessFlags::PUBLIC,
        &[0x65, 0x65, 0x65, 0x65],
        1,
        0,
    );
    b.method_set_source_lang(m, SourceLang::EcmaScript);

    let lnp = b.create_lnp();
    let debug = b.create_debug_info(lnp, 10);
    // A line program with file/line content — without it the vendored writer
    // drops the method's debug info entirely (same shape as debug_info.rs).
    let src = b.add_string("main.js");
    b.lnp_emit_set_file(lnp, debug, src);
    b.lnp_emit_advance_pc(lnp, debug, 1);
    b.lnp_emit_advance_line(lnp, debug, 2);
    // Local variable "scoped_var" in register 1, live over pc 1..3.
    let vname = b.add_string("scoped_var");
    let vtype = b.add_string("I");
    b.lnp_emit_start_local(lnp, debug, 1, vname, vtype);
    b.lnp_emit_advance_pc(lnp, debug, 2);
    b.lnp_emit_end_local(lnp, 1);
    b.lnp_emit_end(lnp);
    b.method_set_debug_info(m, debug);

    b.finalize().expect("finalize")
}

/// Finding #5: `lv.start`/`lv.end` were ignored on encode, collapsing every
/// local variable to a zero-length scope. decode→encode→decode must preserve
/// the scope's instruction-index range.
#[test]
fn local_var_scope_survives_encode_roundtrip() {
    let file1 = decode(&build_local_var_scope()).expect("decode #1");
    let g = file1.classes.values().find(|c| !c.is_external).unwrap();
    let lv1 = file1
        .strings
        .resolve(g.methods[0].debug.as_ref().unwrap().local_vars[0].name)
        .unwrap();
    assert_eq!(lv1, "scoped_var");
    let lv1 = &g.methods[0].debug.as_ref().unwrap().local_vars[0];
    assert_eq!((lv1.start, lv1.end), (1, 3), "scope built with pc 1..3");

    let bytes2 = encode(&file1).expect("encode");
    let file2 = decode(&bytes2).expect("decode #2");
    let g2 = file2.classes.values().find(|c| !c.is_external).unwrap();
    let lv2 = &g2.methods[0].debug.as_ref().unwrap().local_vars[0];
    assert_eq!(
        (lv2.start, lv2.end),
        (lv1.start, lv1.end),
        "local variable scope must survive encode (was collapsed to end == start)"
    );
    assert_ne!(lv2.start, lv2.end);
}

/// Finding #8: `LiteralValue::LiteralArray(idx)` holds a model table index,
/// not a builder handle. With an annotation-embedded literal array present
/// (which consumes builder handles during class configuration), nested
/// references at both model level and annotation-embedded level must point
/// at the right array after a roundtrip.
#[test]
fn nested_literal_array_resolves_to_model_table_index() {
    // Base file: just the global class. Pin a 12.x version so the literal
    // array table is enumerated from the header on decode (newer versions
    // only expose literal arrays through instruction index regions).
    let mut b = Builder::new();
    b.set_api(12, "beta1");
    b.add_global_class();
    let file_bytes = b.finalize().expect("finalize");
    let mut file = decode(&file_bytes).expect("decode base");

    // Model literal arrays: [0] references [1]; [1] carries a marker value.
    file.literal_arrays
        .push(LiteralArray::new(vec![LiteralValue::LiteralArray(
            LiteralArrayIdx(1),
        )]));
    file.literal_arrays
        .push(LiteralArray::new(vec![LiteralValue::Integer(7)]));

    // Annotation-embedded literal array on the global class: this creates an
    // `ann_la_0` builder array while classes are configured, shifting every
    // model array's builder handle — the #8 scenario. It carries NO nested
    // reference (rejected since the c-COV W5 ruling; see above).
    let ann_desc = file.strings.get_or_intern("LAnno;");
    let elem_name = file.strings.get_or_intern("v");
    let cls = file.classes.values_mut().find(|c| !c.is_external).unwrap();
    cls.annotations.compile_time.push(Annotation {
        class_descriptor: ann_desc,
        elements: vec![AnnotationElem {
            name: elem_name,
            value: AnnotationValue::LiteralArray(vec![LiteralValue::Integer(42)]),
        }],
    });

    let bytes2 = encode(&file).expect("encode");
    let file2 = decode(&bytes2).expect("decode #2");

    // Follow the nested reference and check the target's content. The writer
    // owns the final table order, so locate arrays by content.
    let (host_idx, target_idx) = file2
        .literal_arrays
        .iter()
        .enumerate()
        .find_map(|(i, la)| match la.values.as_slice() {
            [LiteralValue::LiteralArray(idx)] => Some((i, idx.0 as usize)),
            _ => None,
        })
        .expect("a literal array with a nested reference");
    assert_ne!(
        host_idx, target_idx,
        "nested reference must not point at its own array"
    );
    assert_eq!(
        file2.literal_arrays[target_idx].values,
        vec![LiteralValue::Integer(7)],
        "nested reference must resolve to the model-indexed array"
    );

    // The annotation-embedded array must survive the roundtrip.
    let g2 = file2.classes.values().find(|c| !c.is_external).unwrap();
    assert_eq!(g2.annotations.compile_time.len(), 1);
}

/// Finding #9: MUTF-8 encodes U+0000 as C0 80, so re-encoding a file whose
/// method name contains an embedded NUL must succeed and roundtrip
/// losslessly (previously `CString::new` panicked on the data path).
#[test]
fn embedded_nul_method_name_roundtrips() {
    let mut b = Builder::new();
    let cls = b.add_global_class();
    let proto = b.create_proto(Type::Void, &[]);
    b.class_add_method(cls, "original", proto, AccessFlags::PUBLIC, &[], 0, 0);
    let file_bytes = b.finalize().expect("finalize");
    let mut file = decode(&file_bytes).expect("decode base");

    let nul_name = file.strings.get_or_intern("a\0b");
    let cls = file.classes.values_mut().find(|c| !c.is_external).unwrap();
    cls.methods[0].name = nul_name;

    let bytes2 = encode(&file).expect("encode must not panic on embedded NUL");
    let file2 = decode(&bytes2).expect("decode #2");
    let g2 = file2.classes.values().find(|c| !c.is_external).unwrap();
    assert_eq!(
        file2.strings.resolve(g2.methods[0].name),
        Some("a\0b"),
        "embedded NUL must survive the MUTF-8 roundtrip"
    );
}

/// 64-bit annotation array elements (`R` = `ArrayI64`, `S` = `ArrayU64`,
/// `U` = `ArrayF64`) encode with full 8-byte element width and round-trip
/// losslessly through `decode`.
#[test]
fn scalar_64bit_annotation_arrays_roundtrip() {
    let mut b = Builder::new();
    b.set_api(12, "beta1");
    b.add_global_class();
    let file_bytes = b.finalize().expect("finalize");
    let mut file = decode(&file_bytes).expect("decode base");

    let ann_desc = file.strings.get_or_intern("LAnno;");
    let n_i64 = file.strings.get_or_intern("ai64");
    let n_u64 = file.strings.get_or_intern("au64");
    let n_f64 = file.strings.get_or_intern("af64");

    let expected_i64 = vec![
        AnnotationValue::I64(i64::MIN),
        AnnotationValue::I64(-1),
        AnnotationValue::I64(0),
        AnnotationValue::I64(i64::MAX),
    ];
    let expected_u64 = vec![
        AnnotationValue::U64(0),
        AnnotationValue::U64(1),
        AnnotationValue::U64(0x0123_4567_89ab_cdef),
        AnnotationValue::U64(u64::MAX),
    ];
    let expected_f64 = vec![
        AnnotationValue::F64(-0.0),
        AnnotationValue::F64(2.5),
        AnnotationValue::F64(std::f64::consts::PI),
        AnnotationValue::F64(f64::INFINITY),
    ];

    let cls = file.classes.values_mut().find(|c| !c.is_external).unwrap();
    cls.annotations = Annotations {
        compile_time: vec![Annotation {
            class_descriptor: ann_desc,
            elements: vec![
                AnnotationElem {
                    name: n_i64,
                    value: AnnotationValue::Array {
                        tag: b'R',
                        values: expected_i64.clone(),
                    },
                },
                AnnotationElem {
                    name: n_u64,
                    value: AnnotationValue::Array {
                        tag: b'S',
                        values: expected_u64.clone(),
                    },
                },
                AnnotationElem {
                    name: n_f64,
                    value: AnnotationValue::Array {
                        tag: b'U',
                        values: expected_f64.clone(),
                    },
                },
            ],
        }],
        ..Annotations::default()
    };

    let reencoded = encode(&file).expect("64-bit annotation arrays must encode");
    let file2 = decode(&reencoded).expect("decode reencoded 64-bit annotation arrays");
    let g2 = file2.classes.values().find(|c| !c.is_external).unwrap();
    let elems = &g2.annotations.compile_time[0].elements;
    assert_eq!(elems.len(), 3);
    assert_eq!(
        elems[0].value,
        AnnotationValue::Array {
            tag: b'R',
            values: expected_i64,
        }
    );
    assert_eq!(
        elems[1].value,
        AnnotationValue::Array {
            tag: b'S',
            values: expected_u64,
        }
    );
    assert_eq!(
        elems[2].value,
        AnnotationValue::Array {
            tag: b'U',
            values: expected_f64,
        }
    );
}

/// Finding #6: an annotation referencing a foreign method cannot be resolved
/// to a builder handle on encode (foreign members are never class members,
/// so they never enter EntityHandles). encode must fail loudly instead of
/// silently writing `(b'E', Scalar(0))`.
#[test]
fn foreign_member_annotation_encode_fails() {
    // Same construction as tests/foreign_items.rs.
    let mut b = Builder::new();
    b.set_api(12, "beta1");
    let cls = b.add_global_class();
    b.class_set_source_lang(cls, SourceLang::EcmaScript);
    let proto = b.create_proto(Type::Tagged, &[]);
    let fm = b.add_foreign_method(cls, "fm", proto, AccessFlags::PUBLIC);

    let name = b.add_string("m");
    let ann = b.create_annotation_ex(
        cls,
        &[AnnotationElemDefEx {
            name,
            tag: b'E', // Method reference
            value: AnnotationElemValue::EntityRef(fm.as_raw()),
        }],
    );
    b.class_add_runtime_annotation(cls, ann);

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
    let data = b.finalize().expect("finalize");

    let file = decode(&data).expect("decode");
    let g = file.classes.values().find(|c| !c.is_external).unwrap();
    assert!(
        matches!(
            g.annotations.compile_time[0].elements[0].value,
            AnnotationValue::Method { .. }
        ),
        "sanity: the element decoded as a Method reference"
    );

    let err = encode(&file).expect_err("encode must fail for foreign member references");
    assert!(
        matches!(err, Error::CodeRelocation(_)),
        "expected CodeRelocation, got {err:?}"
    );
}

/// Finding #7: entity annotation array elements (X=Method, Y=Enum) that
/// reference real class members must resolve to builder handles and survive
/// a roundtrip (previously the `_ => 0` arm wrote 0 for each).
#[test]
fn entity_array_annotation_roundtrips() {
    let mut b = Builder::new();
    b.set_api(12, "beta1");
    let cls = b.add_global_class();
    b.class_set_source_lang(cls, SourceLang::EcmaScript);
    // Decoys occupy handle 0 in the field/method tables so that a pre-fix
    // `_ => 0` element points at the decoy, not the referenced target.
    let _decoy_f = b.class_add_field(cls, "decoy_f", Type::I32, AccessFlags::PUBLIC);
    let f = b.class_add_field(cls, "target_f", Type::I32, AccessFlags::PUBLIC);
    let proto = b.create_proto(Type::Tagged, &[]);
    let _decoy_m = b.class_add_method(cls, "decoy_m", proto, AccessFlags::PUBLIC, &[0x65], 1, 0);
    let m = b.class_add_method(cls, "target_m", proto, AccessFlags::PUBLIC, &[0x65], 1, 0);
    b.method_set_source_lang(m, SourceLang::EcmaScript);

    let nx = b.add_string("ameth");
    let ny = b.add_string("aenum");
    let ann = b.create_annotation_ex(
        cls,
        &[
            AnnotationElemDefEx {
                name: nx,
                tag: b'X', // ArrayMethod
                value: AnnotationElemValue::EntityArray(vec![m.as_raw()]),
            },
            AnnotationElemDefEx {
                name: ny,
                tag: b'Y', // ArrayEnum
                value: AnnotationElemValue::EntityArray(vec![f.as_raw()]),
            },
        ],
    );
    b.class_add_runtime_annotation(cls, ann);
    let data = b.finalize().expect("finalize");

    let file1 = decode(&data).expect("decode #1");
    let bytes2 = encode(&file1).expect("encode must resolve member entity arrays");
    let file2 = decode(&bytes2).expect("decode #2");
    let g2 = file2.classes.values().find(|c| !c.is_external).unwrap();

    let mut saw_method = false;
    let mut saw_enum = false;
    for ann in &g2.annotations.compile_time {
        for e in &ann.elements {
            match (&e.value, file2.strings.resolve(e.name)) {
                (AnnotationValue::Array { tag, values }, Some("ameth")) => {
                    assert_eq!(*tag, b'X');
                    match &values[0] {
                        AnnotationValue::Method { name, .. } => {
                            assert_eq!(file2.strings.resolve(*name), Some("target_m"));
                            saw_method = true;
                        }
                        other => panic!("expected Method element, got {other:?}"),
                    }
                }
                (AnnotationValue::Array { tag, values }, Some("aenum")) => {
                    assert_eq!(*tag, b'Y');
                    match &values[0] {
                        AnnotationValue::Enum { name, .. } => {
                            assert_eq!(file2.strings.resolve(*name), Some("target_f"));
                            saw_enum = true;
                        }
                        other => panic!("expected Enum element, got {other:?}"),
                    }
                }
                _ => {}
            }
        }
    }
    assert!(saw_method && saw_enum, "both entity arrays must roundtrip");
}
