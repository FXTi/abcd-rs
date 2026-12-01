//! Test group D — annotation element coverage: every scalar tag, every
//! array tag (K..U, V..@, #), method handles, nested annotations, void and
//! string-nullptr.

use erek_abc_file::{
    AccessFlags, Annotation, AnnotationElem, AnnotationElemDefEx, AnnotationElemValue,
    AnnotationValue, Builder, LiteralValue, MethodHandleType, SourceLang, Type, decode, encode,
};

fn finish(b: &mut Builder, cls: erek_abc_file::ClassHandle) -> Vec<u8> {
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
    b.finalize().expect("finalize")
}

// ---------------------------------------------------------------------------
// Encode round-trip helpers
// ---------------------------------------------------------------------------

/// Resolve a dense [`erek_abc_file::MethodIdx`] to its method name.
fn method_name_by_idx(file: &erek_abc_file::File, idx: erek_abc_file::MethodIdx) -> String {
    file.method_by_idx(idx)
        .and_then(|(_, _, m)| file.strings.resolve(m.name))
        .unwrap_or("<unresolved>")
        .to_string()
}

/// Canonical text form of a literal value slice using an explicit workstack.
fn canon_literals(file: &erek_abc_file::File, root_values: &[LiteralValue]) -> String {
    enum Step<'a> {
        Text(String),
        Slice(&'a [LiteralValue], usize),
        Val(&'a LiteralValue),
    }
    let r = |sid: erek_abc_file::StringId| file.strings.resolve(sid).unwrap_or("<dangling>");
    let mut out = String::new();
    let mut stack = vec![Step::Slice(root_values, 0)];
    while let Some(step) = stack.pop() {
        match step {
            Step::Text(s) => out.push_str(&s),
            Step::Slice(slice, idx) => {
                if idx < slice.len() {
                    if idx > 0 {
                        out.push_str(", ");
                    }
                    stack.push(Step::Slice(slice, idx + 1));
                    stack.push(Step::Val(&slice[idx]));
                }
            }
            Step::Val(v) => match v {
                LiteralValue::String(sid) => out.push_str(&format!("String({})", r(*sid))),
                LiteralValue::EtsImplements(sid) => {
                    out.push_str(&format!("EtsImplements({})", r(*sid)));
                }
                LiteralValue::Method(idx) => {
                    out.push_str(&format!("Method({})", method_name_by_idx(file, *idx)));
                }
                LiteralValue::GeneratorMethod(idx) => out.push_str(&format!(
                    "GeneratorMethod({})",
                    method_name_by_idx(file, *idx)
                )),
                LiteralValue::AsyncGeneratorMethod(idx) => out.push_str(&format!(
                    "AsyncGeneratorMethod({})",
                    method_name_by_idx(file, *idx)
                )),
                LiteralValue::Getter(idx) => {
                    out.push_str(&format!("Getter({})", method_name_by_idx(file, *idx)));
                }
                LiteralValue::Setter(idx) => {
                    out.push_str(&format!("Setter({})", method_name_by_idx(file, *idx)));
                }
                LiteralValue::LiteralArray(idx) => {
                    let values = &file.literal_arrays[idx.index()].values;
                    out.push_str("LiteralArray[");
                    stack.push(Step::Text("]".to_owned()));
                    stack.push(Step::Slice(values, 0));
                }
                LiteralValue::ArrayString(sids) => out.push_str(&format!(
                    "ArrayString({:?})",
                    sids.iter().map(|&s| r(s)).collect::<Vec<_>>()
                )),
                other => out.push_str(&format!("{other:?}")),
            },
        }
    }
    out
}

/// Canonical text form of an annotation element slice using an explicit workstack.
fn canon_elements(file: &erek_abc_file::File, root_elems: &[AnnotationElem]) -> String {
    enum Step<'a> {
        Text(String),
        Elems(&'a [AnnotationElem], usize),
        Vals(&'a [AnnotationValue], usize),
        Val(&'a AnnotationValue),
    }
    let r = |sid: erek_abc_file::StringId| file.strings.resolve(sid).unwrap_or("<dangling>");
    let mut out = String::new();
    let mut stack = vec![Step::Elems(root_elems, 0)];
    while let Some(step) = stack.pop() {
        match step {
            Step::Text(s) => out.push_str(&s),
            Step::Elems(elems, idx) => {
                if idx < elems.len() {
                    if idx > 0 {
                        out.push_str(", ");
                    }
                    out.push_str(r(elems[idx].name));
                    out.push('=');
                    stack.push(Step::Elems(elems, idx + 1));
                    stack.push(Step::Val(&elems[idx].value));
                }
            }
            Step::Vals(vals, idx) => {
                if idx < vals.len() {
                    if idx > 0 {
                        out.push_str(", ");
                    }
                    stack.push(Step::Vals(vals, idx + 1));
                    stack.push(Step::Val(&vals[idx]));
                }
            }
            Step::Val(v) => match v {
                AnnotationValue::String(sid) => out.push_str(&format!("String({})", r(*sid))),
                AnnotationValue::Record(sid) => out.push_str(&format!("Record({})", r(*sid))),
                AnnotationValue::Method { name, .. } => {
                    out.push_str(&format!("Method({})", r(*name)));
                }
                AnnotationValue::Enum { name, .. } => out.push_str(&format!("Enum({})", r(*name))),
                AnnotationValue::Annotation(inner) => {
                    out.push_str(&format!("Annotation({})[", r(inner.class_descriptor)));
                    stack.push(Step::Text("]".to_owned()));
                    stack.push(Step::Elems(&inner.elements, 0));
                }
                AnnotationValue::MethodHandle(mh) => {
                    out.push_str(&format!(
                        "MethodHandle({}, {})",
                        mh.handle_type as u8,
                        r(mh.entity)
                    ));
                }
                AnnotationValue::LiteralArray(values) => {
                    out.push_str(&format!("LiteralArray[{}]", canon_literals(file, values)));
                }
                AnnotationValue::Array { tag, values } => {
                    out.push_str(&format!("Array({})[", *tag as char));
                    stack.push(Step::Text("]".to_owned()));
                    stack.push(Step::Vals(values, 0));
                }
                other => out.push_str(&format!("{other:?}")),
            },
        }
    }
    out
}

/// Encode the model and re-decode, returning the canonical form of the
/// global class's first compile-time annotation in both files for
/// comparison.
fn roundtrip_first_annotation(file: &erek_abc_file::File) -> (String, String) {
    let g1 = file.classes.values().find(|c| !c.is_external).unwrap();
    let before = canon_elements(file, &g1.annotations.compile_time[0].elements);
    let encoded = encode(file).expect("encode");
    let file2 = decode(&encoded).expect("decode re-encoded");
    let g2 = file2.classes.values().find(|c| !c.is_external).unwrap();
    let after = canon_elements(&file2, &g2.annotations.compile_time[0].elements);
    (before, after)
}

#[test]
fn scalar_tags_all_decode() {
    let mut b = Builder::new();
    b.set_api(12, "beta1");
    let cls = b.add_global_class();
    b.class_set_source_lang(cls, SourceLang::EcmaScript);
    let s = b.add_string("sval");
    let rec = b.add_foreign_class("LRec;");

    let elems: Vec<AnnotationElemDefEx> = vec![
        (b.add_string("b1"), b'1', AnnotationElemValue::Scalar(1)),
        (b.add_string("i8"), b'2', AnnotationElemValue::Scalar(0xfe)),
        (b.add_string("u8"), b'3', AnnotationElemValue::Scalar(0xff)),
        (
            b.add_string("i16"),
            b'4',
            AnnotationElemValue::Scalar(0xfffe),
        ),
        (
            b.add_string("u16"),
            b'5',
            AnnotationElemValue::Scalar(0xffff),
        ),
        (
            b.add_string("i32"),
            b'6',
            AnnotationElemValue::Scalar(0xfffffffe),
        ),
        (
            b.add_string("u32"),
            b'7',
            AnnotationElemValue::Scalar(0xffffffff),
        ),
        (
            b.add_string("i64"),
            b'8',
            AnnotationElemValue::Scalar64(i64::MIN as u64),
        ),
        (
            b.add_string("u64"),
            b'9',
            AnnotationElemValue::Scalar64(u64::MAX),
        ),
        (
            b.add_string("f32"),
            b'A',
            AnnotationElemValue::Scalar(1.5f32.to_bits()),
        ),
        (
            b.add_string("f64"),
            b'B',
            AnnotationElemValue::Scalar64(2.5f64.to_bits()),
        ),
        (
            b.add_string("str"),
            b'C',
            AnnotationElemValue::EntityRef(s.as_raw()),
        ),
        (
            b.add_string("rec"),
            b'D',
            AnnotationElemValue::EntityRef(rec.as_raw()),
        ),
        (b.add_string("void"), b'I', AnnotationElemValue::Scalar(0)),
        (b.add_string("sn"), b'*', AnnotationElemValue::Scalar(0)),
    ]
    .into_iter()
    .map(|(name, tag, value)| AnnotationElemDefEx { name, tag, value })
    .collect();

    let ann = b.create_annotation_ex(cls, &elems);
    b.class_add_runtime_annotation(cls, ann);

    let data = finish(&mut b, cls);
    let file = decode(&data).expect("decode");
    let g = file.classes.values().find(|c| !c.is_external).unwrap();
    let ann = &g.annotations.compile_time[0];
    assert_eq!(ann.elements.len(), 15);

    let vals: Vec<&AnnotationValue> = ann.elements.iter().map(|e| &e.value).collect();
    assert_eq!(vals[0], &AnnotationValue::Bool(true));
    assert_eq!(vals[1], &AnnotationValue::I8(-2));
    assert_eq!(vals[2], &AnnotationValue::U8(0xff));
    assert_eq!(vals[3], &AnnotationValue::I16(-2));
    assert_eq!(vals[4], &AnnotationValue::U16(0xffff));
    assert_eq!(vals[5], &AnnotationValue::I32(-2));
    assert_eq!(vals[6], &AnnotationValue::U32(0xffffffff));
    assert_eq!(vals[7], &AnnotationValue::I64(i64::MIN));
    assert_eq!(vals[8], &AnnotationValue::U64(u64::MAX));
    assert_eq!(vals[9], &AnnotationValue::F32(1.5));
    assert_eq!(vals[10], &AnnotationValue::F64(2.5));
    assert_eq!(vals[11], &AnnotationValue::String(*vals[11].as_str_sid()));
    let rec_sid = match vals[12] {
        AnnotationValue::Record(sid) => sid,
        other => panic!("expected Record, got {other:?}"),
    };
    assert_eq!(file.strings.resolve(*rec_sid), Some("LRec;"));
    assert_eq!(vals[13], &AnnotationValue::Void);
    assert_eq!(vals[14], &AnnotationValue::StringNullptr);

    // Encode round-trip: every scalar/entity value kind must survive
    // decode -> encode -> decode unchanged.
    let (before, after) = roundtrip_first_annotation(&file);
    assert_eq!(
        before, after,
        "scalar matrix must round-trip through encode"
    );
}

trait AsStrSid {
    fn as_str_sid(&self) -> &erek_abc_file::StringId;
}
impl AsStrSid for AnnotationValue {
    fn as_str_sid(&self) -> &erek_abc_file::StringId {
        match self {
            AnnotationValue::String(sid) => sid,
            other => panic!("expected String, got {other:?}"),
        }
    }
}

#[test]
fn array_tags_all_decode() {
    let mut b = Builder::new();
    b.set_api(12, "beta1");
    let cls = b.add_global_class();
    b.class_set_source_lang(cls, SourceLang::EcmaScript);
    let s = b.add_string("arr_s");
    let rec = b.add_foreign_class("LRec;");
    let f = b.add_foreign_field(cls, "fx", Type::I32);
    let proto = b.create_proto(Type::Tagged, &[]);
    let fm = b.add_foreign_method(cls, "fm", proto, AccessFlags::PUBLIC);
    let la = b.add_literal_array("arr_la");
    b.literal_array_add_integer(la, 7);

    let elems: Vec<AnnotationElemDefEx> = vec![
        (
            b.add_string("au1"),
            b'K',
            AnnotationElemValue::Array(vec![1, 0]),
        ),
        (
            b.add_string("ai8"),
            b'L',
            AnnotationElemValue::Array(vec![0xfe]),
        ),
        (
            b.add_string("au8"),
            b'M',
            AnnotationElemValue::Array(vec![0xff]),
        ),
        (
            b.add_string("ai16"),
            b'N',
            AnnotationElemValue::Array(vec![0xfffe]),
        ),
        (
            b.add_string("au16"),
            b'O',
            AnnotationElemValue::Array(vec![0xffff]),
        ),
        (
            b.add_string("ai32"),
            b'P',
            AnnotationElemValue::Array(vec![0xfffffffe]),
        ),
        (
            b.add_string("au32"),
            b'Q',
            AnnotationElemValue::Array(vec![0xffffffff]),
        ),
        (
            b.add_string("ai64"),
            b'R',
            AnnotationElemValue::Array64(vec![i64::MIN as u64, (-2i64) as u64]),
        ),
        (
            b.add_string("au64"),
            b'S',
            AnnotationElemValue::Array64(vec![0x0123_4567_89ab_cdef, u64::MAX]),
        ),
        (
            b.add_string("af32"),
            b'T',
            AnnotationElemValue::Array(vec![1.5f32.to_bits()]),
        ),
        (
            b.add_string("af64"),
            b'U',
            AnnotationElemValue::Array64(vec![(-2.5f64).to_bits(), 3.25f64.to_bits()]),
        ),
        (
            b.add_string("astr"),
            b'V',
            AnnotationElemValue::EntityArray(vec![s.as_raw()]),
        ),
        (
            b.add_string("arec"),
            b'W',
            AnnotationElemValue::EntityArray(vec![rec.as_raw()]),
        ),
        (
            b.add_string("aenum"),
            b'Y',
            AnnotationElemValue::EntityArray(vec![f.as_raw()]),
        ),
        (
            b.add_string("ameth"),
            b'X',
            AnnotationElemValue::EntityArray(vec![fm.as_raw()]),
        ),
        // '#' is the SCALAR literal-array tag in the vendored data model
        // (pandasm annotation.h: GetCharAsType '#' -> LITERALARRAY;
        // GetArrayTypeAsChar has no literal-array case — arrays of literal
        // arrays are not representable upstream).
        (
            b.add_string("alla"),
            b'#',
            AnnotationElemValue::EntityRef(la.as_raw()),
        ),
    ]
    .into_iter()
    .map(|(name, tag, value)| AnnotationElemDefEx { name, tag, value })
    .collect();

    let ann = b.create_annotation_ex(cls, &elems);
    b.class_add_runtime_annotation(cls, ann);

    let data = finish(&mut b, cls);
    let file = decode(&data).expect("decode");
    let g = file.classes.values().find(|c| !c.is_external).unwrap();
    let ann = &g.annotations.compile_time[0];
    assert_eq!(ann.elements.len(), 16);

    let vals: Vec<&AnnotationValue> = ann.elements.iter().map(|e| &e.value).collect();
    // Scalar arrays decode per element type (K..U).
    assert_eq!(
        vals[0],
        &AnnotationValue::Array {
            tag: b'K',
            values: vec![AnnotationValue::Bool(true), AnnotationValue::Bool(false)]
        }
    );
    assert_eq!(
        vals[1],
        &AnnotationValue::Array {
            tag: b'L',
            values: vec![AnnotationValue::I8(-2)]
        }
    );
    assert_eq!(
        vals[2],
        &AnnotationValue::Array {
            tag: b'M',
            values: vec![AnnotationValue::U8(0xff)]
        }
    );
    assert_eq!(
        vals[3],
        &AnnotationValue::Array {
            tag: b'N',
            values: vec![AnnotationValue::I16(-2)]
        }
    );
    assert_eq!(
        vals[4],
        &AnnotationValue::Array {
            tag: b'O',
            values: vec![AnnotationValue::U16(0xffff)]
        }
    );
    assert_eq!(
        vals[5],
        &AnnotationValue::Array {
            tag: b'P',
            values: vec![AnnotationValue::I32(-2)]
        }
    );
    assert_eq!(
        vals[6],
        &AnnotationValue::Array {
            tag: b'Q',
            values: vec![AnnotationValue::U32(0xffffffff)]
        }
    );
    assert_eq!(
        vals[7],
        &AnnotationValue::Array {
            tag: b'R',
            values: vec![AnnotationValue::I64(i64::MIN), AnnotationValue::I64(-2)]
        }
    );
    assert_eq!(
        vals[8],
        &AnnotationValue::Array {
            tag: b'S',
            values: vec![
                AnnotationValue::U64(0x0123_4567_89ab_cdef),
                AnnotationValue::U64(u64::MAX)
            ]
        }
    );
    assert_eq!(
        vals[9],
        &AnnotationValue::Array {
            tag: b'T',
            values: vec![AnnotationValue::F32(1.5)]
        }
    );
    assert_eq!(
        vals[10],
        &AnnotationValue::Array {
            tag: b'U',
            values: vec![AnnotationValue::F64(-2.5), AnnotationValue::F64(3.25)]
        }
    );
    // Entity arrays.
    match vals[11] {
        AnnotationValue::Array { tag, values } => {
            assert_eq!(*tag, b'V');
            assert_eq!(values.len(), 1);
            match &values[0] {
                AnnotationValue::String(sid) => {
                    assert_eq!(file.strings.resolve(*sid), Some("arr_s"))
                }
                other => panic!("expected String element, got {other:?}"),
            }
        }
        other => panic!("expected V array, got {other:?}"),
    }
    match vals[12] {
        AnnotationValue::Array { tag, values } => {
            assert_eq!(*tag, b'W');
            match &values[0] {
                AnnotationValue::Record(sid) => {
                    assert_eq!(file.strings.resolve(*sid), Some("LRec;"))
                }
                other => panic!("expected Record element, got {other:?}"),
            }
        }
        other => panic!("expected W array, got {other:?}"),
    }
    match vals[13] {
        AnnotationValue::Array { tag, values } => {
            assert_eq!(*tag, b'Y');
            match &values[0] {
                AnnotationValue::Enum { name, .. } => {
                    assert_eq!(file.strings.resolve(*name), Some("fx"))
                }
                other => panic!("expected Enum element, got {other:?}"),
            }
        }
        other => panic!("expected Y array, got {other:?}"),
    }
    match vals[14] {
        AnnotationValue::Array { tag, values } => {
            assert_eq!(*tag, b'X');
            match &values[0] {
                AnnotationValue::Method { name, .. } => {
                    assert_eq!(file.strings.resolve(*name), Some("fm"))
                }
                other => panic!("expected Method element, got {other:?}"),
            }
        }
        other => panic!("expected X array, got {other:?}"),
    }
    // The scalar '#' element decodes as the literal array's contents.
    match vals[15] {
        AnnotationValue::LiteralArray(vals_la) => {
            // the referenced array holds one INTEGER 7
            assert_eq!(vals_la.len(), 1);
            match &vals_la[0] {
                erek_abc_file::LiteralValue::Integer(7) => {}
                other => panic!("expected Integer(7) in referenced array, got {other:?}"),
            }
        }
        other => panic!("expected scalar # literal array, got {other:?}"),
    }
}

#[test]
fn nested_annotation_and_method_handle_decode() {
    let mut b = Builder::new();
    b.set_api(12, "beta1");
    let cls = b.add_global_class();
    b.class_set_source_lang(cls, SourceLang::EcmaScript);
    let proto = b.create_proto(Type::Tagged, &[]);
    let m = b.class_add_method(cls, "target", proto, AccessFlags::PUBLIC, &[0x65], 1, 0);
    b.method_set_source_lang(m, SourceLang::EcmaScript);

    let k = b.add_string("k");
    let inner = b.create_annotation_ex(
        cls,
        &[AnnotationElemDefEx {
            name: k,
            tag: b'7',
            value: AnnotationElemValue::Scalar(9),
        }],
    );
    let mh = b.create_method_handle(4, m.as_raw()); // INVOKE_STATIC → target method

    let nested_name = b.add_string("nested");
    let mh_name = b.add_string("mh");
    let ann = b.create_annotation_ex(
        cls,
        &[
            AnnotationElemDefEx {
                name: nested_name,
                tag: b'G',
                value: AnnotationElemValue::EntityRef(inner.as_raw()),
            },
            AnnotationElemDefEx {
                name: mh_name,
                tag: b'J',
                value: AnnotationElemValue::EntityRef(mh.as_raw()),
            },
        ],
    );
    b.class_add_runtime_annotation(cls, ann);

    let data = finish(&mut b, cls);
    let file = decode(&data).expect("decode");
    let g = file.classes.values().find(|c| !c.is_external).unwrap();
    let ann = &g.annotations.compile_time[0];
    assert_eq!(ann.elements.len(), 2);

    match &ann.elements[0].value {
        AnnotationValue::Annotation(nested) => {
            assert_eq!(nested.elements.len(), 1);
            assert_eq!(nested.elements[0].value, AnnotationValue::U32(9));
        }
        other => panic!("expected nested Annotation, got {other:?}"),
    }
    match &ann.elements[1].value {
        AnnotationValue::MethodHandle(mh) => {
            assert_eq!(mh.handle_type as u8, 4);
            assert_eq!(
                file.strings.resolve(mh.entity),
                Some("target"),
                "method handle entity must resolve to the target method name"
            );
        }
        other => panic!("expected MethodHandle, got {other:?}"),
    }

    // Encode round-trip: nested annotations and method handles must survive
    // decode -> encode -> decode unchanged.
    let (before, after) = roundtrip_first_annotation(&file);
    assert_eq!(
        before, after,
        "nested annotation + method handle must round-trip through encode"
    );
}

// ---------------------------------------------------------------------------
// Encode-side matrix (decode -> encode -> decode)
// ---------------------------------------------------------------------------

/// Minimal base file: one global class with one trivial method, decoded to
/// a model for hand-mutation.
fn base_model() -> erek_abc_file::File {
    let mut b = Builder::new();
    b.set_api(12, "beta1");
    let cls = b.add_global_class();
    b.class_set_source_lang(cls, SourceLang::EcmaScript);
    let data = finish(&mut b, cls);
    decode(&data).expect("decode base")
}

/// The full array-tag matrix (K..U scalar arrays, V/W entity arrays, X/Y
/// member arrays, '#' literal array) through encode. Unlike
/// `array_tags_all_decode` — whose Method/Enum elements reference FOREIGN
/// members and therefore cannot re-encode (unresolvable references are a
/// loud error by contract, audit #6/#7) — the member elements here reference
/// LOCAL entities so the model round-trips.
#[test]
fn array_tags_all_encode_roundtrip() {
    let mut b = Builder::new();
    b.set_api(12, "beta1");
    let cls = b.add_global_class();
    b.class_set_source_lang(cls, SourceLang::EcmaScript);
    let s = b.add_string("arr_s");
    let rec = b.add_foreign_class("LRec;");
    // Local members: resolvable on re-encode.
    let fld = b.class_add_field(cls, "local_field", Type::I32, AccessFlags::PUBLIC);
    let proto = b.create_proto(Type::Tagged, &[]);
    let local = b.class_add_method(
        cls,
        "local_method",
        proto,
        AccessFlags::PUBLIC,
        &[0x65],
        1,
        0,
    );
    b.method_set_source_lang(local, SourceLang::EcmaScript);
    let la = b.add_literal_array("arr_la");
    b.literal_array_add_integer(la, 7);

    let elems: Vec<AnnotationElemDefEx> = vec![
        (
            b.add_string("au1"),
            b'K',
            AnnotationElemValue::Array(vec![1, 0]),
        ),
        (
            b.add_string("ai8"),
            b'L',
            AnnotationElemValue::Array(vec![0xfe]),
        ),
        (
            b.add_string("au8"),
            b'M',
            AnnotationElemValue::Array(vec![0xff]),
        ),
        (
            b.add_string("ai16"),
            b'N',
            AnnotationElemValue::Array(vec![0xfffe]),
        ),
        (
            b.add_string("au16"),
            b'O',
            AnnotationElemValue::Array(vec![0xffff]),
        ),
        (
            b.add_string("ai32"),
            b'P',
            AnnotationElemValue::Array(vec![0xfffffffe]),
        ),
        (
            b.add_string("au32"),
            b'Q',
            AnnotationElemValue::Array(vec![0xffffffff]),
        ),
        (
            b.add_string("ai64"),
            b'R',
            AnnotationElemValue::Array64(vec![i64::MIN as u64, (-2i64) as u64]),
        ),
        (
            b.add_string("au64"),
            b'S',
            AnnotationElemValue::Array64(vec![0x0123_4567_89ab_cdef, u64::MAX]),
        ),
        (
            b.add_string("af32"),
            b'T',
            AnnotationElemValue::Array(vec![1.5f32.to_bits()]),
        ),
        (
            b.add_string("af64"),
            b'U',
            AnnotationElemValue::Array64(vec![(-2.5f64).to_bits(), 3.25f64.to_bits()]),
        ),
        (
            b.add_string("astr"),
            b'V',
            AnnotationElemValue::EntityArray(vec![s.as_raw()]),
        ),
        (
            b.add_string("arec"),
            b'W',
            AnnotationElemValue::EntityArray(vec![rec.as_raw()]),
        ),
        (
            b.add_string("aenum"),
            b'Y',
            AnnotationElemValue::EntityArray(vec![fld.as_raw()]),
        ),
        (
            b.add_string("ameth"),
            b'X',
            AnnotationElemValue::EntityArray(vec![local.as_raw()]),
        ),
        (
            b.add_string("alla"),
            b'#',
            AnnotationElemValue::EntityRef(la.as_raw()),
        ),
    ]
    .into_iter()
    .map(|(name, tag, value)| AnnotationElemDefEx { name, tag, value })
    .collect();

    let ann = b.create_annotation_ex(cls, &elems);
    b.class_add_runtime_annotation(cls, ann);

    let data = finish(&mut b, cls);
    let file = decode(&data).expect("decode");
    let g = file.classes.values().find(|c| !c.is_external).unwrap();
    let ann = &g.annotations.compile_time[0];
    assert_eq!(ann.elements.len(), 16);
    // Spot-check the member references resolved to the LOCAL entities.
    match &ann.elements[13].value {
        AnnotationValue::Array { tag, values } => {
            assert_eq!(*tag, b'Y');
            match &values[0] {
                AnnotationValue::Enum { name, .. } => {
                    assert_eq!(file.strings.resolve(*name), Some("local_field"))
                }
                other => panic!("expected Enum element, got {other:?}"),
            }
        }
        other => panic!("expected Y array, got {other:?}"),
    }
    match &ann.elements[14].value {
        AnnotationValue::Array { tag, values } => {
            assert_eq!(*tag, b'X');
            match &values[0] {
                AnnotationValue::Method { name, .. } => {
                    assert_eq!(file.strings.resolve(*name), Some("local_method"))
                }
                other => panic!("expected Method element, got {other:?}"),
            }
        }
        other => panic!("expected X array, got {other:?}"),
    }

    let (before, after) = roundtrip_first_annotation(&file);
    assert_eq!(before, after, "array matrix must round-trip through encode");
}

/// Scalar Method ('E') and Enum ('F') elements plus method handles of BOTH
/// operation classes: field ops (handle_type 0-3, `is_field_op() == true`)
/// and method ops (4-8). The field-op handle drives the field-resolution
/// branch of the encoder's method-handle arm.
#[test]
fn scalar_method_enum_and_handles_encode_roundtrip() {
    let mut b = Builder::new();
    b.set_api(12, "beta1");
    let cls = b.add_global_class();
    b.class_set_source_lang(cls, SourceLang::EcmaScript);
    let proto = b.create_proto(Type::Tagged, &[]);
    let target = b.class_add_method(cls, "target", proto, AccessFlags::PUBLIC, &[0x65], 1, 0);
    b.method_set_source_lang(target, SourceLang::EcmaScript);
    let fld = b.class_add_field(cls, "f0", Type::I32, AccessFlags::PUBLIC);

    let mh_field = b.create_method_handle(MethodHandleType::PutStatic as u8, fld.as_raw());
    let mh_method = b.create_method_handle(MethodHandleType::InvokeStatic as u8, target.as_raw());

    let elems: Vec<AnnotationElemDefEx> = vec![
        (
            b.add_string("m"),
            b'E',
            AnnotationElemValue::EntityRef(target.as_raw()),
        ),
        (
            b.add_string("e"),
            b'F',
            AnnotationElemValue::EntityRef(fld.as_raw()),
        ),
        (
            b.add_string("hf"),
            b'J',
            AnnotationElemValue::EntityRef(mh_field.as_raw()),
        ),
        (
            b.add_string("hm"),
            b'J',
            AnnotationElemValue::EntityRef(mh_method.as_raw()),
        ),
    ]
    .into_iter()
    .map(|(name, tag, value)| AnnotationElemDefEx { name, tag, value })
    .collect();
    let ann = b.create_annotation_ex(cls, &elems);
    b.class_add_runtime_annotation(cls, ann);

    let data = finish(&mut b, cls);
    let file = decode(&data).expect("decode");
    let g = file.classes.values().find(|c| !c.is_external).unwrap();
    let ann = &g.annotations.compile_time[0];
    assert_eq!(ann.elements.len(), 4);
    match &ann.elements[0].value {
        AnnotationValue::Method {
            name,
            method,
            offset,
        } => {
            assert_eq!(file.strings.resolve(*name), Some("target"));
            assert!(method.is_some());
            assert_ne!(*offset, 0);
        }
        other => panic!("expected Method, got {other:?}"),
    }
    match &ann.elements[1].value {
        AnnotationValue::Enum { name, .. } => {
            assert_eq!(file.strings.resolve(*name), Some("f0"));
        }
        other => panic!("expected Enum, got {other:?}"),
    }
    match &ann.elements[2].value {
        AnnotationValue::MethodHandle(mh) => {
            assert_eq!(mh.handle_type, MethodHandleType::PutStatic);
            assert!(mh.handle_type.is_field_op());
            assert_eq!(file.strings.resolve(mh.entity), Some("f0"));
        }
        other => panic!("expected field-op MethodHandle, got {other:?}"),
    }
    match &ann.elements[3].value {
        AnnotationValue::MethodHandle(mh) => {
            assert_eq!(mh.handle_type, MethodHandleType::InvokeStatic);
            assert!(!mh.handle_type.is_field_op());
            assert_eq!(file.strings.resolve(mh.entity), Some("target"));
        }
        other => panic!("expected method-op MethodHandle, got {other:?}"),
    }

    let (before, after) = roundtrip_first_annotation(&file);
    assert_eq!(
        before, after,
        "Method/Enum/handle elements must round-trip through encode"
    );
}

/// Arrays of method handles ('@') and of nested annotations ('Z'): both
/// entity-array kinds the corpus never carries.
#[test]
fn handle_and_annotation_arrays_encode_roundtrip() {
    let mut b = Builder::new();
    b.set_api(12, "beta1");
    let cls = b.add_global_class();
    b.class_set_source_lang(cls, SourceLang::EcmaScript);
    let proto = b.create_proto(Type::Tagged, &[]);
    let target = b.class_add_method(cls, "target", proto, AccessFlags::PUBLIC, &[0x65], 1, 0);
    b.method_set_source_lang(target, SourceLang::EcmaScript);
    let fld = b.class_add_field(cls, "f0", Type::I32, AccessFlags::PUBLIC);

    let k = b.add_string("k");
    let inner = b.create_annotation_ex(
        cls,
        &[AnnotationElemDefEx {
            name: k,
            tag: b'7',
            value: AnnotationElemValue::Scalar(9),
        }],
    );
    let mh_field = b.create_method_handle(MethodHandleType::GetInstance as u8, fld.as_raw());
    let mh_method = b.create_method_handle(MethodHandleType::InvokeStatic as u8, target.as_raw());

    let elems: Vec<AnnotationElemDefEx> = vec![
        (
            b.add_string("mhs"),
            b'@',
            AnnotationElemValue::EntityArray(vec![mh_field.as_raw(), mh_method.as_raw()]),
        ),
        (
            b.add_string("anns"),
            b'Z',
            AnnotationElemValue::EntityArray(vec![inner.as_raw()]),
        ),
    ]
    .into_iter()
    .map(|(name, tag, value)| AnnotationElemDefEx { name, tag, value })
    .collect();
    let ann = b.create_annotation_ex(cls, &elems);
    b.class_add_runtime_annotation(cls, ann);

    let data = finish(&mut b, cls);
    let file = decode(&data).expect("decode");
    let g = file.classes.values().find(|c| !c.is_external).unwrap();
    let ann = &g.annotations.compile_time[0];
    assert_eq!(ann.elements.len(), 2);

    match &ann.elements[0].value {
        AnnotationValue::Array { tag, values } => {
            assert_eq!(*tag, b'@');
            assert_eq!(values.len(), 2);
            match &values[0] {
                AnnotationValue::MethodHandle(mh) => {
                    assert_eq!(mh.handle_type, MethodHandleType::GetInstance);
                    assert_eq!(file.strings.resolve(mh.entity), Some("f0"));
                }
                other => panic!("expected MethodHandle element, got {other:?}"),
            }
            match &values[1] {
                AnnotationValue::MethodHandle(mh) => {
                    assert_eq!(mh.handle_type, MethodHandleType::InvokeStatic);
                    assert_eq!(file.strings.resolve(mh.entity), Some("target"));
                }
                other => panic!("expected MethodHandle element, got {other:?}"),
            }
        }
        other => panic!("expected @ array, got {other:?}"),
    }
    match &ann.elements[1].value {
        AnnotationValue::Array { tag, values } => {
            assert_eq!(*tag, b'Z');
            assert_eq!(values.len(), 1);
            match &values[0] {
                AnnotationValue::Annotation(inner) => {
                    assert_eq!(inner.elements.len(), 1);
                    assert_eq!(inner.elements[0].value, AnnotationValue::U32(9));
                }
                other => panic!("expected nested Annotation element, got {other:?}"),
            }
        }
        other => panic!("expected Z array, got {other:?}"),
    }

    let (before, after) = roundtrip_first_annotation(&file);
    assert_eq!(
        before, after,
        "handle/annotation arrays must round-trip through encode"
    );
}

/// Void and StringNullptr array elements carry no payload; the 32-bit
/// builder array ABI encodes them as 0. Pin that mapping exactly.
#[test]
fn array_void_and_nullptr_elems_encode_as_zero() {
    let mut file = base_model();
    let desc = file.strings.get_or_intern("LAnno;");
    let name = file.strings.get_or_intern("vals");
    let cls = file.classes.values_mut().find(|c| !c.is_external).unwrap();
    cls.annotations.compile_time.push(Annotation {
        class_descriptor: desc,
        elements: vec![AnnotationElem {
            name,
            value: AnnotationValue::Array {
                tag: b'Q',
                values: vec![
                    AnnotationValue::U32(7),
                    AnnotationValue::Void,
                    AnnotationValue::StringNullptr,
                ],
            },
        }],
    });

    let encoded = encode(&file).expect("encode");
    let file2 = decode(&encoded).expect("decode re-encoded");
    let g2 = file2.classes.values().find(|c| !c.is_external).unwrap();
    let ann = &g2.annotations.compile_time[0];
    assert_eq!(
        ann.elements[0].value,
        AnnotationValue::Array {
            tag: b'Q',
            values: vec![
                AnnotationValue::U32(7),
                AnnotationValue::U32(0),
                AnnotationValue::U32(0)
            ]
        },
        "Void/StringNullptr array elements encode as 0 (32-bit array ABI)"
    );
}

/// An annotation-embedded literal array holding every `LiteralValue` kind,
/// driven through `encode_literal_value_simple`: scalar kinds, all five
/// method-reference kinds (by source offset AND by the offset-0 name
/// fallback for hand-built models), index kinds, a nested literal-array
/// reference, and each typed-array kind (as its own trailing element —
/// upstream emits an ARRAY_* item only as the LAST item of an array).
#[test]
fn annotation_embedded_literal_array_all_kinds_encode_roundtrip() {
    let mut file = base_model();
    let target_idx = erek_abc_file::MethodIdx(0);
    assert_eq!(
        file.method_by_idx(target_idx)
            .and_then(|(_, _, m)| file.strings.resolve(m.name)),
        Some("func_main_0")
    );

    let desc = file.strings.get_or_intern("LAnno;");
    let str_sid = file.strings.get_or_intern("embedded_str");
    let impl_sid = file.strings.get_or_intern("LImpl;");
    let name = |file: &mut erek_abc_file::File, s: &str| file.strings.get_or_intern(s);

    file.literal_arrays
        .push(erek_abc_file::LiteralArray::new(vec![
            LiteralValue::Integer(0x4242),
            LiteralValue::String(str_sid),
        ]));

    // Includes a nested `LiteralValue::LiteralArray` in the middle of the
    // matrix followed by trailing items (#32-File: deferred `ann_la_*`
    // population ensures nested references resolve to live builder handles
    // without shifting subsequent elements).
    let matrix: Vec<LiteralValue> = vec![
        LiteralValue::Bool(true),
        LiteralValue::Integer8(5),
        LiteralValue::Integer(42),
        LiteralValue::Float(1.5),
        LiteralValue::Double(2.5),
        LiteralValue::String(str_sid),
        LiteralValue::LiteralArray(erek_abc_file::LiteralArrayIdx(0)),
        LiteralValue::Method(target_idx),
        LiteralValue::GeneratorMethod(target_idx),
        LiteralValue::AsyncGeneratorMethod(target_idx),
        LiteralValue::Getter(target_idx),
        LiteralValue::Setter(target_idx),
        LiteralValue::Accessor(1),
        LiteralValue::MethodAffiliate(9),
        LiteralValue::LiteralBufferIndex(erek_abc_file::LiteralArrayIdx(0)),
        LiteralValue::BuiltinTypeIndex(3),
        LiteralValue::EtsImplements(impl_sid),
        LiteralValue::NullValue(0),
    ];
    let typed_arrays = [
        LiteralValue::ArrayU1(vec![true, false]),
        LiteralValue::ArrayU8(vec![1, 2]),
        LiteralValue::ArrayI8(vec![-1, 2]),
        LiteralValue::ArrayU16(vec![300, 400]),
        LiteralValue::ArrayI16(vec![-300, 400]),
        LiteralValue::ArrayU32(vec![100_000]),
        LiteralValue::ArrayI32(vec![-100_000]),
        LiteralValue::ArrayU64(vec![1 << 40]),
        LiteralValue::ArrayI64(vec![-(1 << 40)]),
        LiteralValue::ArrayF32(vec![1.25]),
        LiteralValue::ArrayF64(vec![-2.75]),
        LiteralValue::ArrayString(vec![str_sid]),
    ];

    let mut elements = vec![
        AnnotationElem {
            name: name(&mut file, "matrix"),
            value: AnnotationValue::LiteralArray(matrix),
        },
        AnnotationElem {
            // Nested annotation carrying its own literal array: drives the
            // nested-Annotation arms of validate_annotation_arrays and
            // count_annotation_literal_arrays plus the recursive encode.
            name: name(&mut file, "nested"),
            value: AnnotationValue::Annotation(Box::new(Annotation {
                class_descriptor: desc,
                elements: vec![AnnotationElem {
                    name: name(&mut file, "inner_la"),
                    value: AnnotationValue::LiteralArray(vec![LiteralValue::Integer(7)]),
                }],
            })),
        },
    ];
    // Each typed array as its own trailing element (see doc comment).
    for (i, v) in typed_arrays.into_iter().enumerate() {
        elements.push(AnnotationElem {
            name: name(&mut file, &format!("arr{i}")),
            value: AnnotationValue::LiteralArray(vec![v]),
        });
    }

    let cls = file.classes.values_mut().find(|c| !c.is_external).unwrap();
    cls.annotations.compile_time.push(Annotation {
        class_descriptor: desc,
        elements,
    });

    let (before, after) = roundtrip_first_annotation(&file);
    assert_eq!(
        before, after,
        "embedded literal matrix must round-trip through encode"
    );
}

/// Every annotation category on every target: class/method/field ×
/// compile_time/runtime/compile_time_type/runtime_type, plus param
/// annotations (both buckets) on a method with a reference-typed argument.
/// Drives the 12 `encode_annotations_on` attach arms, the four field/method
/// Builder wrappers, and the param-annotation fold.
#[test]
fn annotation_categories_encode_roundtrip() {
    let mut file = base_model();

    let desc = file.strings.get_or_intern("LAnno;");
    let ref_desc = file.strings.get_or_intern("LWidget;");
    let mk_ann = |file: &mut erek_abc_file::File, elem: &str, v: u32| {
        let name = file.strings.get_or_intern(elem);
        Annotation {
            class_descriptor: desc,
            elements: vec![AnnotationElem {
                name,
                value: AnnotationValue::U32(v),
            }],
        }
    };

    // Build every annotation first (each mk_ann needs &mut file for the
    // pool), then mutate the model.
    let class_anns = [
        mk_ann(&mut file, "c1", 1),
        mk_ann(&mut file, "c2", 2),
        mk_ann(&mut file, "c3", 3),
        mk_ann(&mut file, "c4", 4),
    ];
    let field_anns = [
        mk_ann(&mut file, "f1", 11),
        mk_ann(&mut file, "f2", 12),
        mk_ann(&mut file, "f3", 13),
        mk_ann(&mut file, "f4", 14),
    ];
    let method_anns = [
        mk_ann(&mut file, "m1", 21),
        mk_ann(&mut file, "m2", 22),
        mk_ann(&mut file, "m3", 23),
        mk_ann(&mut file, "m4", 24),
    ];
    let param_compile = mk_ann(&mut file, "p1", 31);
    let param_runtime = mk_ann(&mut file, "p2", 32);
    let field_name = file.strings.get_or_intern("fld");
    let main_name = file.strings.get("func_main_0").expect("method name");

    let [c1, c2, c3, c4] = class_anns;
    let [f1, f2, f3, f4] = field_anns;
    let [m1, m2, m3, m4] = method_anns;

    let cls = file.classes.values_mut().find(|c| !c.is_external).unwrap();
    // One annotation per category bucket on the class.
    cls.annotations.compile_time.push(c1);
    cls.annotations.runtime.push(c2);
    cls.annotations.compile_time_type.push(c3);
    cls.annotations.runtime_type.push(c4);

    // A field carrying all four categories.
    cls.fields.push(erek_abc_file::Field {
        name: field_name,
        offset: 0,
        field_type: Type::I32,
        access_flags: AccessFlags::PUBLIC,
        is_external: false,
        initial_value: None,
        annotations: erek_abc_file::Annotations {
            compile_time: vec![f1],
            runtime: vec![f2],
            compile_time_type: vec![f3],
            runtime_type: vec![f4],
        },
    });

    // All four categories on the method, a reference-typed arg, and param
    // annotations in both buckets.
    let m = cls
        .methods
        .iter_mut()
        .find(|m| m.name == main_name)
        .unwrap();
    m.annotations.compile_time.push(m1);
    m.annotations.runtime.push(m2);
    m.annotations.compile_time_type.push(m3);
    m.annotations.runtime_type.push(m4);
    m.arg_types = vec![Type::Reference(ref_desc)];
    m.param_annotations.compile_time = vec![vec![param_compile]];
    m.param_annotations.runtime = vec![vec![param_runtime]];

    let encoded = encode(&file).expect("encode");
    let file2 = decode(&encoded).expect("decode re-encoded");

    /// All U32 annotation values across the four buckets of one target.
    fn all_u32s(anns: &erek_abc_file::Annotations) -> Vec<u32> {
        let mut v: Vec<u32> = [
            &anns.compile_time,
            &anns.runtime,
            &anns.compile_time_type,
            &anns.runtime_type,
        ]
        .into_iter()
        .flat_map(|bucket| bucket.iter())
        .flat_map(|a| a.elements.iter())
        .filter_map(|e| match e.value {
            AnnotationValue::U32(v) => Some(v),
            _ => None,
        })
        .collect();
        v.sort_unstable();
        v
    }

    let g2 = file2.classes.values().find(|c| !c.is_external).unwrap();
    assert_eq!(all_u32s(&g2.annotations), vec![1, 2, 3, 4]);
    assert_eq!(all_u32s(&g2.fields[0].annotations), vec![11, 12, 13, 14]);
    let m2 = g2
        .methods
        .iter()
        .find(|m| file2.strings.resolve(m.name) == Some("func_main_0"))
        .expect("method");
    assert_eq!(all_u32s(&m2.annotations), vec![21, 22, 23, 24]);
    // Param annotations fold to one bucket pair-wise (contract, finding #9):
    // both values land on param 0 regardless of the sealed category.
    let param_vals: Vec<u32> = m2
        .param_annotations
        .compile_time
        .iter()
        .chain(m2.param_annotations.runtime.iter())
        .flat_map(|v| v.iter())
        .flat_map(|a| a.elements.iter())
        .filter_map(|e| match e.value {
            AnnotationValue::U32(v) => Some(v),
            _ => None,
        })
        .collect();
    assert_eq!(param_vals, vec![31, 32]);
}
