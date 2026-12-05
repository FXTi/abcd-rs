//! Coverage for the metadata half of the v0.2 lift
//! (erek-abc-lift/src/metadata.rs): the TS/ArkTS-shaped inputs ets2panda
//! produces but es2abc (the whole 5517-fixture corpus) never does —
//! modifier flags (PRIVATE/PROTECTED/FINAL/ENUM), TypeScript/ArkTs
//! source languages, typed protos, I64/F32/F64 field initial values,
//! the full annotation element-kind matrix, external (body-less)
//! methods, and the debug-record edge guards — plus the hand-built
//! error paths (dangling descriptors/names, MalformedModuleData).
//!
//! Two construction styles, per shape:
//! - **Builder round-trip** (encode → decode → lift) for shapes the
//!   vendored writer/reader pair round-trips (probe-verified:
//!   class flags, source langs, api-9 typed protos, field values, the
//!   annotation matrix, function kinds except CONSTRUCTOR).
//! - **Struct-literal models** (the lift_unit.rs precedent) for shapes
//!   the Builder cannot express: dangling ids, body-less external
//!   methods, the CONSTRUCTOR access flag (the Builder drops it),
//!   empty debug records, `typeSummaryOffset` `LiteralArrayRef` fields.

use std::collections::HashMap;

use erek_abc_file::{
    AccessFlags, AnnotationElemDefEx, AnnotationElemValue, Builder, FieldValue, FileType,
    FunctionKind as FileFunctionKind, MethodDebugInfo, SourceLang as FileSourceLang, Type, Version,
    decode,
};
use erek_abc_isa::{Bytecode, encode as encode_bytecodes};
use erek_abc_lift::{LiftError, lift_file};
use erek_ir::{AnnValue, Const, FunctionKind, Modifiers, SourceLang, StaticTy, Ty};

fn verify_clean(m: &erek_ir::Module) {
    let report = erek_ir::verify_module(m);
    assert!(
        report.errors.is_empty(),
        "verifier errors: {:?}",
        report.errors
    );
}

fn resolve(m: &erek_ir::Module, s: erek_ir::Sym) -> &str {
    m.sym.resolve(s).expect("dangling sym")
}

/// The class-table index of the class with the given descriptor.
fn class_id_of(m: &erek_ir::Module, descriptor: &str) -> erek_ir::ClassId {
    m.classes
        .iter()
        .position(|c| resolve(m, c.descriptor) == descriptor)
        .map(|i| erek_ir::ClassId::new(i as u32))
        .expect("class present")
}

// ── modifiers(): PRIVATE / PROTECTED / FINAL / ENUM ──────────────────

#[test]
fn class_modifiers_map_all_flag_bits() {
    // metadata.rs:45,48,54,63 — es2abc-JS classes never carry these
    // JVM-legacy bits; ets2panda does.
    let mut b = Builder::new();
    b.set_api(12, "");
    let cls = b.add_class("LFlags;");
    b.class_set_access_flags(
        cls,
        AccessFlags::PUBLIC
            | AccessFlags::PRIVATE
            | AccessFlags::PROTECTED
            | AccessFlags::FINAL
            | AccessFlags::ENUM,
    );
    let g = b.add_global_class();
    let proto = b.create_proto(Type::Void, &[]);
    let (code, _) = encode_bytecodes(&[Bytecode::Returnundefined]).unwrap();
    b.class_add_method(g, "f", proto, AccessFlags::STATIC, &code, 0, 0);
    let file = decode(&b.finalize().unwrap()).unwrap();

    let m = lift_file(&file).expect("lift");
    verify_clean(&m);
    let mods = &m.classes[class_id_of(&m, "LFlags;").index()].modifiers;
    assert!(mods.contains(Modifiers::PUBLIC));
    assert!(mods.contains(Modifiers::PRIVATE));
    assert!(mods.contains(Modifiers::PROTECTED));
    assert!(mods.contains(Modifiers::FINAL));
    assert!(mods.contains(Modifiers::ENUM));
    assert!(!mods.contains(Modifiers::STATIC), "not set → not mapped");
}

// ── source_lang(): TypeScript / ArkTs ────────────────────────────────

#[test]
fn source_lang_maps_typescript_and_arkts() {
    // metadata.rs:79-80 — every corpus file is '.language ECMAScript'.
    let mut b = Builder::new();
    b.set_api(12, "");
    let ts = b.add_class("LTs;");
    b.class_set_source_lang(ts, FileSourceLang::TypeScript);
    let ark = b.add_class("LArk;");
    b.class_set_source_lang(ark, FileSourceLang::ArkTs);
    let g = b.add_global_class();
    let proto = b.create_proto(Type::Void, &[]);
    let (code, _) = encode_bytecodes(&[Bytecode::Returnundefined]).unwrap();
    b.class_add_method(g, "f", proto, AccessFlags::STATIC, &code, 0, 0);
    let file = decode(&b.finalize().unwrap()).unwrap();

    let m = lift_file(&file).expect("lift");
    verify_clean(&m);
    assert_eq!(
        m.classes[class_id_of(&m, "LTs;").index()].source_lang,
        SourceLang::TypeScript
    );
    assert_eq!(
        m.classes[class_id_of(&m, "LArk;").index()].source_lang,
        SourceLang::ArkTS
    );
}

// ── function_kind(): CONSTRUCTOR flag + AsyncNcFunction ──────────────

/// A minimal struct-literal model: one class with the given methods.
/// The pool is the CALLER's — method/field names were interned in it.
fn model_with_methods(
    mut strings: erek_abc_file::StringPool,
    methods: Vec<erek_abc_file::Method>,
) -> erek_abc_file::File {
    let desc = strings.get_or_intern("LModel;");
    let class = erek_abc_file::Class {
        descriptor: desc,
        name: desc,
        access_flags: AccessFlags::PUBLIC,
        source_lang: FileSourceLang::EcmaScript,
        source_file: None,
        is_external: false,
        super_class: None,
        interfaces: Vec::new(),
        methods,
        fields: Vec::new(),
        annotations: Default::default(),
    };
    erek_abc_file::File {
        version: Version::new(12, 0, 6, 0),
        checksum: 0,
        size: 0,
        file_type: FileType::Dynamic,
        strings,
        classes: [(desc, class)].into_iter().collect(),
        literal_arrays: Vec::new(),
        literal_array_header_offsets: Vec::new(),
    }
}

/// A plain method with a `returnundefined` body.
fn model_method(
    strings: &mut erek_abc_file::StringPool,
    name: &str,
    flags: AccessFlags,
    kind: FileFunctionKind,
) -> erek_abc_file::Method {
    erek_abc_file::Method {
        name: strings.get_or_intern(name),
        offset: 0,
        access_flags: flags,
        function_kind: kind,
        source_lang: FileSourceLang::EcmaScript,
        is_external: false,
        return_type: None,
        arg_types: Vec::new(),
        body: Some(erek_abc_file::MethodBody {
            num_vregs: 0,
            num_args: 0,
            code: erek_abc_file::MethodCode::Decoded(vec![Bytecode::Returnundefined]),
            entities: erek_abc_file::MethodEntities::new(),
            try_blocks: Vec::new(),
            ic_size: None,
        }),
        annotations: Default::default(),
        param_annotations: Default::default(),
        debug: None,
    }
}

#[test]
fn constructor_access_flag_selects_constructor_kind() {
    // metadata.rs:93-94. The Builder drops the CONSTRUCTOR access flag
    // (probe-verified — lift_unit.rs:643-645 documents this), so the
    // shape is a struct-literal model.
    let mut strings = erek_abc_file::StringPool::default();
    let ctor = model_method(
        &mut strings,
        "ctor",
        AccessFlags::PUBLIC | AccessFlags::CONSTRUCTOR,
        FileFunctionKind::None,
    );
    let plain = model_method(
        &mut strings,
        "plain",
        AccessFlags::PUBLIC,
        FileFunctionKind::None,
    );
    let file = model_with_methods(strings, vec![ctor, plain]);
    let m = lift_file(&file).expect("lift");
    verify_clean(&m);
    let kind_of = |name: &str| {
        m.functions
            .iter()
            .find(|f| resolve(&m, f.name) == name)
            .map(|f| f.kind)
            .expect("function")
    };
    assert_eq!(kind_of("ctor"), FunctionKind::Constructor);
    assert_eq!(kind_of("plain"), FunctionKind::Function);
}

#[test]
fn async_nc_function_maps_to_async_arrow() {
    // metadata.rs:101 — the NC ("non-constructible") kinds are arrows.
    let mut b = Builder::new();
    b.set_api(12, "");
    let cls = b.add_global_class();
    let proto = b.create_proto(Type::Void, &[]);
    let (code, _) = encode_bytecodes(&[Bytecode::Returnundefined]).unwrap();
    let m1 = b.class_add_method(cls, "anc", proto, AccessFlags::STATIC, &code, 0, 0);
    b.method_set_function_kind(m1, FileFunctionKind::AsyncNcFunction);
    let file = decode(&b.finalize().unwrap()).unwrap();

    let m = lift_file(&file).expect("lift");
    verify_clean(&m);
    let f = m
        .functions
        .iter()
        .find(|f| resolve(&m, f.name) == "anc")
        .expect("function");
    assert_eq!(f.kind, FunctionKind::AsyncArrow);
}

// ── ty_of(): the typed-proto lattice (api 9 — 12+ carries no shorty) ─

#[test]
fn typed_proto_maps_every_static_type() {
    // metadata.rs:117-130 — typed protos come from ets2panda; es2abc
    // protos are any/void. Probe-verified: api-9 files round-trip
    // proto types (12.x does not — #A7).
    let mut b = Builder::new();
    b.set_api(9, "");
    let cls = b.add_global_class();
    let other = b.add_class("LOther;");
    let mut pool = erek_abc_file::StringPool::default();
    let ref_sid = pool.get_or_intern("LOther;");
    let proto = b.create_proto_ex(
        &Type::Reference(ref_sid),
        Some(other),
        &[
            Type::Reference(ref_sid),
            Type::I8,
            Type::I16,
            Type::U16,
            Type::I64,
            Type::U64,
            Type::F32,
            Type::F64,
        ],
        &[Some(other), None, None, None, None, None, None, None],
    );
    let (code, _) = encode_bytecodes(&[Bytecode::Returnundefined]).unwrap();
    b.class_add_method(cls, "f", proto, AccessFlags::STATIC, &code, 0, 8);
    let file = decode(&b.finalize().unwrap()).unwrap();

    let m = lift_file(&file).expect("lift");
    verify_clean(&m);
    let other_cid = class_id_of(&m, "LOther;");
    let f = &m.functions[0];
    let sig = f.sig.as_ref().expect("api-9 proto carries a signature");
    assert_eq!(
        sig.return_ty,
        Some(Ty::Static(StaticTy::Reference(other_cid)))
    );
    assert_eq!(
        sig.param_tys,
        vec![
            Ty::Static(StaticTy::Reference(other_cid)),
            Ty::Static(StaticTy::I8),
            Ty::Static(StaticTy::I16),
            Ty::Static(StaticTy::U16),
            Ty::Static(StaticTy::I64),
            Ty::Static(StaticTy::U64),
            Ty::Static(StaticTy::F32),
            Ty::Static(StaticTy::F64),
        ]
    );
    // Entry params are typed from the same table (lib.rs:528-531).
    assert_eq!(f.params.len(), 8);
    assert_eq!(m.values[f.params[1].index()].ty, Ty::Static(StaticTy::I8));
}

#[test]
fn unresolvable_reference_type_degrades_to_any() {
    // metadata.rs:128-130 None arm: a Reference whose descriptor is not
    // even a pool string (hand-built) degrades to Ty::Any.
    let mut strings = erek_abc_file::StringPool::default();
    // A StringId from a DIFFERENT pool whose index is out of range here.
    let mut other_pool = erek_abc_file::StringPool::default();
    for i in 0..8 {
        other_pool.get_or_intern(format!("pad{i}"));
    }
    let dangling = other_pool.get_or_intern("LGhost;");
    let mut method = model_method(
        &mut strings,
        "f",
        AccessFlags::PUBLIC,
        FileFunctionKind::None,
    );
    method.arg_types = vec![Type::Reference(dangling)];
    let file = model_with_methods(strings, vec![method]);
    let m = lift_file(&file).expect("lift");
    verify_clean(&m);
    let sig = m.functions[0].sig.as_ref().expect("signature");
    assert_eq!(sig.param_tys, vec![Ty::Any], "dangling reference → Any");
}

// ── external_params(): body-less external (native) methods ───────────

#[test]
fn external_method_params_come_from_the_proto() {
    // metadata.rs:150-162 — called only for body-less external methods
    // (lib.rs:417). The Builder's add_foreign_method lands in the
    // foreign region and never surfaces as a class method at decode
    // (probe-verified), so the shape is a struct-literal model.
    let mut strings = erek_abc_file::StringPool::default();
    let mut method = model_method(
        &mut strings,
        "native",
        AccessFlags::PUBLIC,
        FileFunctionKind::None,
    );
    method.is_external = true;
    method.body = None;
    method.return_type = Some(Type::I32);
    method.arg_types = vec![Type::I8, Type::F64];
    let file = model_with_methods(strings, vec![method]);
    let m = lift_file(&file).expect("lift");
    verify_clean(&m);
    let f = &m.functions[0];
    assert!(f.is_external, "the external flag survives");
    assert_eq!(f.params.len(), 2, "one param per declared arg type");
    assert_eq!(m.values[f.params[0].index()].ty, Ty::Static(StaticTy::I8));
    assert_eq!(m.values[f.params[1].index()].ty, Ty::Static(StaticTy::F64));
    assert_eq!(
        m.values[f.params[0].index()].def,
        erek_ir::ValueDef::Param(0)
    );
    let sig = f.sig.as_ref().expect("declared signature");
    assert_eq!(sig.return_ty, Some(Ty::Static(StaticTy::I32)));
    assert_eq!(
        sig.param_tys,
        vec![Ty::Static(StaticTy::I8), Ty::Static(StaticTy::F64)]
    );
}

// ── lift_field: I64/F32/F64 initial values + the no-value arm ────────

#[test]
fn field_initial_values_i64_f32_f64_and_none() {
    // metadata.rs:227-229,258 — es2abc-JS fields carry i32/string/none;
    // the I64/F32/F64 forms are ets2panda territory.
    let mut b = Builder::new();
    b.set_api(12, "");
    let cls = b.add_class("LF;");
    let fa = b.class_add_field(cls, "a", Type::I64, AccessFlags::PUBLIC);
    b.field_set_value_i64(fa, -7);
    let fb = b.class_add_field(cls, "b", Type::F32, AccessFlags::PUBLIC);
    b.field_set_value_f32(fb, 1.5);
    let fc = b.class_add_field(cls, "c", Type::F64, AccessFlags::PUBLIC);
    b.field_set_value_f64(fc, 2.5);
    let _fd = b.class_add_field(cls, "d", Type::I32, AccessFlags::PUBLIC); // no value
    let g = b.add_global_class();
    let proto = b.create_proto(Type::Void, &[]);
    let (code, _) = encode_bytecodes(&[Bytecode::Returnundefined]).unwrap();
    b.class_add_method(g, "f", proto, AccessFlags::STATIC, &code, 0, 0);
    let file = decode(&b.finalize().unwrap()).unwrap();

    let m = lift_file(&file).expect("lift");
    verify_clean(&m);
    let c = &m.classes[class_id_of(&m, "LF;").index()];
    let field = |name: &str| {
        c.fields
            .iter()
            .find(|f| resolve(&m, f.name) == name)
            .expect("field")
    };
    let init = |name: &str| {
        field(name)
            .initial_value
            .map(|cid| m.consts.get(cid).unwrap().clone())
    };
    assert_eq!(init("a"), Some(Const::number(-7.0)), "I64 → f64 const");
    assert_eq!(init("b"), Some(Const::number(1.5)), "F32 → f64 const");
    assert_eq!(init("c"), Some(Const::number(2.5)), "F64 → f64 const");
    assert_eq!(init("d"), None, "no initial value → None");
}

#[test]
fn type_summary_offset_field_yields_no_initial_value_and_preserves_scope_names() {
    // ADR-10 / #38 (overturning N8): non-zero `typeSummaryOffset` decodes to
    // `FieldValue::LiteralArrayRef(offset)`. Because TS type summaries have
    // zero runtime consumer, `lift_field` must yield `initial_value: None`
    // AND must never overwrite `ClassData::scope_names` when both `scopeNames`
    // and `typeSummaryOffset` appear on a `--merge-abc` record class.
    let mut strings = erek_abc_file::StringPool::default();
    let scope_field = strings.get_or_intern(erek_abc_file::SCOPE_NAMES_FIELD);
    let ts_field = strings.get_or_intern(erek_abc_file::TYPE_SUMMARY_OFFSET_FIELD);
    let alpha_sid = strings.get_or_intern("alpha_scope");
    let model_desc = strings.get_or_intern("LModel;");
    let merged_desc = strings.get_or_intern("LMerged;");

    // 1. Standalone `typeSummaryOffset` only: `initial_value == None`, `scope_names == None`.
    let model_class = erek_abc_file::Class {
        descriptor: model_desc,
        name: model_desc,
        access_flags: AccessFlags::PUBLIC,
        source_lang: FileSourceLang::TypeScript,
        source_file: None,
        is_external: false,
        super_class: None,
        interfaces: Vec::new(),
        methods: Vec::new(),
        fields: vec![erek_abc_file::Field {
            name: ts_field,
            offset: 0,
            field_type: Type::U32,
            access_flags: AccessFlags::PUBLIC,
            is_external: false,
            initial_value: Some(FieldValue::literal_array_ref(
                erek_abc_file::LiteralArrayIdx(1),
            )),
            annotations: Default::default(),
        }],
        annotations: Default::default(),
    };

    // 2. `--merge-abc` class with `scopeNames` BEFORE `typeSummaryOffset`:
    //    `typeSummaryOffset` must NOT clobber `ClassData::scope_names`.
    let merged_class = erek_abc_file::Class {
        descriptor: merged_desc,
        name: merged_desc,
        access_flags: AccessFlags::PUBLIC,
        source_lang: FileSourceLang::TypeScript,
        source_file: None,
        is_external: false,
        super_class: None,
        interfaces: Vec::new(),
        methods: Vec::new(),
        fields: vec![
            erek_abc_file::Field {
                name: scope_field,
                offset: 4,
                field_type: Type::U32,
                access_flags: AccessFlags::PUBLIC,
                is_external: false,
                initial_value: Some(FieldValue::literal_array_ref(
                    erek_abc_file::LiteralArrayIdx(0),
                )),
                annotations: Default::default(),
            },
            erek_abc_file::Field {
                name: ts_field,
                offset: 8,
                field_type: Type::U32,
                access_flags: AccessFlags::PUBLIC,
                is_external: false,
                initial_value: Some(FieldValue::literal_array_ref(
                    erek_abc_file::LiteralArrayIdx(1),
                )),
                annotations: Default::default(),
            },
        ],
        annotations: Default::default(),
    };

    let file = erek_abc_file::File {
        version: Version::new(12, 0, 6, 0),
        checksum: 0,
        size: 0,
        file_type: FileType::Dynamic,
        strings,
        classes: [(model_desc, model_class), (merged_desc, merged_class)]
            .into_iter()
            .collect(),
        literal_arrays: vec![
            erek_abc_file::LiteralArray::new(vec![erek_abc_file::LiteralValue::String(alpha_sid)]),
            erek_abc_file::LiteralArray::new(vec![erek_abc_file::LiteralValue::Integer(999)]),
        ],
        literal_array_header_offsets: Vec::new(),
    };
    let mut m = lift_file(&file).expect("lift");
    verify_clean(&m);

    let c_model = &m.classes[class_id_of(&m, "LModel;").index()];
    assert_eq!(
        c_model.fields[0].initial_value, None,
        "typeSummaryOffset carries no liftable constant"
    );
    assert_eq!(
        c_model.scope_names, None,
        "typeSummaryOffset must not populate ClassData::scope_names"
    );

    let alpha_sym = m.sym.intern("alpha_scope");
    let alpha_cid = m.consts.intern(Const::String(alpha_sym));
    let c_merged = &m.classes[class_id_of(&m, "LMerged;").index()];
    assert_eq!(c_merged.fields[0].initial_value, None);
    assert_eq!(c_merged.fields[1].initial_value, None);
    let scope_cid = c_merged
        .scope_names
        .expect("scopeNames field populates ClassData::scope_names");
    assert_eq!(
        m.consts.get(scope_cid),
        Some(&Const::ArrayLiteral(vec![alpha_cid])),
        "typeSummaryOffset LiteralArrayRef after scopeNames must not clobber scope_names"
    );
}

#[test]
fn array_ranked_record_field_defaults_lift_losslessly_and_preserve_u32_side_channels() {
    use erek_abc_file::{LiteralArray, LiteralArrayIdx, LiteralValue, encode, pandasm};
    use erek_ir::TypedArrayTag;

    // 1. Binary `.abc` round-trip (`encode` -> `decode` -> `lift_file`) with
    //    `ARRAY_*` typed literal segments (`u1[]` `[Z`, `f64[][]` `[[D`,
    //    `panda.String[]` `[Lpanda/String;`) alongside `scopeNames` (`Type::U32`),
    //    `typeSummaryOffset` (`Type::U32`), and standalone `_ESScopeNamesRecord`.
    let mut strings = erek_abc_file::StringPool::default();
    let cfg_desc = strings.get_or_intern("LConfig;");
    let scope_rec_desc = strings.get_or_intern(erek_abc_file::ES_SCOPE_NAMES_RECORD_DESCRIPTOR);
    let global_desc = strings.get_or_intern("L_GLOBAL;");

    let ty_u1_arr = strings.get_or_intern("[Z");
    let ty_f64_2d = strings.get_or_intern("[[D");
    let ty_str_arr = strings.get_or_intern("[Lpanda/String;");

    let f_flags = strings.get_or_intern("flags");
    let f_matrix = strings.get_or_intern("matrix");
    let f_tags = strings.get_or_intern("tags");
    let f_scope = strings.get_or_intern(erek_abc_file::SCOPE_NAMES_FIELD);
    let f_ts = strings.get_or_intern(erek_abc_file::TYPE_SUMMARY_OFFSET_FIELD);
    let src_app = strings.get_or_intern("app.ts");

    let tag_alpha = strings.get_or_intern("alpha");
    let tag_beta = strings.get_or_intern("beta");
    let cfg_scope_sid = strings.get_or_intern("cfg_scope");
    let standalone_scope_sid = strings.get_or_intern("standalone_scope");

    let mut main_method = model_method(
        &mut strings,
        "main",
        AccessFlags::PUBLIC | AccessFlags::STATIC,
        FileFunctionKind::Function,
    );
    main_method.debug = Some(MethodDebugInfo {
        source_file: Some(src_app),
        source_code: None,
        line_table: Vec::new(),
        column_table: Vec::new(),
        local_vars: Vec::new(),
        params: Vec::new(),
    });

    let cfg_class = erek_abc_file::Class {
        descriptor: cfg_desc,
        name: cfg_desc,
        access_flags: AccessFlags::PUBLIC,
        source_lang: FileSourceLang::EcmaScript,
        source_file: None,
        is_external: false,
        super_class: None,
        interfaces: Vec::new(),
        methods: Vec::new(),
        fields: vec![
            erek_abc_file::Field {
                name: f_flags,
                offset: 0,
                field_type: Type::Reference(ty_u1_arr),
                access_flags: AccessFlags::PUBLIC,
                is_external: false,
                initial_value: Some(FieldValue::literal_array_ref(LiteralArrayIdx(0))),
                annotations: Default::default(),
            },
            erek_abc_file::Field {
                name: f_matrix,
                offset: 0,
                field_type: Type::Reference(ty_f64_2d),
                access_flags: AccessFlags::PUBLIC,
                is_external: false,
                initial_value: Some(FieldValue::literal_array_ref(LiteralArrayIdx(3))),
                annotations: Default::default(),
            },
            erek_abc_file::Field {
                name: f_tags,
                offset: 0,
                field_type: Type::Reference(ty_str_arr),
                access_flags: AccessFlags::PUBLIC,
                is_external: false,
                initial_value: Some(FieldValue::literal_array_ref(LiteralArrayIdx(4))),
                annotations: Default::default(),
            },
            erek_abc_file::Field {
                name: f_scope,
                offset: 0,
                field_type: Type::U32,
                access_flags: AccessFlags::PUBLIC,
                is_external: false,
                initial_value: Some(FieldValue::literal_array_ref(LiteralArrayIdx(5))),
                annotations: Default::default(),
            },
            erek_abc_file::Field {
                name: f_ts,
                offset: 0,
                field_type: Type::U32,
                access_flags: AccessFlags::PUBLIC,
                is_external: false,
                initial_value: Some(FieldValue::literal_array_ref(LiteralArrayIdx(6))),
                annotations: Default::default(),
            },
        ],
        annotations: Default::default(),
    };

    let scope_rec_class = erek_abc_file::Class {
        descriptor: scope_rec_desc,
        name: scope_rec_desc,
        access_flags: AccessFlags::PUBLIC,
        source_lang: FileSourceLang::EcmaScript,
        source_file: None,
        is_external: false,
        super_class: None,
        interfaces: Vec::new(),
        methods: Vec::new(),
        fields: vec![erek_abc_file::Field {
            name: src_app,
            offset: 0,
            field_type: Type::U32,
            access_flags: AccessFlags::PUBLIC,
            is_external: false,
            initial_value: Some(FieldValue::literal_array_ref(LiteralArrayIdx(7))),
            annotations: Default::default(),
        }],
        annotations: Default::default(),
    };

    let global_class = erek_abc_file::Class {
        descriptor: global_desc,
        name: global_desc,
        access_flags: AccessFlags::PUBLIC,
        source_lang: FileSourceLang::EcmaScript,
        source_file: None,
        is_external: false,
        super_class: None,
        interfaces: Vec::new(),
        methods: vec![main_method],
        fields: Vec::new(),
        annotations: Default::default(),
    };

    let raw_model = erek_abc_file::File {
        version: Version::new(12, 0, 6, 0),
        checksum: 0,
        size: 0,
        file_type: FileType::Dynamic,
        strings,
        classes: [
            (cfg_desc, cfg_class),
            (scope_rec_desc, scope_rec_class),
            (global_desc, global_class),
        ]
        .into_iter()
        .collect(),
        literal_arrays: vec![
            LiteralArray::new(vec![LiteralValue::ArrayU1(vec![true, false, true])]), // 0: u1[]
            LiteralArray::new(vec![LiteralValue::ArrayF64(vec![1.5, -2.25])]),       // 1: row0
            LiteralArray::new(vec![LiteralValue::ArrayF64(Vec::new())]),             // 2: row1
            LiteralArray::new(vec![
                LiteralValue::LiteralArray(LiteralArrayIdx(1)),
                LiteralValue::LiteralArray(LiteralArrayIdx(2)),
            ]), // 3: f64[][]
            LiteralArray::new(vec![LiteralValue::ArrayString(vec![tag_alpha, tag_beta])]), // 4: panda.String[]
            LiteralArray::new(vec![LiteralValue::String(cfg_scope_sid)]), // 5: scopeNames
            LiteralArray::new(vec![LiteralValue::Integer(777)]),          // 6: typeSummaryOffset
            LiteralArray::new(vec![LiteralValue::String(standalone_scope_sid)]), // 7: _ESScopeNamesRecord
        ],
        literal_array_header_offsets: Vec::new(),
    };

    let abc_bytes = encode(&raw_model).expect("encode .abc with typed array field defaults");
    let decoded = decode(&abc_bytes).expect("decode .abc with typed array field defaults");
    let mut m = lift_file(&decoded).expect("lift decoded .abc");
    verify_clean(&m);

    let c_true = m.consts.intern(Const::Bool(true));
    let c_false = m.consts.intern(Const::Bool(false));
    let c_1_5 = m.consts.intern(Const::number(1.5));
    let c_neg_2_25 = m.consts.intern(Const::number(-2.25));
    let s_alpha = m.sym.intern("alpha");
    let s_beta = m.sym.intern("beta");
    let c_alpha = m.consts.intern(Const::String(s_alpha));
    let c_beta = m.consts.intern(Const::String(s_beta));
    let s_cfg_scope = m.sym.intern("cfg_scope");
    let c_cfg_scope = m.consts.intern(Const::String(s_cfg_scope));
    let s_st_scope = m.sym.intern("standalone_scope");
    let c_st_scope = m.consts.intern(Const::String(s_st_scope));

    let z_cls = class_id_of(&m, "[Z");
    let dd_cls = class_id_of(&m, "[[D");
    let ps_cls = class_id_of(&m, "[Lpanda/String;");
    let cfg = &m.classes[class_id_of(&m, "LConfig;").index()];
    let field_by = |name: &str| {
        cfg.fields
            .iter()
            .find(|f| resolve(&m, f.name) == name)
            .unwrap_or_else(|| panic!("missing field {name}"))
    };

    // u1[] (`[Z`) -> ArrayLiteral([TypedArrayLiteral { tag: U1, items: [true, false, true] }])
    let f_u1 = field_by("flags");
    assert_eq!(f_u1.ty, Ty::Static(StaticTy::Reference(z_cls)));
    let u1_outer = f_u1.initial_value.expect("u1[] initial_value lifted");
    let Some(Const::ArrayLiteral(u1_elems)) = m.consts.get(u1_outer) else {
        panic!("expected outer ArrayLiteral for u1[]");
    };
    assert_eq!(u1_elems.len(), 1);
    assert_eq!(
        m.consts.get(u1_elems[0]),
        Some(&Const::TypedArrayLiteral {
            tag: TypedArrayTag::U1,
            items: vec![c_true, c_false, c_true],
        })
    );

    // f64[][] (`[[D`) -> nested ArrayLiteral([row0, row1]) with TypedArrayLiteral(F64)
    let f_dd = field_by("matrix");
    assert_eq!(f_dd.ty, Ty::Static(StaticTy::Reference(dd_cls)));
    let dd_outer = f_dd.initial_value.expect("f64[][] initial_value lifted");
    let Some(Const::ArrayLiteral(rows)) = m.consts.get(dd_outer) else {
        panic!("expected outer ArrayLiteral for f64[][]");
    };
    assert_eq!(rows.len(), 2);
    let Some(Const::ArrayLiteral(r0)) = m.consts.get(rows[0]) else {
        panic!("expected row0 ArrayLiteral");
    };
    assert_eq!(r0.len(), 1);
    assert_eq!(
        m.consts.get(r0[0]),
        Some(&Const::TypedArrayLiteral {
            tag: TypedArrayTag::F64,
            items: vec![c_1_5, c_neg_2_25],
        })
    );
    let Some(Const::ArrayLiteral(r1)) = m.consts.get(rows[1]) else {
        panic!("expected row1 ArrayLiteral");
    };
    assert_eq!(r1.len(), 1);
    assert_eq!(
        m.consts.get(r1[0]),
        Some(&Const::TypedArrayLiteral {
            tag: TypedArrayTag::F64,
            items: Vec::new(),
        })
    );

    // panda.String[] (`[Lpanda/String;`) -> ArrayLiteral([TypedArrayLiteral { tag: String, items }])
    let f_ps = field_by("tags");
    assert_eq!(f_ps.ty, Ty::Static(StaticTy::Reference(ps_cls)));
    let ps_outer = f_ps
        .initial_value
        .expect("panda.String[] initial_value lifted");
    let Some(Const::ArrayLiteral(ps_elems)) = m.consts.get(ps_outer) else {
        panic!("expected outer ArrayLiteral for panda.String[]");
    };
    assert_eq!(ps_elems.len(), 1);
    assert_eq!(
        m.consts.get(ps_elems[0]),
        Some(&Const::TypedArrayLiteral {
            tag: TypedArrayTag::String,
            items: vec![c_alpha, c_beta],
        })
    );

    // U32 `scopeNames` and `typeSummaryOffset` keep `initial_value == None`
    let f_sc = field_by(erek_abc_file::SCOPE_NAMES_FIELD);
    assert_eq!(f_sc.ty, Ty::Static(StaticTy::U32));
    assert_eq!(f_sc.initial_value, None);
    let cfg_scope_cid = cfg
        .scope_names
        .expect("scopeNames routed to ClassData::scope_names");
    assert_eq!(
        m.consts.get(cfg_scope_cid),
        Some(&Const::ArrayLiteral(vec![c_cfg_scope]))
    );

    let f_tso = field_by(erek_abc_file::TYPE_SUMMARY_OFFSET_FIELD);
    assert_eq!(f_tso.ty, Ty::Static(StaticTy::U32));
    assert_eq!(f_tso.initial_value, None);

    // Standalone `_ESScopeNamesRecord` keeps `initial_value == None` and routes to `DebugData::scope_names`
    let st_cls =
        &m.classes[class_id_of(&m, erek_abc_file::ES_SCOPE_NAMES_RECORD_DESCRIPTOR).index()];
    assert_eq!(st_cls.fields[0].initial_value, None);
    let main_fn = m
        .functions
        .iter()
        .find(|f| resolve(&m, f.name) == "main")
        .expect("main function");
    let main_scope = main_fn
        .debug
        .as_ref()
        .and_then(|d| d.scope_names)
        .expect("standalone scope names attached to main");
    assert_eq!(
        m.consts.get(main_scope),
        Some(&Const::ArrayLiteral(vec![c_st_scope]))
    );

    // 2. Pandasm round-trip (`parse_file` -> `encode` -> `decode` -> `lift_file`)
    //    for `.record` element-list defaults (`u1[]`, `f64[][]`, `panda.String[]`),
    //    including an array-ranked field named `scopeNames` (`[Z`, not `Type::U32`).
    let pa_src = br#"# source binary: t.abc

# ====================
# LITERALS


# ====================
# RECORDS

.language ECMAScript
.record panda.String <external>

.language ECMAScript
.record _ESScopeNamesRecord {
	u1[] arrField = [0]
}

.language ECMAScript
.record RecDefaults {
	u1[] flags = [1, 0]
	f64[][] matrix = [[1.5, -2.5], []]
	panda.String[] tags = ["hello", "world"]
	u1[] scopeNames = [1]
}

# ====================
# METHODS

.language ECMAScript
.function any f() <static> {
	returnundefined
}

# ====================
# STRING

"#;
    let pa_parsed = pandasm::parse_file(pa_src).expect("parse pandasm record defaults");
    let pa_bytes = encode(&pa_parsed).expect("encode pandasm record defaults");
    let pa_decoded = decode(&pa_bytes).expect("decode pandasm record defaults");
    let mut m_pa = lift_file(&pa_decoded).expect("lift pandasm record defaults");
    verify_clean(&m_pa);

    let b_t = m_pa.consts.intern(Const::Bool(true));
    let b_f = m_pa.consts.intern(Const::Bool(false));
    let n_1_5 = m_pa.consts.intern(Const::number(1.5));
    let n_neg_2_5 = m_pa.consts.intern(Const::number(-2.5));
    let bti_0 = m_pa.consts.intern(Const::BuiltinTypeIndex(0));
    let s_hello = m_pa.sym.intern("hello");
    let s_world = m_pa.sym.intern("world");
    let c_hello = m_pa.consts.intern(Const::String(s_hello));
    let c_world = m_pa.consts.intern(Const::String(s_world));

    let rec = &m_pa.classes[class_id_of(&m_pa, "LRecDefaults;").index()];
    assert_eq!(
        rec.scope_names, None,
        "array-ranked `[Z` field named `scopeNames` must lift as a field default, not ClassData::scope_names"
    );
    let rec_field_init = |name: &str| {
        rec.fields
            .iter()
            .find(|f| resolve(&m_pa, f.name) == name)
            .unwrap_or_else(|| panic!("missing RecDefaults::{name}"))
            .initial_value
            .unwrap_or_else(|| panic!("expected Some(ConstId) on RecDefaults::{name}"))
    };
    assert_eq!(
        m_pa.consts.get(rec_field_init("flags")),
        Some(&Const::ArrayLiteral(vec![b_t, b_f]))
    );
    let pa_mat = rec_field_init("matrix");
    let Some(Const::ArrayLiteral(pa_rows)) = m_pa.consts.get(pa_mat) else {
        panic!("expected outer ArrayLiteral for pandasm f64[][]");
    };
    assert_eq!(pa_rows.len(), 2);
    assert_eq!(
        m_pa.consts.get(pa_rows[0]),
        Some(&Const::ArrayLiteral(vec![n_1_5, n_neg_2_5]))
    );
    assert_eq!(
        m_pa.consts.get(pa_rows[1]),
        Some(&Const::ArrayLiteral(vec![bti_0]))
    );
    assert_eq!(
        m_pa.consts.get(rec_field_init("tags")),
        Some(&Const::ArrayLiteral(vec![c_hello, c_world]))
    );
    assert_eq!(
        m_pa.consts.get(rec_field_init("scopeNames")),
        Some(&Const::ArrayLiteral(vec![b_t]))
    );
    let st_rec =
        &m_pa.classes[class_id_of(&m_pa, erek_abc_file::ES_SCOPE_NAMES_RECORD_DESCRIPTOR).index()];
    let st_arr_cid = st_rec.fields[0]
        .initial_value
        .expect("array-ranked `[Z` field on _ESScopeNamesRecord lifts as field default");
    assert_eq!(
        m_pa.consts.get(st_arr_cid),
        Some(&Const::ArrayLiteral(vec![b_f]))
    );

    // 3. Out-of-range `LiteralArrayRef` on an array-ranked field returns typed `LiftError`.
    let mut bad_file = pa_decoded;
    let rec_cls = bad_file
        .classes
        .get_mut(&bad_file.strings.get("LRecDefaults;").unwrap())
        .unwrap();
    rec_cls.fields[0].initial_value = Some(FieldValue::literal_array_ref(LiteralArrayIdx(999)));
    assert!(matches!(
        lift_file(&bad_file),
        Err(LiftError::LiteralArrayOutOfRange(999))
    ));
}

// ── The annotation element matrix (Builder round-trip) ───────────────

#[test]
fn annotation_element_kinds_matrix() {
    // metadata.rs:311-393 (annotation_value) plus the Builder-expressible
    // half of :401-454 (annotation_value_as_const, reached through the
    // Array arm). Tags are the vendored AnnotationValueType bytes
    // (erek-abc-file-sys/src/lib.rs — C++ static_asserts pin them against
    // pandasm::Value).
    let mut b = Builder::new();
    b.set_api(12, "");
    let g = b.add_global_class();
    let proto = b.create_proto(Type::Void, &[]);
    let (code, _) = encode_bytecodes(&[Bytecode::Returnundefined]).unwrap();
    let method = b.class_add_method(g, "m", proto, AccessFlags::STATIC, &code, 0, 0);
    let field = b.class_add_field(g, "fld", Type::I32, AccessFlags::PUBLIC);
    let ann_cls = b.add_class("LAnn;");
    let inner_cls = b.add_class("LInner;");
    let la = b.add_literal_array("annlit");
    b.literal_array_add_integer(la, 42);
    let inner_name = b.add_string("x");
    let inner = b.create_annotation_ex(
        inner_cls,
        &[AnnotationElemDefEx {
            name: inner_name,
            tag: b'7', // U32
            value: AnnotationElemValue::Scalar(3),
        }],
    );
    let mh = b.create_method_handle(4, method.as_raw()); // 4 = InvokeStatic
    let s_hello = b.add_string("hello");
    let s1 = b.add_string("s1");
    let s2 = b.add_string("s2");
    let mut elems: Vec<AnnotationElemDefEx> = Vec::new();
    {
        let mut push = |name: &str, tag: u8, value: AnnotationElemValue| {
            elems.push(AnnotationElemDefEx {
                name: b.add_string(name),
                tag,
                value,
            });
        };
        // Scalars (tags '1'..'9', 'A', 'B', 'I', '*').
        push("bool", b'1', AnnotationElemValue::Scalar(1));
        push("i8", b'2', AnnotationElemValue::Scalar(0xFB)); // -5 as i8
        push("u8", b'3', AnnotationElemValue::Scalar(200));
        push("i16", b'4', AnnotationElemValue::Scalar(0x8001)); // -32767
        push("u16", b'5', AnnotationElemValue::Scalar(60000));
        push("i32", b'6', AnnotationElemValue::Scalar((-16i32) as u32));
        push("u32", b'7', AnnotationElemValue::Scalar(77));
        push("void", b'I', AnnotationElemValue::Scalar(0));
        push("null", b'*', AnnotationElemValue::Scalar(0));
        push("i64", b'8', AnnotationElemValue::Scalar64(-5i64 as u64));
        push("u64", b'9', AnnotationElemValue::Scalar64(u64::MAX));
        push("f32", b'A', AnnotationElemValue::Scalar(2.5f32.to_bits()));
        push("f64", b'B', AnnotationElemValue::Scalar64(3.5f64.to_bits()));
        // Entity references (tags 'C', 'D', 'E', 'F', 'G', 'J', '#').
        push(
            "str",
            b'C',
            AnnotationElemValue::EntityRef(s_hello.as_raw()),
        );
        push(
            "record",
            b'D',
            AnnotationElemValue::EntityRef(inner_cls.as_raw()),
        );
        push(
            "method",
            b'E',
            AnnotationElemValue::EntityRef(method.as_raw()),
        );
        push("enum", b'F', AnnotationElemValue::EntityRef(field.as_raw()));
        push(
            "nested",
            b'G',
            AnnotationElemValue::EntityRef(inner.as_raw()),
        );
        push("mhandle", b'J', AnnotationElemValue::EntityRef(mh.as_raw()));
        push(
            "litarray",
            b'#',
            AnnotationElemValue::EntityRef(la.as_raw()),
        );
        // Scalar arrays (tags 'K'..'U').
        push("arrbool", b'K', AnnotationElemValue::Array(vec![1, 0]));
        push("arri8", b'L', AnnotationElemValue::Array(vec![0xF8])); // -8
        push("arru8", b'M', AnnotationElemValue::Array(vec![250]));
        push(
            "arri16",
            b'N',
            AnnotationElemValue::Array(vec![(-300i16) as u16 as u32]),
        );
        push("arru16", b'O', AnnotationElemValue::Array(vec![60000]));
        push(
            "arri32",
            b'P',
            AnnotationElemValue::Array(vec![(-70000i32) as u32]),
        );
        push("arru32", b'Q', AnnotationElemValue::Array(vec![7, 8]));
        push(
            "arrf32",
            b'T',
            AnnotationElemValue::Array(vec![6.25f32.to_bits()]),
        );
        // Entity arrays (tags 'V'..'Z', '@').
        push(
            "arrstr",
            b'V',
            AnnotationElemValue::EntityArray(vec![s1.as_raw(), s2.as_raw()]),
        );
        push(
            "arrrec",
            b'W',
            AnnotationElemValue::EntityArray(vec![inner_cls.as_raw()]),
        );
        push(
            "arrmeth",
            b'X',
            AnnotationElemValue::EntityArray(vec![method.as_raw()]),
        );
        push(
            "arrenum",
            b'Y',
            AnnotationElemValue::EntityArray(vec![field.as_raw()]),
        );
        push(
            "arrann",
            b'Z',
            AnnotationElemValue::EntityArray(vec![inner.as_raw()]),
        );
        push(
            "arrmh",
            b'@',
            AnnotationElemValue::EntityArray(vec![mh.as_raw()]),
        );
    }
    let ann = b.create_annotation_ex(ann_cls, &elems);
    b.class_add_annotation(g, ann);
    let file = decode(&b.finalize().unwrap()).unwrap();

    let mut m = lift_file(&file).expect("lift");
    verify_clean(&m);
    let cid_global = class_id_of(&m, "L_GLOBAL;");
    let cid_inner = class_id_of(&m, "LInner;");
    let fid_m = erek_ir::FuncId::new(
        m.functions
            .iter()
            .position(|f| resolve(&m, f.name) == "m")
            .expect("method m") as u32,
    );
    let fld_idx = m.classes[cid_global.index()]
        .fields
        .iter()
        .position(|f| resolve(&m, f.name) == "fld")
        .expect("field fld") as u32;
    let s_hello_sym = m.sym.intern("hello");
    let s1_sym = m.sym.intern("s1");
    let s2_sym = m.sym.intern("s2");
    let m_sym = m.sym.intern("m");
    let fld_sym = m.sym.intern("fld");
    let inner_desc_sym = m.sym.intern("LInner;");

    let class = &m.classes[cid_global.index()];
    assert_eq!(class.annotations.len(), 1, "one merged annotation");
    let ann0 = &class.annotations[0];
    let by_name: HashMap<&str, &AnnValue> = ann0
        .elements
        .iter()
        .map(|(n, v)| (resolve(&m, *n), v))
        .collect();
    let const_of = |v: &AnnValue| -> Const {
        let AnnValue::Const(c) = v else {
            panic!("expected AnnValue::Const, got {v:?}")
        };
        m.consts.get(*c).expect("const").clone()
    };

    // ── annotation_value scalar arms (metadata.rs:311-326) ──
    assert_eq!(const_of(by_name["bool"]), Const::Bool(true));
    assert_eq!(const_of(by_name["i8"]), Const::number(-5.0));
    assert_eq!(const_of(by_name["u8"]), Const::number(200.0));
    assert_eq!(const_of(by_name["i16"]), Const::number(-32767.0));
    assert_eq!(const_of(by_name["u16"]), Const::number(60000.0));
    assert_eq!(const_of(by_name["i32"]), Const::number(-16.0));
    assert_eq!(const_of(by_name["u32"]), Const::number(77.0));
    assert_eq!(const_of(by_name["i64"]), Const::number(-5.0));
    assert_eq!(const_of(by_name["u64"]), Const::number(u64::MAX as f64));
    assert_eq!(const_of(by_name["f32"]), Const::number(2.5));
    assert_eq!(const_of(by_name["f64"]), Const::number(3.5));
    assert_eq!(const_of(by_name["str"]), Const::String(s_hello_sym));
    assert_eq!(const_of(by_name["void"]), Const::Undefined);
    assert_eq!(const_of(by_name["null"]), Const::Null);

    // ── identity-carrying arms (metadata.rs:329-380) ──
    assert_eq!(by_name["record"], &AnnValue::Class(cid_inner));
    assert_eq!(
        const_of(by_name["method"]),
        Const::method_ref(fid_m),
        "method element → MethodRef constant"
    );
    assert_eq!(
        by_name["enum"],
        &AnnValue::Field(cid_global, erek_ir::FieldId::new(fld_idx)),
        "enum element resolves to the class-table field"
    );
    assert_eq!(
        by_name["nested"],
        &AnnValue::Class(cid_inner),
        "nested annotation → its CLASS (registered taxonomy gap)"
    );
    assert_eq!(
        by_name["mhandle"],
        &AnnValue::Name(m_sym),
        "method handle keeps the entity name (registered gap)"
    );
    let arr_elems = |v: &AnnValue| -> Vec<Const> {
        let AnnValue::Const(c) = v else {
            panic!("expected AnnValue::Const, got {v:?}")
        };
        let Some(Const::ArrayLiteral(ids)) = m.consts.get(*c) else {
            panic!("expected ArrayLiteral, got {:?}", m.consts.get(*c))
        };
        ids.iter()
            .map(|&id| m.consts.get(id).expect("elem const").clone())
            .collect()
    };
    assert_eq!(
        arr_elems(by_name["litarray"]),
        vec![Const::Int32(42)],
        "literal-array element → pooled ArrayLiteral"
    );

    // ── the Array arm + annotation_value_as_const_id (metadata.rs)
    assert_eq!(
        arr_elems(by_name["arrbool"]),
        vec![Const::Bool(true), Const::Bool(false)]
    );
    assert_eq!(arr_elems(by_name["arri8"]), vec![Const::number(-8.0)]);
    assert_eq!(arr_elems(by_name["arru8"]), vec![Const::number(250.0)]);
    assert_eq!(arr_elems(by_name["arri16"]), vec![Const::number(-300.0)]);
    assert_eq!(arr_elems(by_name["arru16"]), vec![Const::number(60000.0)]);
    assert_eq!(arr_elems(by_name["arri32"]), vec![Const::number(-70000.0)]);
    assert_eq!(
        arr_elems(by_name["arru32"]),
        vec![Const::number(7.0), Const::number(8.0)]
    );
    assert_eq!(arr_elems(by_name["arrf32"]), vec![Const::number(6.25)]);
    assert_eq!(
        arr_elems(by_name["arrstr"]),
        vec![Const::String(s1_sym), Const::String(s2_sym)]
    );
    assert_eq!(
        arr_elems(by_name["arrrec"]),
        vec![Const::String(inner_desc_sym)],
        "record array elements become descriptor strings (documented)"
    );
    assert_eq!(
        arr_elems(by_name["arrmeth"]),
        vec![Const::method_ref(fid_m)],
        "method array elements keep MethodRef identity"
    );
    assert_eq!(
        arr_elems(by_name["arrenum"]),
        vec![Const::String(fld_sym)],
        "enum array elements become name strings (documented)"
    );
    assert_eq!(
        arr_elems(by_name["arrann"]),
        vec![Const::String(inner_desc_sym)],
        "nested-annotation array elements become descriptor strings"
    );
    assert_eq!(
        arr_elems(by_name["arrmh"]),
        vec![Const::String(m_sym)],
        "method-handle array elements become name strings"
    );
}

// ── annotation degrade arms (hand-built: dangling identities) ────────

/// A StringId that never resolves in the file pool: interned in a
/// FRESH pool after more entries than the file pool's FINAL length, so
/// its raw index is out of range there. Intern everything the file
/// needs BEFORE calling this.
fn dangling_sid(pool_len: usize) -> erek_abc_file::StringId {
    let mut other = erek_abc_file::StringPool::default();
    for i in 0..=pool_len {
        other.get_or_intern(format!("pad{i}"));
    }
    other.get_or_intern("ghost")
}

#[test]
fn annotation_degrade_arms_for_dangling_identities() {
    use erek_abc_file::{Annotation as FileAnnotation, AnnotationElem, AnnotationValue};
    // metadata.rs:331 (Record miss), :340-343 (Method miss → Name),
    // :349-352 (Enum miss → Name), :361 (nested Annotation miss),
    // :366-370 (MethodHandle → Name), :377 (LiteralArray element failure
    // → Null inside the array).
    let mut strings = erek_abc_file::StringPool::default();
    let desc = strings.get_or_intern("LModel;");
    let ann_desc = strings.get_or_intern("LAnn;");
    let zz_m = strings.get_or_intern("zz_m");
    let zz_e = strings.get_or_intern("zz_e");
    let handlee = strings.get_or_intern("handlee");
    let n = |strings: &mut erek_abc_file::StringPool, name: &str| strings.get_or_intern(name);
    let (n_rec, n_meth, n_enum, n_ann, n_mh, n_lit, n_str) = (
        n(&mut strings, "rec_miss"),
        n(&mut strings, "meth_miss"),
        n(&mut strings, "enum_miss"),
        n(&mut strings, "ann_miss"),
        n(&mut strings, "mh"),
        n(&mut strings, "lit"),
        n(&mut strings, "str_miss"),
    );
    let ghost = dangling_sid(strings.len());
    let elements = vec![
        AnnotationElem {
            name: n_rec,
            value: AnnotationValue::Record(ghost),
        },
        AnnotationElem {
            name: n_str,
            value: AnnotationValue::String(ghost), // :326 — dangling → Null
        },
        AnnotationElem {
            name: n_meth,
            value: AnnotationValue::Method {
                name: zz_m,
                method: None,
                offset: 0x777,
            },
        },
        AnnotationElem {
            name: n_enum,
            value: AnnotationValue::Enum {
                name: zz_e,
                field: None,
                offset: 0x888,
            },
        },
        AnnotationElem {
            name: n_ann,
            value: AnnotationValue::Annotation(Box::new(FileAnnotation {
                class_descriptor: ghost,
                elements: Vec::new(),
            })),
        },
        AnnotationElem {
            name: n_mh,
            value: AnnotationValue::MethodHandle(erek_abc_file::ResolvedMethodHandle {
                handle_type: erek_abc_file::MethodHandleType::InvokeStatic,
                entity: handlee,
                target_method: None,
                target_field: None,
                entity_offset: 0x999,
            }),
        },
        AnnotationElem {
            name: n_lit,
            value: AnnotationValue::LiteralArray(vec![
                erek_abc_file::LiteralValue::Integer(5),
                erek_abc_file::LiteralValue::String(ghost),
            ]),
        },
    ];
    let class = erek_abc_file::Class {
        descriptor: desc,
        name: desc,
        access_flags: AccessFlags::PUBLIC,
        source_lang: FileSourceLang::EcmaScript,
        source_file: None,
        is_external: false,
        super_class: None,
        interfaces: Vec::new(),
        methods: Vec::new(),
        fields: Vec::new(),
        annotations: erek_abc_file::Annotations {
            compile_time: vec![FileAnnotation {
                class_descriptor: ann_desc,
                elements,
            }],
            ..Default::default()
        },
    };
    let file = erek_abc_file::File {
        version: Version::new(12, 0, 6, 0),
        checksum: 0,
        size: 0,
        file_type: FileType::Dynamic,
        strings,
        classes: [(desc, class)].into_iter().collect(),
        literal_arrays: Vec::new(),
        literal_array_header_offsets: Vec::new(),
    };
    let mut m = lift_file(&file).expect("lift");
    verify_clean(&m);
    let zz_m = m.sym.intern("zz_m");
    let zz_e = m.sym.intern("zz_e");
    let handlee = m.sym.intern("handlee");
    let ann0 = m.classes[class_id_of(&m, "LModel;").index()].annotations[0].clone();
    let by_name: HashMap<String, AnnValue> = ann0
        .elements
        .iter()
        .map(|(n, v)| (resolve(&m, *n).to_owned(), v.clone()))
        .collect();
    let const_of = |v: &AnnValue| -> Const {
        let AnnValue::Const(c) = v else {
            panic!("expected AnnValue::Const, got {v:?}")
        };
        m.consts.get(*c).expect("const").clone()
    };
    assert_eq!(
        const_of(&by_name["rec_miss"]),
        Const::Null,
        "unresolvable record descriptor degrades to null"
    );
    assert_eq!(
        const_of(&by_name["str_miss"]),
        Const::Null,
        "dangling string element degrades to null"
    );
    assert_eq!(
        by_name["meth_miss"],
        AnnValue::Name(zz_m),
        "unresolvable method degrades to its display name"
    );
    assert_eq!(
        by_name["enum_miss"],
        AnnValue::Name(zz_e),
        "unresolvable enum field degrades to its display name"
    );
    assert_eq!(
        const_of(&by_name["ann_miss"]),
        Const::Null,
        "nested annotation with dangling descriptor degrades to null"
    );
    assert_eq!(
        by_name["mh"],
        AnnValue::Name(handlee),
        "method handle keeps the entity name"
    );
    let lit_elems: Vec<Const> = match const_of(&by_name["lit"]) {
        Const::ArrayLiteral(ids) => ids
            .into_iter()
            .map(|id| m.consts.get(id).expect("elem const").clone())
            .collect(),
        other => panic!("expected ArrayLiteral, got {other:?}"),
    };
    assert_eq!(
        lit_elems,
        vec![Const::Int32(5), Const::Null],
        "failing literal-array elements degrade to null inside the array"
    );
}

#[test]
fn annotation_value_as_const_exotic_array_elements() {
    use erek_abc_file::{Annotation as FileAnnotation, AnnotationElem, AnnotationValue};
    // metadata.rs:401-454 — annotation_value_as_const is only reachable
    // through the Array arm. The Builder cannot express 64-bit arrays
    // (Array(Vec<u32>) truncates) or arrays of void/literal-arrays
    // (not representable upstream), so these go through a hand-built
    // Array element.
    let mut strings = erek_abc_file::StringPool::default();
    let desc = strings.get_or_intern("LModel;");
    let ann_desc = strings.get_or_intern("LAnn;");
    let zz_ok = strings.get_or_intern("zz_ok");
    let arr_name = strings.get_or_intern("arr");
    let ghost = dangling_sid(strings.len());
    let elements = vec![AnnotationElem {
        name: arr_name,
        value: AnnotationValue::Array {
            tag: b'H',
            values: vec![
                AnnotationValue::I64(-3),
                AnnotationValue::U64(9),
                AnnotationValue::F64(0.5),
                AnnotationValue::LiteralArray(vec![
                    erek_abc_file::LiteralValue::Integer(8),
                    erek_abc_file::LiteralValue::String(ghost), // :440 — Err → Null
                ]),
                AnnotationValue::Void,
                AnnotationValue::StringNullptr,
                AnnotationValue::Array {
                    tag: b'K',
                    values: vec![AnnotationValue::Bool(true)],
                },
                AnnotationValue::Method {
                    name: zz_ok,
                    method: None,
                    offset: 0x777, // unresolvable → String(name)
                },
                AnnotationValue::Method {
                    name: ghost, // unresolvable AND dangling → Null
                    method: None,
                    offset: 0x778,
                },
                AnnotationValue::Record(ghost), // dangling → Null
                AnnotationValue::Enum {
                    name: ghost, // dangling → Null
                    field: None,
                    offset: 0x779,
                },
                AnnotationValue::MethodHandle(erek_abc_file::ResolvedMethodHandle {
                    handle_type: erek_abc_file::MethodHandleType::InvokeStatic,
                    entity: zz_ok, // → String("zz_ok")
                    target_method: None,
                    target_field: None,
                    entity_offset: 0x999,
                }),
                AnnotationValue::MethodHandle(erek_abc_file::ResolvedMethodHandle {
                    handle_type: erek_abc_file::MethodHandleType::InvokeStatic,
                    entity: ghost, // dangling → Null
                    target_method: None,
                    target_field: None,
                    entity_offset: 0x998,
                }),
                AnnotationValue::Annotation(Box::new(FileAnnotation {
                    class_descriptor: ann_desc, // → String("LAnn;")
                    elements: Vec::new(),
                })),
                AnnotationValue::Annotation(Box::new(FileAnnotation {
                    class_descriptor: ghost, // dangling → Null
                    elements: Vec::new(),
                })),
            ],
        },
    }];
    let class = erek_abc_file::Class {
        descriptor: desc,
        name: desc,
        access_flags: AccessFlags::PUBLIC,
        source_lang: FileSourceLang::EcmaScript,
        source_file: None,
        is_external: false,
        super_class: None,
        interfaces: Vec::new(),
        methods: Vec::new(),
        fields: Vec::new(),
        annotations: erek_abc_file::Annotations {
            compile_time: vec![FileAnnotation {
                class_descriptor: ann_desc,
                elements,
            }],
            ..Default::default()
        },
    };
    let file = erek_abc_file::File {
        version: Version::new(12, 0, 6, 0),
        checksum: 0,
        size: 0,
        file_type: FileType::Dynamic,
        strings,
        classes: [(desc, class)].into_iter().collect(),
        literal_arrays: Vec::new(),
        literal_array_header_offsets: Vec::new(),
    };
    let mut m = lift_file(&file).expect("lift");
    verify_clean(&m);
    let zz_ok_sym = m.sym.intern("zz_ok");
    let ann_desc_sym = m.sym.intern("LAnn;");
    let ann0 = m.classes[class_id_of(&m, "LModel;").index()].annotations[0].clone();
    let AnnValue::Const(arr_cid) = ann0.elements[0].1 else {
        panic!("expected Const, got {:?}", ann0.elements[0]);
    };
    let c_neg3 = m.consts.intern(Const::number(-3.0));
    let c_nine = m.consts.intern(Const::number(9.0));
    let c_half = m.consts.intern(Const::number(0.5));
    let c_eight = m.consts.intern(Const::Int32(8));
    let c_null = m.consts.intern(Const::Null);
    let c_lit_arr = m.consts.intern(Const::ArrayLiteral(vec![c_eight, c_null]));
    let c_undef = m.consts.intern(Const::Undefined);
    let c_true = m.consts.intern(Const::Bool(true));
    let c_nested_arr = m.consts.intern(Const::ArrayLiteral(vec![c_true]));
    let c_zz_ok = m.consts.intern(Const::String(zz_ok_sym));
    let c_ann_desc = m.consts.intern(Const::String(ann_desc_sym));
    assert_eq!(
        m.consts.get(arr_cid),
        Some(&Const::ArrayLiteral(vec![
            c_neg3,       // I64
            c_nine,       // U64
            c_half,       // F64
            c_lit_arr,    // LiteralArray (one element fails → Null in place)
            c_undef,      // Void
            c_null,       // StringNullptr
            c_nested_arr, // nested Array
            c_zz_ok,      // Method miss, name ok
            c_null,       // Method miss, dangling name
            c_null,       // Record dangling
            c_null,       // Enum dangling name
            c_zz_ok,      // MethodHandle, name ok
            c_null,       // MethodHandle dangling
            c_ann_desc,   // nested Annotation, ok
            c_null,       // nested Annotation, dangling
        ])),
        "the full annotation_value_as_const_id matrix"
    );
}

#[test]
fn dangling_annotation_descriptor_and_element_name_are_skipped() {
    use erek_abc_file::{Annotation as FileAnnotation, AnnotationElem, AnnotationValue};
    // metadata.rs:277 (dangling class descriptor → the whole annotation
    // is skipped), :282 (dangling element name → the element is
    // skipped).
    let mut strings = erek_abc_file::StringPool::default();
    let desc = strings.get_or_intern("LModel;");
    let ann_desc = strings.get_or_intern("LAnn;");
    let kept = strings.get_or_intern("kept");
    let ghost = dangling_sid(strings.len());
    let class = erek_abc_file::Class {
        descriptor: desc,
        name: desc,
        access_flags: AccessFlags::PUBLIC,
        source_lang: FileSourceLang::EcmaScript,
        source_file: None,
        is_external: false,
        super_class: None,
        interfaces: Vec::new(),
        methods: Vec::new(),
        fields: Vec::new(),
        annotations: erek_abc_file::Annotations {
            compile_time: vec![
                FileAnnotation {
                    class_descriptor: ghost, // → skipped entirely
                    elements: Vec::new(),
                },
                FileAnnotation {
                    class_descriptor: ann_desc,
                    elements: vec![
                        AnnotationElem {
                            name: ghost, // → element skipped
                            value: AnnotationValue::U32(1),
                        },
                        AnnotationElem {
                            name: kept,
                            value: AnnotationValue::U32(2),
                        },
                    ],
                },
            ],
            ..Default::default()
        },
    };
    let file = erek_abc_file::File {
        version: Version::new(12, 0, 6, 0),
        checksum: 0,
        size: 0,
        file_type: FileType::Dynamic,
        strings,
        classes: [(desc, class)].into_iter().collect(),
        literal_arrays: Vec::new(),
        literal_array_header_offsets: Vec::new(),
    };
    let m = lift_file(&file).expect("lift");
    verify_clean(&m);
    let anns = &m.classes[class_id_of(&m, "LModel;").index()].annotations;
    assert_eq!(
        anns.len(),
        1,
        "the dangling-descriptor annotation is dropped"
    );
    assert_eq!(
        anns[0].elements.len(),
        1,
        "the dangling-name element is dropped"
    );
    assert_eq!(resolve(&m, anns[0].elements[0].0), "kept");
}

// ── lift_class identity-table errors (hand-built) ────────────────────

#[test]
fn class_descriptor_key_mismatch_is_an_unresolved_entity() {
    let mut strings = erek_abc_file::StringPool::default();
    let key = strings.get_or_intern("LKey;");
    let other_desc = strings.get_or_intern("LOther;");
    let class = erek_abc_file::Class {
        descriptor: other_desc, // ≠ the map key
        name: other_desc,
        access_flags: AccessFlags::PUBLIC,
        source_lang: FileSourceLang::EcmaScript,
        source_file: None,
        is_external: false,
        super_class: None,
        interfaces: Vec::new(),
        methods: Vec::new(),
        fields: Vec::new(),
        annotations: Default::default(),
    };
    let file = erek_abc_file::File {
        version: Version::new(12, 0, 6, 0),
        checksum: 0,
        size: 0,
        file_type: FileType::Dynamic,
        strings,
        classes: [(key, class)].into_iter().collect(),
        literal_arrays: Vec::new(),
        literal_array_header_offsets: Vec::new(),
    };
    let err = lift_file(&file).expect_err("descriptor/key mismatch");
    assert!(
        matches!(err, LiftError::UnresolvedEntity(id) if id == other_desc.index() as u32),
        "got {err:?}"
    );
}

#[test]
fn class_stubbed_by_super_reference_has_no_func_base() {
    let mut strings = erek_abc_file::StringPool::default();
    // Interning order fixes the BTreeMap iteration order: LA < LB.
    let desc_a = strings.get_or_intern("LA;");
    let shared = strings.get_or_intern("LShared;");
    let desc_b = strings.get_or_intern("LB;");
    let mk = |descriptor: erek_abc_file::StringId, super_class| erek_abc_file::Class {
        descriptor,
        name: descriptor,
        access_flags: AccessFlags::PUBLIC,
        source_lang: FileSourceLang::EcmaScript,
        source_file: None,
        is_external: false,
        super_class,
        interfaces: Vec::new(),
        methods: Vec::new(),
        fields: Vec::new(),
        annotations: Default::default(),
    };
    let class_a = mk(desc_a, Some(shared)); // stub-appends LShared; first
    let class_b = mk(shared, None); // keyed LB;, descriptor LShared;
    let file = erek_abc_file::File {
        version: Version::new(12, 0, 6, 0),
        checksum: 0,
        size: 0,
        file_type: FileType::Dynamic,
        strings,
        classes: [(desc_a, class_a), (desc_b, class_b)].into_iter().collect(),
        literal_arrays: Vec::new(),
        literal_array_header_offsets: Vec::new(),
    };
    let err = lift_file(&file).expect_err("stubbed class has mismatched key");
    assert!(
        matches!(err, LiftError::UnresolvedEntity(id) if id == shared.index() as u32),
        "got {err:?}"
    );
}

// ── Debug-record edge guards ─────────────────────────────────────────

#[test]
fn empty_debug_record_is_treated_as_no_debug_info() {
    // metadata.rs:467,471-475,487 (N55): a structurally-present but
    // contentless debug record (a degenerate line program) is dropped —
    // the function carries debug: None. The Builder path cannot produce
    // it (the vendored extractor always emits the initial row, and an
    // LNP that never SET_FILEs fails extraction outright — both
    // probe-verified), so this is a struct-literal model.
    let mut strings = erek_abc_file::StringPool::default();
    let mut method = model_method(
        &mut strings,
        "f",
        AccessFlags::PUBLIC,
        FileFunctionKind::None,
    );
    method.debug = Some(MethodDebugInfo {
        source_file: None, // :467 None arm
        source_code: None,
        line_table: Vec::new(),
        column_table: Vec::new(),
        local_vars: Vec::new(),
        params: Vec::new(),
    });
    let file = model_with_methods(strings, vec![method]);
    let m = lift_file(&file).expect("lift");
    verify_clean(&m);
    assert!(
        m.functions[0].debug.is_none(),
        "an all-empty debug record is dropped (N55)"
    );

    // Variant: source_file present but EMPTY — same guard, :468 arm.
    let mut strings = erek_abc_file::StringPool::default();
    let mut method = model_method(
        &mut strings,
        "f",
        AccessFlags::PUBLIC,
        FileFunctionKind::None,
    );
    let empty = strings.get_or_intern("");
    method.debug = Some(MethodDebugInfo {
        source_file: Some(empty),
        source_code: None,
        line_table: Vec::new(),
        column_table: Vec::new(),
        local_vars: Vec::new(),
        params: Vec::new(),
    });
    let file = model_with_methods(strings, vec![method]);
    let m = lift_file(&file).expect("lift");
    verify_clean(&m);
    assert!(
        m.functions[0].debug.is_none(),
        "an empty-string source file is not content"
    );
}

#[test]
fn debug_local_var_edge_ranges() {
    // metadata.rs:525 (dangling local name → skip), :541 (scope range
    // brackets no lifted instruction → None), :583 (empty type
    // signature → None).
    let mut strings = erek_abc_file::StringPool::default();
    let mut method = model_method(
        &mut strings,
        "f",
        AccessFlags::PUBLIC,
        FileFunctionKind::None,
    );
    let src = strings.get_or_intern("f.js");
    let empty_sig = strings.get_or_intern("");
    let i32_sig = strings.get_or_intern("i32");
    let nosig = strings.get_or_intern("nosig");
    let outofrange = strings.get_or_intern("outofrange");
    let ghost = dangling_sid(strings.len());
    method.debug = Some(MethodDebugInfo {
        source_file: Some(src),
        source_code: None,
        line_table: Vec::new(),
        column_table: Vec::new(),
        local_vars: vec![
            erek_abc_file::LocalVarInfo {
                name: ghost, // :525 — skipped
                type_name: i32_sig,
                type_signature: i32_sig,
                reg_number: 0,
                start: 0,
                end: 0,
            },
            erek_abc_file::LocalVarInfo {
                name: nosig,
                type_name: i32_sig,
                type_signature: empty_sig, // :583 — ty None
                reg_number: 0,
                start: 0,
                end: 0,
            },
            erek_abc_file::LocalVarInfo {
                name: outofrange,
                type_name: i32_sig,
                type_signature: i32_sig,
                reg_number: 0,
                start: 99, // :541 — no instruction at-or-after pc 99
                end: 100,
            },
        ],
        params: Vec::new(),
    });
    let file = model_with_methods(strings, vec![method]);
    let m = lift_file(&file).expect("lift");
    verify_clean(&m);
    let debug = m.functions[0].debug.as_ref().expect("debug present");
    let names: Vec<&str> = debug
        .local_names
        .iter()
        .map(|lv| resolve(&m, lv.name))
        .collect();
    assert_eq!(
        names,
        ["nosig", "outofrange"],
        "the dangling-name local is skipped"
    );
    assert_eq!(
        debug.local_names[0].ty, None,
        "empty type signature → no type"
    );
    assert!(
        debug.local_names[0].scope.is_some(),
        "in-range scope maps onto lifted instructions"
    );
    assert_eq!(
        debug.local_names[1].ty,
        Some(Ty::Static(StaticTy::I32)),
        "i32 descriptor parses"
    );
    assert_eq!(
        debug.local_names[1].scope, None,
        "a scope past the last instruction is None"
    );
}

// ── Module-record edge guards ────────────────────────────────────────

/// A file carrying one _ESModuleRecord class with the given module data.
fn module_record_file(md: erek_abc_file::ModuleData) -> erek_abc_file::File {
    let mut strings = erek_abc_file::StringPool::default();
    let rec_desc = strings.get_or_intern("L_ESModuleRecord;");
    let field_name = strings.get_or_intern("test.js");
    let class = erek_abc_file::Class {
        descriptor: rec_desc,
        name: rec_desc,
        access_flags: AccessFlags::PUBLIC,
        source_lang: FileSourceLang::EcmaScript,
        source_file: None,
        is_external: false,
        super_class: None,
        interfaces: Vec::new(),
        methods: Vec::new(),
        fields: vec![erek_abc_file::Field {
            name: field_name,
            offset: 0,
            field_type: Type::U32,
            access_flags: AccessFlags::PUBLIC,
            is_external: false,
            initial_value: Some(FieldValue::ModuleData(md)),
            annotations: Default::default(),
        }],
        annotations: Default::default(),
    };
    erek_abc_file::File {
        version: Version::new(12, 0, 6, 0),
        checksum: 0,
        size: 0,
        file_type: FileType::Dynamic,
        strings,
        classes: [(rec_desc, class)].into_iter().collect(),
        literal_arrays: Vec::new(),
        literal_array_header_offsets: Vec::new(),
    }
}

#[test]
fn dangling_module_request_string_returns_error() {
    // R3-M3: dangling module_requests StringIds must never be silently skipped
    // (skipping would shift subsequent `module_request_idx` entries!).
    let ghost = {
        let mut other = erek_abc_file::StringPool::default();
        for i in 0..8 {
            other.get_or_intern(format!("pad{i}"));
        }
        other.get_or_intern("ghost")
    };
    let file = module_record_file(erek_abc_file::ModuleData {
        source_offset: 0,
        requests: vec![ghost],
        records: Vec::new(),
    });
    let err = lift_file(&file).expect_err("dangling request sid must error");
    assert!(
        matches!(err, LiftError::UnresolvedEntity(id) if id == ghost.index() as u32),
        "got {err:?}"
    );
}

#[test]
fn out_of_range_module_request_idx_is_malformed() {
    let mut strings = erek_abc_file::StringPool::default();
    let dep = strings.get_or_intern("dep1");
    let local = strings.get_or_intern("local1");
    let imp = strings.get_or_intern("imp1");
    let rec_desc = strings.get_or_intern("L_ESModuleRecord;");
    let field_name = strings.get_or_intern("test.js");
    let class = erek_abc_file::Class {
        descriptor: rec_desc,
        name: rec_desc,
        access_flags: AccessFlags::PUBLIC,
        source_lang: FileSourceLang::EcmaScript,
        source_file: None,
        is_external: false,
        super_class: None,
        interfaces: Vec::new(),
        methods: Vec::new(),
        fields: vec![erek_abc_file::Field {
            name: field_name,
            offset: 0,
            field_type: Type::U32,
            access_flags: AccessFlags::PUBLIC,
            is_external: false,
            initial_value: Some(FieldValue::ModuleData(erek_abc_file::ModuleData {
                source_offset: 0,
                requests: vec![dep],
                records: vec![erek_abc_file::ModuleRecord::RegularImport {
                    local_name: local,
                    import_name: imp,
                    module_request_idx: 7,
                }],
            })),
            annotations: Default::default(),
        }],
        annotations: Default::default(),
    };
    let file = erek_abc_file::File {
        version: Version::new(12, 0, 6, 0),
        checksum: 0,
        size: 0,
        file_type: FileType::Dynamic,
        strings,
        classes: [(rec_desc, class)].into_iter().collect(),
        literal_arrays: Vec::new(),
        literal_array_header_offsets: Vec::new(),
    };
    let err = lift_file(&file).expect_err("request idx 7 with one request");
    assert!(
        matches!(err, LiftError::MalformedModuleData { idx: 7, count: 1 }),
        "got {err:?}"
    );
}

#[test]
fn deep_nested_annotation_array_lifts_iteratively() {
    use erek_abc_file::{Annotation as FileAnnotation, AnnotationElem, AnnotationValue};

    let depth = 512usize;
    let mut nested = AnnotationValue::Bool(true);
    for _ in 0..depth {
        nested = AnnotationValue::Array {
            tag: b'K',
            values: vec![nested],
        };
    }

    let mut strings = erek_abc_file::StringPool::default();
    let desc = strings.get_or_intern("LModel;");
    let ann_desc = strings.get_or_intern("LAnn;");
    let arr_name = strings.get_or_intern("arr");
    let class = erek_abc_file::Class {
        descriptor: desc,
        name: desc,
        access_flags: AccessFlags::PUBLIC,
        source_lang: FileSourceLang::EcmaScript,
        source_file: None,
        is_external: false,
        super_class: None,
        interfaces: Vec::new(),
        methods: Vec::new(),
        fields: Vec::new(),
        annotations: erek_abc_file::Annotations {
            compile_time: vec![FileAnnotation {
                class_descriptor: ann_desc,
                elements: vec![AnnotationElem {
                    name: arr_name,
                    value: nested,
                }],
            }],
            ..Default::default()
        },
    };
    let file = erek_abc_file::File {
        version: Version::new(12, 0, 6, 0),
        checksum: 0,
        size: 0,
        file_type: FileType::Dynamic,
        strings,
        classes: [(desc, class)].into_iter().collect(),
        literal_arrays: Vec::new(),
        literal_array_header_offsets: Vec::new(),
    };

    let m = lift_file(&file).expect("lift 512-deep annotation array");
    verify_clean(&m);
    let ann = &m.classes[class_id_of(&m, "LModel;").index()].annotations[0];
    let AnnValue::Const(cid) = ann.elements[0].1 else {
        panic!("expected pooled ArrayLiteral const");
    };
    let mut cur_cid = cid;
    for _ in 0..depth {
        let Some(Const::ArrayLiteral(elems)) = m.consts.get(cur_cid) else {
            panic!("expected ArrayLiteral");
        };
        assert_eq!(elems.len(), 1);
        cur_cid = elems[0];
    }
    assert_eq!(m.consts.get(cur_cid), Some(&Const::Bool(true)));
}
