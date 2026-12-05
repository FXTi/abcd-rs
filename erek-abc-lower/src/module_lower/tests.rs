//! Unit tests for standalone whole-module lowering (`lower_module`),
//! container-preserving binary rewrite (`rewrite_file` / `rewrite_file_owned`),
//! 64-bit static field/annotation constants, all 12 `TypedArrayTag` literal
//! shapes, `_ESSlotNumberAnnotation` synchronization, `param_annotations`
//! `MethodIdx` remapping, and multi-batch `decode_lazy` determinism.

use erek_abc_file::{
    FunctionKind as FileFunctionKind, LiteralValue, Method, MethodBody, MethodCode,
};
use erek_ir::{
    AnnValue, Block, ClassData, ClassId, Const, FieldData, FunctionData,
    FunctionKind as IrFunctionKind, ImportDecl, Inst, InstId, Modifiers, ModuleRequest, Op,
    StaticTy, Ty, TypedArrayTag, Value, ValueDef, ValueId, verify_module,
};

use super::*;

/// Build a standalone IR module with NO source `File`: two functions
/// (`func_main_0` defining closure `helper`), new string constants
/// (including BMP PUA `U+E000` and a lone surrogate `U+D834`), an array
/// literal, an object literal, and ES module import/export metadata.
#[test]
fn standalone_lower_module_encodes_and_roundtrips() {
    let mut m = Module::new();
    let global_desc = m.sym.intern("L_GLOBAL;");
    let mut cls = ClassData::new(global_desc, global_desc);
    cls.modifiers = Modifiers::PUBLIC;

    let main_name = m.sym.intern("func_main_0");
    let helper_name = m.sym.intern("helper");
    cls.methods = vec![FuncId::new(0), FuncId::new(1)];
    m.classes.push(cls);

    let mut f0 = FunctionData::new(ClassId::new(0), main_name, IrFunctionKind::Function);
    f0.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
    let b0 = erek_ir::BlockId::new(0);
    m.blocks.push(Block::default());
    f0.blocks.push(b0);

    let mut f1 = FunctionData::new(ClassId::new(0), helper_name, IrFunctionKind::Function);
    f1.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
    let b1 = erek_ir::BlockId::new(1);
    m.blocks.push(Block::default());
    f1.blocks.push(b1);

    let lone_sym = m.sym.intern_raw_mutf8(&[0xED, 0xA0, 0xB4]);
    let lone_cid = m.consts.push(Const::String(lone_sym));
    let v_lone = ValueId::new(m.values.len() as u32);
    let i_lone = InstId::new(m.insts.len() as u32);
    m.values.push(Value {
        def: ValueDef::Inst(i_lone),
        ty: Ty::Any,
    });
    m.insts.push(Inst {
        op: Op::LoadConst(lone_cid),
        result: Some(v_lone),
        block: b1,
        loc: None,
    });
    let i_ret1 = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::Return {
            value: Some(v_lone),
        },
        result: None,
        block: b1,
        loc: None,
    });
    m.blocks[b1.index()].insts.extend([i_lone, i_ret1]);

    let pua_sym = m.sym.intern("\u{E000}icon");
    let c_one = m.consts.intern(Const::Int32(1));
    let c_pua = m.consts.intern(Const::String(pua_sym));
    let arr_shape = m.consts.push_array(vec![c_one, c_pua]);
    let v_arr = ValueId::new(m.values.len() as u32);
    let i_arr = InstId::new(m.insts.len() as u32);
    m.values.push(Value {
        def: ValueDef::Inst(i_arr),
        ty: Ty::Any,
    });
    m.insts.push(Inst {
        op: Op::AllocArray {
            shape: Some(arr_shape),
        },
        result: Some(v_arr),
        block: b0,
        loc: None,
    });

    let v_def = ValueId::new(m.values.len() as u32);
    let i_def = InstId::new(m.insts.len() as u32);
    m.values.push(Value {
        def: ValueDef::Inst(i_def),
        ty: Ty::Any,
    });
    m.insts.push(Inst {
        op: Op::DefineFunc {
            env: erek_ir::EnvBase::Current,
            body: FuncId::new(1),
            captures: Vec::new(),
            length: 0,
        },
        result: Some(v_def),
        block: b0,
        loc: None,
    });
    let v_clos = ValueId::new(m.values.len() as u32);
    let i_clos = InstId::new(m.insts.len() as u32);
    m.values.push(Value {
        def: ValueDef::Inst(i_clos),
        ty: Ty::Any,
    });
    m.insts.push(Inst {
        op: Op::AllocClosure { func: v_def },
        result: Some(v_clos),
        block: b0,
        loc: None,
    });
    let prop_sym = m.sym.intern("fn");
    let i_store = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::StoreProp {
            object: v_arr,
            name: prop_sym,
            value: v_clos,
        },
        result: None,
        block: b0,
        loc: None,
    });
    let i_ret0 = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::Return { value: Some(v_arr) },
        result: None,
        block: b0,
        loc: None,
    });
    m.blocks[b0.index()]
        .insts
        .extend([i_arr, i_def, i_clos, i_store, i_ret0]);

    m.functions.push(f0);
    m.functions.push(f1);

    let dep_sym = m.sym.intern("./dep");
    let x_sym = m.sym.intern("x");
    m.module_requests.push(ModuleRequest {
        specifier: dep_sym,
        lazy: true,
    });
    m.imports.push(ImportDecl::Regular {
        local_name: x_sym,
        import_name: x_sym,
        module_request: dep_sym,
    });

    assert!(verify_module(&m).is_ok());

    let file = lower_module(&m, Version::new(12, 0, 6, 0)).expect("standalone lower_module");
    let bytes = erek_abc_file::encode(&file).expect("encode standalone File");
    let decoded = erek_abc_file::decode(&bytes).expect("decode standalone File");
    let relifted = erek_abc_lift::lift_file(&decoded).expect("re-lift standalone File");
    assert!(verify_module(&relifted).is_ok());

    assert_eq!(relifted.functions.len(), 2);
    assert_eq!(relifted.imports.len(), 1);
    assert_eq!(relifted.module_requests.len(), 1);
    assert!(relifted.module_requests[0].lazy);
    assert!(relifted.sym.get("\u{E000}icon").is_some());
    assert!(relifted.sym.get_raw_mutf8(&[0xED, 0xA0, 0xB4]).is_some());
}

/// `rewrite_file` materializes IR-synthesized strings, literal arrays, and
/// newly appended helper functions onto an existing decoded `File`.
#[test]
fn rewrite_file_materializes_synthesized_entities() {
    let mut b = erek_abc_file::Builder::new();
    b.set_api(12, "beta1");
    let cls = b.add_global_class();
    b.class_set_source_lang(cls, FileSourceLang::EcmaScript);
    let proto = b.create_proto(Type::Tagged, &[]);
    let (code, _) = erek_abc_isa::encode(&[erek_abc_isa::Bytecode::Returnundefined]).unwrap();
    let m_h = b.class_add_method(cls, "func_main_0", proto, AccessFlags::STATIC, &code, 0, 0);
    b.method_set_source_lang(m_h, FileSourceLang::EcmaScript);
    let base_bytes = b.finalize().unwrap();
    let base_file = erek_abc_file::decode(&base_bytes).unwrap();

    let mut module = erek_abc_lift::lift_file(&base_file).unwrap();

    let synth_name = module.sym.intern("synth_helper");
    let synth_fid = FuncId::new(module.functions.len() as u32);
    let synth_bb = erek_ir::BlockId::new(module.blocks.len() as u32);
    module.blocks.push(Block::default());
    let mut synth_fn = FunctionData::new(ClassId::new(0), synth_name, IrFunctionKind::Function);
    synth_fn.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
    synth_fn.blocks.push(synth_bb);
    module.classes[0].methods.push(synth_fid);

    let new_str = module.sym.intern("synthesized-string");
    let new_str_cid = module.consts.push(Const::String(new_str));
    let v_str = ValueId::new(module.values.len() as u32);
    let i_str = InstId::new(module.insts.len() as u32);
    module.values.push(Value {
        def: ValueDef::Inst(i_str),
        ty: Ty::Any,
    });
    module.insts.push(Inst {
        op: Op::LoadConst(new_str_cid),
        result: Some(v_str),
        block: synth_bb,
        loc: None,
    });
    let i_ret = InstId::new(module.insts.len() as u32);
    module.insts.push(Inst {
        op: Op::Return { value: Some(v_str) },
        result: None,
        block: synth_bb,
        loc: None,
    });
    module.blocks[synth_bb.index()].insts.extend([i_str, i_ret]);
    module.functions.push(synth_fn);

    let main_bb = module.functions[0].blocks[0];
    module.blocks[main_bb.index()].insts.clear();
    let c42 = module.consts.intern(Const::Int32(42));
    let arr_cid = module.consts.push_array(vec![c42]);
    let v_arr = ValueId::new(module.values.len() as u32);
    let i_arr = InstId::new(module.insts.len() as u32);
    module.values.push(Value {
        def: ValueDef::Inst(i_arr),
        ty: Ty::Any,
    });
    module.insts.push(Inst {
        op: Op::AllocArray {
            shape: Some(arr_cid),
        },
        result: Some(v_arr),
        block: main_bb,
        loc: None,
    });
    let v_def = ValueId::new(module.values.len() as u32);
    let i_def = InstId::new(module.insts.len() as u32);
    module.values.push(Value {
        def: ValueDef::Inst(i_def),
        ty: Ty::Any,
    });
    module.insts.push(Inst {
        op: Op::DefineFunc {
            env: erek_ir::EnvBase::Current,
            body: synth_fid,
            captures: Vec::new(),
            length: 0,
        },
        result: Some(v_def),
        block: main_bb,
        loc: None,
    });
    let v_clos = ValueId::new(module.values.len() as u32);
    let i_clos = InstId::new(module.insts.len() as u32);
    module.values.push(Value {
        def: ValueDef::Inst(i_clos),
        ty: Ty::Any,
    });
    module.insts.push(Inst {
        op: Op::AllocClosure { func: v_def },
        result: Some(v_clos),
        block: main_bb,
        loc: None,
    });
    let i_ret0 = InstId::new(module.insts.len() as u32);
    module.insts.push(Inst {
        op: Op::Return {
            value: Some(v_clos),
        },
        result: None,
        block: main_bb,
        loc: None,
    });
    module.blocks[main_bb.index()]
        .insts
        .extend([i_arr, i_def, i_clos, i_ret0]);

    assert!(verify_module(&module).is_ok());

    let rewritten =
        rewrite_file(&module, &base_file, LowerOptions::default()).expect("rewrite_file");
    let encoded = erek_abc_file::encode(&rewritten).expect("encode rewritten file");
    let decoded = erek_abc_file::decode(&encoded).expect("decode rewritten file");
    assert!(decoded.strings.get("synthesized-string").is_some());
    assert_eq!(decoded.all_methods().count(), 2);
    assert_eq!(decoded.literal_arrays.len(), 1);
}

/// 64-bit static integer constants (`Const::Int64`, `Const::UInt64`, `R2-D5`)
/// lower cleanly in field initializers and compile-time annotations, while
/// failing cleanly with `UntraceableEntity` inside dynamic JS literal buffers.
#[test]
fn int64_and_uint64_field_and_annotation_consts_lower_cleanly() {
    let mut m = Module::new();
    let ann_desc = m.sym.intern("LMyAnn;");
    let ann_cls = ClassData::new(ann_desc, ann_desc);
    let ann_cid = ClassId::new(m.classes.len() as u32);
    m.classes.push(ann_cls);

    let cls_desc = m.sym.intern("LMyRecord;");
    let mut cls = ClassData::new(cls_desc, cls_desc);
    cls.modifiers = Modifiers::PUBLIC;

    let i64_val: i64 = (1_i64 << 55) + 7;
    let u64_val: u64 = (1_u64 << 63) + 99;
    let c_i64 = m.consts.intern(Const::Int64(i64_val));
    let c_u64 = m.consts.intern(Const::UInt64(u64_val));

    let f1_name = m.sym.intern("signed_f");
    let f2_name = m.sym.intern("unsigned_f");
    let e1_name = m.sym.intern("s");
    let e2_name = m.sym.intern("u");
    cls.fields.push(FieldData {
        name: f1_name,
        ty: Ty::Static(StaticTy::I64),
        modifiers: Modifiers::PUBLIC.union(Modifiers::STATIC),
        initial_value: Some(c_i64),
        annotations: vec![erek_ir::Annotation {
            class: ann_cid,
            elements: vec![
                (e1_name, AnnValue::Const(c_i64)),
                (e2_name, AnnValue::Const(c_u64)),
            ],
        }],
    });
    cls.fields.push(FieldData {
        name: f2_name,
        ty: Ty::Static(StaticTy::U64),
        modifiers: Modifiers::PUBLIC.union(Modifiers::STATIC),
        initial_value: Some(c_u64),
        annotations: Vec::new(),
    });
    m.classes.push(cls);

    let file = lower_module(&m, Version::new(12, 0, 6, 0)).expect("lower 64-bit fields/anns");
    let rec_sid = file.strings.get("LMyRecord;").expect("record descriptor");
    let rec = &file.classes[&rec_sid];
    assert_eq!(rec.fields[0].initial_value, Some(FieldValue::I64(i64_val)));
    assert_eq!(
        rec.fields[1].initial_value,
        Some(FieldValue::I64(u64_val as i64))
    );
    let elems = &rec.fields[0].annotations.compile_time[0].elements;
    assert_eq!(elems[0].value, AnnotationValue::I64(i64_val));
    assert_eq!(elems[1].value, AnnotationValue::U64(u64_val));
}

/// All 12 `TypedArrayTag` variants (`U1..F64`, `String`) materialize
/// losslessly into `LiteralValue::Array*(Vec<T>)` (both root and nested),
/// encode/decode cleanly, and resolve via `EntityResolver`; non-JSON string
/// fields emit `FieldValue::String(sid)`.
#[test]
fn typed_array_literals_and_string_field_initializers_lower_losslessly() {
    let mut m = Module::new();
    let global_desc = m.sym.intern("L_GLOBAL;");
    let mut cls = ClassData::new(global_desc, global_desc);
    cls.modifiers = Modifiers::PUBLIC;

    let str_field_name = m.sym.intern("GREETING");
    let json_field_name = m.sym.intern(erek_abc_file::JSON_FILE_CONTENT_FIELD);
    let hello_sym = m.sym.intern("hello-ark");
    let json_sym = m.sym.intern("{\"ok\":true}");
    let c_hello = m.consts.intern(Const::String(hello_sym));
    let c_json = m.consts.intern(Const::String(json_sym));

    cls.fields.push(FieldData {
        name: str_field_name,
        ty: Ty::Static(StaticTy::U32),
        modifiers: Modifiers::PUBLIC.union(Modifiers::STATIC),
        initial_value: Some(c_hello),
        annotations: Vec::new(),
    });
    cls.fields.push(FieldData {
        name: json_field_name,
        ty: Ty::Static(StaticTy::U32),
        modifiers: Modifiers::PUBLIC.union(Modifiers::STATIC),
        initial_value: Some(c_json),
        annotations: Vec::new(),
    });

    let fname = m.sym.intern("func_main_0");
    cls.methods = vec![FuncId::new(0)];
    m.classes.push(cls);

    let c_true = m.consts.intern(Const::Bool(true));
    let c_false = m.consts.intern(Const::Bool(false));
    let c_u8 = m.consts.intern(Const::Int8(200));
    let c_i8 = m.consts.intern(Const::Int32((-5_i32) as u32));
    let c_u16 = m.consts.intern(Const::Int32(50_000));
    let c_i16 = m.consts.intern(Const::Int32((-1234_i32) as u32));
    let c_u32 = m.consts.intern(Const::Int32(3_000_000_000));
    let c_i32 = m.consts.intern(Const::Int32((-99_999_i32) as u32));
    let c_u64 = m.consts.intern(Const::UInt64((1_u64 << 63) + 5));
    let c_i64 = m.consts.intern(Const::Int64(-777_777_777_777));
    let c_f32 = m.consts.intern(Const::float32(1.5));
    let c_f64 = m.consts.intern(Const::number(-2.25));

    let ta_u1 = m.consts.push(Const::TypedArrayLiteral {
        tag: TypedArrayTag::U1,
        items: vec![c_true, c_false],
    });
    let ta_u8 = m.consts.push(Const::TypedArrayLiteral {
        tag: TypedArrayTag::U8,
        items: vec![c_u8],
    });
    let ta_i8 = m.consts.push(Const::TypedArrayLiteral {
        tag: TypedArrayTag::I8,
        items: vec![c_i8],
    });
    let ta_u16 = m.consts.push(Const::TypedArrayLiteral {
        tag: TypedArrayTag::U16,
        items: vec![c_u16],
    });
    let ta_i16 = m.consts.push(Const::TypedArrayLiteral {
        tag: TypedArrayTag::I16,
        items: vec![c_i16],
    });
    let ta_u32 = m.consts.push(Const::TypedArrayLiteral {
        tag: TypedArrayTag::U32,
        items: vec![c_u32],
    });
    let ta_i32 = m.consts.push(Const::TypedArrayLiteral {
        tag: TypedArrayTag::I32,
        items: vec![c_i32],
    });
    let ta_u64 = m.consts.push(Const::TypedArrayLiteral {
        tag: TypedArrayTag::U64,
        items: vec![c_u64],
    });
    let ta_i64 = m.consts.push(Const::TypedArrayLiteral {
        tag: TypedArrayTag::I64,
        items: vec![c_i64],
    });
    let ta_f32 = m.consts.push(Const::TypedArrayLiteral {
        tag: TypedArrayTag::F32,
        items: vec![c_f32],
    });
    let ta_f64 = m.consts.push(Const::TypedArrayLiteral {
        tag: TypedArrayTag::F64,
        items: vec![c_f64],
    });
    let ta_str = m.consts.push(Const::TypedArrayLiteral {
        tag: TypedArrayTag::String,
        items: vec![c_hello],
    });

    let root_shapes = [
        ta_u1, ta_u8, ta_i8, ta_u16, ta_i16, ta_u32, ta_i32, ta_u64, ta_i64, ta_f32, ta_f64, ta_str,
    ];
    // Also verify trailing inline `TypedArrayLiteral` inside `ArrayLiteral` (`lower_conformance_and_bounds` shape).
    let trailing_ta_shape = m.consts.push_array(vec![c_true, ta_u8]);

    let mut f0 = FunctionData::new(ClassId::new(0), fname, IrFunctionKind::Function);
    f0.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
    let bb = erek_ir::BlockId::new(0);
    m.blocks.push(Block::default());
    f0.blocks.push(bb);

    let mut last_val = None;
    for &shape in root_shapes
        .iter()
        .chain(std::iter::once(&trailing_ta_shape))
    {
        let vid = ValueId::new(m.values.len() as u32);
        let iid = InstId::new(m.insts.len() as u32);
        m.values.push(Value {
            def: ValueDef::Inst(iid),
            ty: Ty::Any,
        });
        m.insts.push(Inst {
            op: Op::AllocArray { shape: Some(shape) },
            result: Some(vid),
            block: bb,
            loc: None,
        });
        m.blocks[0].insts.push(iid);
        last_val = Some(vid);
    }
    let i_ret = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::Return { value: last_val },
        result: None,
        block: bb,
        loc: None,
    });
    m.blocks[0].insts.push(i_ret);
    m.functions.push(f0);

    let file = lower_module(&m, Version::new(12, 0, 6, 0)).expect("lower typed arrays");
    let g_sid = file.strings.get("L_GLOBAL;").unwrap();
    let hello_sid = file.strings.get("hello-ark").unwrap();
    let json_sid = file.strings.get("{\"ok\":true}").unwrap();
    let g_cls = &file.classes[&g_sid];
    assert_eq!(
        g_cls.fields[0].initial_value,
        Some(FieldValue::String(hello_sid))
    );
    assert!(matches!(
        g_cls.fields[1].initial_value,
        Some(FieldValue::JsonFileContent { content, .. }) if content == json_sid
    ));

    let expected_roots = [
        LiteralValue::ArrayU1(vec![true, false]),
        LiteralValue::ArrayU8(vec![200]),
        LiteralValue::ArrayI8(vec![-5]),
        LiteralValue::ArrayU16(vec![50_000]),
        LiteralValue::ArrayI16(vec![-1234]),
        LiteralValue::ArrayU32(vec![3_000_000_000]),
        LiteralValue::ArrayI32(vec![-99_999]),
        LiteralValue::ArrayU64(vec![(1_u64 << 63) + 5]),
        LiteralValue::ArrayI64(vec![-777_777_777_777]),
        LiteralValue::ArrayF32(vec![1.5]),
        LiteralValue::ArrayF64(vec![-2.25]),
        LiteralValue::ArrayString(vec![hello_sid]),
    ];
    assert_eq!(file.literal_arrays.len(), 13);
    for (i, expected) in expected_roots.iter().enumerate() {
        assert_eq!(file.literal_arrays[i].values, vec![expected.clone()]);
    }
    assert_eq!(
        file.literal_arrays[12].values,
        vec![LiteralValue::Bool(true), LiteralValue::ArrayU8(vec![200])]
    );

    // Verify EntityResolver matches all 12 root TypedArrayLiterals + trailing shape!
    let resolver = crate::method_body::EntityResolver::new(&m, &file);
    for (i, &shape) in root_shapes.iter().enumerate() {
        assert_eq!(
            resolver.literal_array_idx(shape),
            Some(LiteralArrayIdx(i as u32))
        );
    }
    assert_eq!(
        resolver.literal_array_idx(trailing_ta_shape),
        Some(LiteralArrayIdx(12))
    );

    // Encode & decode roundtrip across all 12 wire-legal standalone typed literal arrays!
    let mut wire_file = file.clone();
    wire_file.literal_arrays.truncate(12);
    for m_item in wire_file
        .classes
        .get_mut(&g_sid)
        .unwrap()
        .methods
        .iter_mut()
    {
        if let Some(body) = &mut m_item.body {
            for ent in body.entities.values_mut() {
                if *ent == EntityRef::LiteralArray(LiteralArrayIdx(12)) {
                    *ent = EntityRef::LiteralArray(LiteralArrayIdx(1));
                }
            }
        }
    }
    let bytes = erek_abc_file::encode(&wire_file).expect("encode typed array file");
    let decoded = erek_abc_file::decode(&bytes).expect("decode typed array file");
    assert_eq!(decoded.literal_arrays.len(), 12);
    for (i, expected) in expected_roots.iter().enumerate() {
        if let LiteralValue::ArrayString(_) = expected {
            let LiteralValue::ArrayString(sids) = &decoded.literal_arrays[i].values[0] else {
                panic!("expected ArrayString at index {i}");
            };
            assert_eq!(sids.len(), 1);
            assert_eq!(decoded.strings.as_str(sids[0]), Some("hello-ark"));
        } else {
            assert_eq!(decoded.literal_arrays[i].values, vec![expected.clone()]);
        }
    }
}

/// `rewrite_file` updates pre-existing in-memory `_ESSlotNumberAnnotation`
/// (`SlotNumber`) on `Method::annotations` before `encode`, remaps
/// `MethodIdx` inside `param_annotations` when synthesized classes shift
/// dense method indices, and preserves synthesized class fields.
#[test]
fn rewrite_file_syncs_in_memory_slot_number_and_remaps_param_annotations() {
    let mut strings = StringPool::new();
    // Intern `"L_AAA;"` FIRST so its `StringId(0)` sorts BEFORE `"L_GLOBAL;"`
    // in `File::classes: BTreeMap<StringId, Class>`, shifting `L_GLOBAL;`'s
    // existing `func_main_0` from `MethodIdx(0)` to `MethodIdx(1)` when
    // `L_AAA;` + `synth_fn` are synthesized!
    let synth_cls_sid = strings.get_or_intern("L_AAA;");
    let global_sid = strings.get_or_intern("L_GLOBAL;");
    let ann_desc_sid = strings.get_or_intern(SLOT_NUMBER_ANN_DESC);
    let slot_elem_sid = strings.get_or_intern(SLOT_NUMBER_ELEM);
    let param_ann_desc_sid = strings.get_or_intern("LParamHook;");
    let hook_elem_sid = strings.get_or_intern("target");
    let main_sid = strings.get_or_intern("func_main_0");

    let mut classes = BTreeMap::new();
    classes.insert(
        ann_desc_sid,
        Class {
            descriptor: ann_desc_sid,
            name: ann_desc_sid,
            access_flags: AccessFlags::PUBLIC | AccessFlags::ANNOTATION,
            source_lang: FileSourceLang::EcmaScript,
            source_file: None,
            is_external: true,
            super_class: None,
            interfaces: Vec::new(),
            methods: Vec::new(),
            fields: Vec::new(),
            annotations: Annotations::default(),
        },
    );
    classes.insert(
        global_sid,
        Class {
            descriptor: global_sid,
            name: global_sid,
            access_flags: AccessFlags::PUBLIC,
            source_lang: FileSourceLang::EcmaScript,
            source_file: None,
            is_external: false,
            super_class: None,
            interfaces: Vec::new(),
            methods: vec![Method {
                name: main_sid,
                offset: 0,
                access_flags: AccessFlags::PUBLIC | AccessFlags::STATIC,
                function_kind: FileFunctionKind::Function,
                source_lang: FileSourceLang::EcmaScript,
                is_external: false,
                return_type: Some(Type::Tagged),
                arg_types: vec![Type::Tagged],
                body: Some(MethodBody {
                    num_vregs: 0,
                    num_args: 1,
                    code: MethodCode::Decoded(vec![erek_abc_isa::Bytecode::Returnundefined]),
                    entities: erek_abc_file::MethodEntities::new(),
                    try_blocks: Vec::new(),
                    ic_size: Some(99),
                }),
                annotations: Annotations {
                    // Pre-existing stale `SlotNumber = 99` in memory!
                    compile_time: vec![Annotation {
                        class_descriptor: ann_desc_sid,
                        elements: vec![AnnotationElem {
                            name: slot_elem_sid,
                            value: AnnotationValue::U32(99),
                        }],
                    }],
                    runtime: Vec::new(),
                    compile_time_type: Vec::new(),
                    runtime_type: Vec::new(),
                },
                param_annotations: ParamAnnotations {
                    compile_time: vec![vec![Annotation {
                        class_descriptor: param_ann_desc_sid,
                        elements: vec![AnnotationElem {
                            name: hook_elem_sid,
                            value: AnnotationValue::Method {
                                name: main_sid,
                                method: Some(MethodIdx(0)),
                                offset: 0,
                            },
                        }],
                    }]],
                    runtime: vec![vec![Annotation {
                        class_descriptor: param_ann_desc_sid,
                        elements: vec![AnnotationElem {
                            name: hook_elem_sid,
                            value: AnnotationValue::Method {
                                name: main_sid,
                                method: Some(MethodIdx(0)),
                                offset: 0,
                            },
                        }],
                    }]],
                },
                debug: None,
            }],
            fields: Vec::new(),
            annotations: Annotations::default(),
        },
    );

    let base_file = File {
        version: Version::new(12, 0, 6, 0),
        checksum: 0,
        size: 0,
        file_type: FileType::Dynamic,
        strings,
        classes,
        literal_arrays: Vec::new(),
        literal_array_header_offsets: Vec::new(),
    };

    // Construct `Module` corresponding to `base_file` + synthesized `L_AAA;`
    // class (with a static string field) and synthesized method `synth_fn`
    // placed inside `L_AAA;`, while `func_main_0` emits 1 `Add2` (`ic_size = 1`).
    let mut m = Module::new();
    let g_sym = m.sym.intern("L_GLOBAL;");
    let a_sym = m.sym.intern("L_AAA;");
    let main_sym = m.sym.intern("func_main_0");
    let synth_fn_sym = m.sym.intern("synth_fn");
    let sf_name = m.sym.intern("TAG");
    let sf_val = m.sym.intern("v1");
    let sf_cid = m.consts.intern(Const::String(sf_val));

    let mut g_cls = ClassData::new(g_sym, g_sym);
    g_cls.modifiers = Modifiers::PUBLIC;
    g_cls.methods = vec![FuncId::new(0)];
    m.classes.push(g_cls);

    let mut a_cls = ClassData::new(a_sym, a_sym);
    a_cls.modifiers = Modifiers::PUBLIC;
    a_cls.methods = vec![FuncId::new(1)];
    a_cls.fields.push(FieldData {
        name: sf_name,
        ty: Ty::Static(StaticTy::U32),
        modifiers: Modifiers::PUBLIC.union(Modifiers::STATIC),
        initial_value: Some(sf_cid),
        annotations: Vec::new(),
    });
    m.classes.push(a_cls);

    // FuncId(0) = `func_main_0` on `L_GLOBAL;` (1 IC slot via `Add2`).
    let mut f0 = FunctionData::new(ClassId::new(0), main_sym, IrFunctionKind::Function);
    let b0 = erek_ir::BlockId::new(0);
    m.blocks.push(Block::default());
    f0.blocks.push(b0);
    let p0 = ValueId::new(0);
    m.values.push(Value {
        def: ValueDef::Param(0),
        ty: Ty::Any,
    });
    f0.params.push(p0);
    let sum = ValueId::new(1);
    m.values.push(Value {
        def: ValueDef::Inst(InstId::new(0)),
        ty: Ty::Any,
    });
    m.insts.push(Inst {
        op: Op::BinaryOp {
            op: erek_ir::BinOp::Add,
            lhs: p0,
            rhs: p0,
        },
        result: Some(sum),
        block: b0,
        loc: None,
    });
    m.insts.push(Inst {
        op: Op::Return { value: Some(sum) },
        result: None,
        block: b0,
        loc: None,
    });
    m.blocks[0].insts.extend([InstId::new(0), InstId::new(1)]);
    m.functions.push(f0);

    // FuncId(1) = `synth_fn` on `L_AAA;` (0 IC slots).
    let mut f1 = FunctionData::new(ClassId::new(1), synth_fn_sym, IrFunctionKind::Function);
    let b1 = erek_ir::BlockId::new(1);
    m.blocks.push(Block::default());
    f1.blocks.push(b1);
    m.insts.push(Inst {
        op: Op::Return { value: None },
        result: None,
        block: b1,
        loc: None,
    });
    m.blocks[1].insts.push(InstId::new(2));
    m.functions.push(f1);

    let rewritten = rewrite_file(&m, &base_file, LowerOptions::default()).expect("rewrite_file");

    // 1. Synthesized class `L_AAA;` preserved its field `TAG = "v1"` (`FieldValue::String`)!
    let v1_sid = rewritten.strings.get("v1").unwrap();
    let a_out = &rewritten.classes[&synth_cls_sid];
    assert_eq!(a_out.fields.len(), 1);
    assert_eq!(
        a_out.fields[0].initial_value,
        Some(FieldValue::String(v1_sid))
    );

    // 2. `L_AAA;::synth_fn` sits at `MethodIdx(0)` and `L_GLOBAL;::func_main_0`
    //    shifted to `MethodIdx(1)` -> both `compile_time` and `runtime`
    //    `param_annotations` on `func_main_0` MUST be remapped to `MethodIdx(1)`!
    let main_out = &rewritten.classes[&global_sid].methods[0];
    assert_eq!(
        main_out.param_annotations.compile_time[0][0].elements[0].value,
        AnnotationValue::Method {
            name: main_sid,
            method: Some(MethodIdx(1)),
            offset: 0,
        }
    );
    assert_eq!(
        main_out.param_annotations.runtime[0][0].elements[0].value,
        AnnotationValue::Method {
            name: main_sid,
            method: Some(MethodIdx(1)),
            offset: 0,
        }
    );

    // 3. Pre-existing `SlotNumber = 99` on `func_main_0` was updated IN MEMORY
    //    to `U32(1)` (`ic_size = 1`) before `encode`!
    assert_eq!(main_out.body.as_ref().unwrap().ic_size, Some(1));
    assert_eq!(
        main_out.annotations.compile_time[0].elements[0].value,
        AnnotationValue::U32(1)
    );
}

/// `rewrite_file_owned` produces 100% byte-identical `.abc` output (and
/// identical `StringId` order, classes, literal arrays, `_ESSlotNumberAnnotation`,
/// and `MethodDebugInfo`) to `rewrite_file` across multi-batch modules
/// (`> MAX_LOWER_BATCH_FUNCS`), and lowering onto a `decode_lazy`
/// (`MethodCode::Span`) `base_file` produces byte-identical output to
/// lowering onto an eager `decode` `base_file` (`#49`, `#84`).
#[test]
fn rewrite_file_owned_and_lazy_span_base_file_are_byte_identical_across_batches() {
    use erek_ir::{ColumnEntry as IrColumnEntry, DebugData, LineEntry as IrLineEntry, Loc};
    use std::sync::Arc;

    let mut b = erek_abc_file::Builder::new();
    b.set_api(12, "beta1");
    let cls = b.add_global_class();
    b.class_set_source_lang(cls, FileSourceLang::EcmaScript);
    let proto = b.create_proto(Type::Tagged, &[Type::Tagged]);
    let (code, _) = erek_abc_isa::encode(&[
        erek_abc_isa::Bytecode::Lda(erek_abc_isa::Reg(0)),
        erek_abc_isa::Bytecode::Return,
    ])
    .unwrap();
    let m_h = b.class_add_method(cls, "func_main_0", proto, AccessFlags::STATIC, &code, 0, 1);
    b.method_set_source_lang(m_h, FileSourceLang::EcmaScript);
    let base_bytes = b.finalize().unwrap();

    let eager_base = erek_abc_file::decode(&base_bytes).unwrap();
    let lazy_base = erek_abc_file::decode_lazy(Arc::from(base_bytes.as_slice())).unwrap();
    assert!(matches!(
        eager_base
            .all_methods()
            .next()
            .unwrap()
            .1
            .body
            .as_ref()
            .unwrap()
            .code,
        MethodCode::Decoded(_)
    ));
    assert!(matches!(
        lazy_base
            .all_methods()
            .next()
            .unwrap()
            .1
            .body
            .as_ref()
            .unwrap()
            .code,
        MethodCode::Span(_)
    ));

    let mut module = erek_abc_lift::lift_file(&lazy_base).unwrap();

    // Enrich `func_main_0` with IC op (`Add`), synthesized literal array,
    // and `DebugData` (source_file, source_code, line_table, column_table, param_names).
    let f0_bb = module.functions[0].blocks[0];
    module.blocks[f0_bb.index()].insts.clear();
    let p0 = module.functions[0].params[0];
    let lit_str = module.sym.intern("batch_lit_payload\0nul_🚀");
    let lit_cid = module.consts.push(Const::String(lit_str));
    let arr_shape = module.consts.push_array(vec![lit_cid]);
    let v_arr = ValueId::new(module.values.len() as u32);
    let i_arr = InstId::new(module.insts.len() as u32);
    module.values.push(Value {
        def: ValueDef::Inst(i_arr),
        ty: Ty::Any,
    });
    module.insts.push(Inst {
        op: Op::AllocArray {
            shape: Some(arr_shape),
        },
        result: Some(v_arr),
        block: f0_bb,
        loc: Some(Loc {
            line: 10,
            column: Some(4),
        }),
    });
    let v_sum = ValueId::new(module.values.len() as u32);
    let i_sum = InstId::new(module.insts.len() as u32);
    module.values.push(Value {
        def: ValueDef::Inst(i_sum),
        ty: Ty::Any,
    });
    module.insts.push(Inst {
        op: Op::BinaryOp {
            op: erek_ir::BinOp::Add,
            lhs: p0,
            rhs: v_arr,
        },
        result: Some(v_sum),
        block: f0_bb,
        loc: Some(Loc {
            line: 11,
            column: Some(8),
        }),
    });
    let i_ret = InstId::new(module.insts.len() as u32);
    module.insts.push(Inst {
        op: Op::Return { value: Some(v_sum) },
        result: None,
        block: f0_bb,
        loc: Some(Loc {
            line: 12,
            column: Some(2),
        }),
    });
    module.blocks[f0_bb.index()]
        .insts
        .extend([i_arr, i_sum, i_ret]);

    let sf_sym = module.sym.intern("entry.ts");
    let param_sym = module.sym.intern("inputArg");
    module.functions[0].debug = Some(DebugData {
        source_file: Some(sf_sym),
        source_code: Some(Arc::from("export function main(inputArg) {}")),
        line_table: vec![
            IrLineEntry {
                inst: i_arr,
                line: 10,
            },
            IrLineEntry {
                inst: i_sum,
                line: 11,
            },
            IrLineEntry {
                inst: i_ret,
                line: 12,
            },
        ],
        column_table: vec![
            IrColumnEntry {
                inst: i_arr,
                column: 4,
            },
            IrColumnEntry {
                inst: i_sum,
                column: 8,
            },
            IrColumnEntry {
                inst: i_ret,
                column: 2,
            },
        ],
        local_names: Vec::new(),
        param_names: vec![param_sym],
        scope_names: None,
    });

    // Synthesize a new class + > 520 helper functions so `build_lower_batches`
    // spans multiple `MAX_LOWER_BATCH_FUNCS = 512` batches!
    let synth_cls_sym = module.sym.intern("LSynthBatch;");
    let mut synth_cls = ClassData::new(synth_cls_sym, synth_cls_sym);
    synth_cls.modifiers = Modifiers::PUBLIC;
    let synth_cls_id = ClassId::new(module.classes.len() as u32);
    module.classes.push(synth_cls);

    for idx in 0..530usize {
        let h_sym = module.sym.intern(&format!("batch_helper_{idx}"));
        let h_fid = FuncId::new(module.functions.len() as u32);
        let h_bb = erek_ir::BlockId::new(module.blocks.len() as u32);
        module.blocks.push(Block::default());

        let s_sym = module.sym.intern(&format!("batch_str_{idx}"));
        let s_cid = module.consts.push(Const::String(s_sym));
        let v_s = ValueId::new(module.values.len() as u32);
        let i_s = InstId::new(module.insts.len() as u32);
        module.values.push(Value {
            def: ValueDef::Inst(i_s),
            ty: Ty::Any,
        });
        module.insts.push(Inst {
            op: Op::LoadConst(s_cid),
            result: Some(v_s),
            block: h_bb,
            loc: None,
        });
        let i_hr = InstId::new(module.insts.len() as u32);
        module.insts.push(Inst {
            op: Op::Return { value: Some(v_s) },
            result: None,
            block: h_bb,
            loc: None,
        });
        module.blocks[h_bb.index()].insts.extend([i_s, i_hr]);

        let mut hf = FunctionData::new(synth_cls_id, h_sym, IrFunctionKind::Function);
        hf.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
        hf.blocks.push(h_bb);
        module.functions.push(hf);
        module.classes[synth_cls_id.index()].methods.push(h_fid);
    }
    assert!(build_lower_batches(&module).len() >= 2);
    assert!(verify_module(&module).is_ok());

    let opts = LowerOptions::default();
    let rw_ref = rewrite_file(&module, &eager_base, opts).expect("rewrite_file eager");
    let rw_owned =
        rewrite_file_owned(&module, eager_base.clone(), opts).expect("rewrite_file_owned eager");
    let rw_lazy = rewrite_file_owned(&module, lazy_base, opts).expect("rewrite_file_owned lazy");

    let enc_ref = erek_abc_file::encode(&rw_ref).expect("encode rw_ref");
    let enc_owned = erek_abc_file::encode(&rw_owned).expect("encode rw_owned");
    let enc_lazy = erek_abc_file::encode(&rw_lazy).expect("encode rw_lazy");

    assert_eq!(
        enc_ref, enc_owned,
        "rewrite_file and rewrite_file_owned must emit 100% identical .abc bytes"
    );
    assert_eq!(
        enc_ref, enc_lazy,
        "lowering onto decode_lazy (MethodCode::Span) must emit 100% identical .abc bytes to eager decode"
    );

    let rw_strings: Vec<(StringId, &str)> = rw_ref.strings.iter().collect();
    let owned_strings: Vec<(StringId, &str)> = rw_owned.strings.iter().collect();
    let lazy_strings: Vec<(StringId, &str)> = rw_lazy.strings.iter().collect();
    assert_eq!(rw_strings, owned_strings);
    assert_eq!(rw_strings, lazy_strings);
}

/// Deep shared diamond `ConstId` literal DAG (`depth = 48 >= 40`, `2^48`
/// unmemoized paths over `O(depth)` `ConstPool` entries) lowers, relocates via
/// `EntityResolver` / `lower_module_bodies`, and rewrites with newly
/// synthesized outer diamond layers in `O(|ConstPool|)` time on a `256 KiB`
/// stack, while a `depth = 48` diamond rooted over an invalid element fails
/// instantaneously with `LowerError::UntraceableEntity` (`#103` `P3-LOWER-1`).
#[test]
fn deep_diamond_const_shape_dag_lowers_and_rewrites_in_linear_pool_time() {
    let handle = std::thread::Builder::new()
        .name("diamond-48-lit-256k".into())
        .stack_size(256 * 1024)
        .spawn(|| {
            const DEPTH: usize = 48;

            let mut m = Module::new();
            let g_desc = m.sym.intern("L_GLOBAL;");
            let mut g_cls = ClassData::new(g_desc, g_desc);
            g_cls.modifiers = Modifiers::PUBLIC;
            m.classes.push(g_cls);

            let key_a = m.sym.intern("left");
            let key_b = m.sym.intern("right");
            let c_ka = m.consts.intern(Const::String(key_a));
            let c_kb = m.consts.intern(Const::String(key_b));
            let c_leaf = m.consts.intern(Const::Int32(1337));

            // Level 0..=DEPTH diamond DAG alternating `ArrayLiteral([cur, cur])`
            // and `ObjectLiteral { keys: [left, right], values: [cur, cur] }`.
            // Total paths from `cur` to `c_leaf` = `2^49 > 5.6e14`, while
            // `ConstPool` holds only `DEPTH + 4` constants!
            let mut cur = m.consts.push_array(vec![c_leaf, c_leaf]);
            for lvl in 0..DEPTH {
                cur = if lvl % 2 == 0 {
                    m.consts.push_object(vec![c_ka, c_kb], vec![cur, cur])
                } else {
                    m.consts.push_array(vec![cur, cur])
                };
            }
            let base_root = cur;

            // Multiple functions referencing `base_root` repeatedly.
            for fi in 0..4usize {
                let fname = m.sym.intern(&format!("diamond_fn_{fi}"));
                let fid = FuncId::new(m.functions.len() as u32);
                let bb = erek_ir::BlockId::new(m.blocks.len() as u32);
                m.blocks.push(Block::default());
                let mut fdata = FunctionData::new(ClassId::new(0), fname, IrFunctionKind::Function);
                fdata.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
                fdata.blocks.push(bb);
                m.classes[0].methods.push(fid);

                let mut last_val = None;
                for _ in 0..3 {
                    let vid = ValueId::new(m.values.len() as u32);
                    let iid = InstId::new(m.insts.len() as u32);
                    m.values.push(Value {
                        def: ValueDef::Inst(iid),
                        ty: Ty::Any,
                    });
                    m.insts.push(Inst {
                        op: Op::AllocArray {
                            shape: Some(base_root),
                        },
                        result: Some(vid),
                        block: bb,
                        loc: None,
                    });
                    m.blocks[bb.index()].insts.push(iid);
                    last_val = Some(vid);
                }
                let ret_iid = InstId::new(m.insts.len() as u32);
                m.insts.push(Inst {
                    op: Op::Return { value: last_val },
                    result: None,
                    block: bb,
                    loc: None,
                });
                m.blocks[bb.index()].insts.push(ret_iid);
                m.functions.push(fdata);
            }
            assert!(verify_module(&m).is_ok());

            // 1. Standalone `lower_module` materializes exactly `DEPTH + 1` literal arrays.
            let base_file =
                lower_module(&m, Version::new(12, 0, 6, 0)).expect("lower_module diamond 48");
            assert_eq!(base_file.literal_arrays.len(), DEPTH + 1);
            let encoded = erek_abc_file::encode(&base_file).expect("encode diamond 48");
            let decoded = erek_abc_file::decode(&encoded).expect("decode diamond 48");

            // 2. `EntityResolver` & `lower_module_bodies` resolve every `ConstId` in `O(1)`.
            let resolver = crate::method_body::EntityResolver::new(&m, &decoded);
            assert!(resolver.literal_array_idx(base_root).is_some());
            let bodies =
                crate::method_body::lower_module_bodies(&m, &decoded, LowerOptions::default())
                    .expect("lower_module_bodies diamond 48");
            assert_eq!(bodies.len(), 4);
            assert!(bodies.iter().all(Option::is_some));

            // 3. Append two NEW synthesized diamond layers `synth_1`, `synth_2`
            //    above `base_root` and reference `synth_2` repeatedly across all
            //    4 functions: `rewrite_file` & `rewrite_file_owned` must NOT
            //    re-walk `base_root` on every site and must reuse `base_root`'s
            //    existing `LiteralArrayIdx` (`+2` new literal arrays total!).
            let synth_1 = m.consts.push_array(vec![base_root, base_root]);
            let synth_2 = m
                .consts
                .push_object(vec![c_ka, c_kb], vec![synth_1, synth_1]);
            for fdata in m.functions.iter().take(4) {
                let bb = fdata.blocks[0];
                for &iid in &m.blocks[bb.index()].insts {
                    if let Op::AllocArray { shape } = &mut m.insts[iid.index()].op {
                        *shape = Some(synth_2);
                    }
                }
            }
            let rw_ref =
                rewrite_file(&m, &decoded, LowerOptions::default()).expect("rewrite_file diamond");
            let rw_owned = rewrite_file_owned(&m, decoded.clone(), LowerOptions::default())
                .expect("rewrite_file_owned diamond");
            assert_eq!(rw_owned.literal_arrays.len(), DEPTH + 3);
            assert_eq!(
                erek_abc_file::encode(&rw_ref).expect("enc rw_ref"),
                erek_abc_file::encode(&rw_owned).expect("enc rw_owned")
            );

            // 4. Negative `depth = 48` diamond DAG rooted over an invalid JS-literal
            //    element (`Const::Int64`) fails in `O(depth)` across all entrypoints.
            let mut bad = Module::new();
            let bg = bad.sym.intern("L_GLOBAL;");
            let mut bcls = ClassData::new(bg, bg);
            bcls.modifiers = Modifiers::PUBLIC;
            bcls.methods.push(FuncId::new(0));
            bad.classes.push(bcls);
            let bad_leaf = bad.consts.push(Const::Int64(99));
            let mut bad_cur = bad.consts.push_array(vec![bad_leaf, bad_leaf]);
            for _ in 0..DEPTH {
                bad_cur = bad.consts.push_array(vec![bad_cur, bad_cur]);
            }
            let bfn_name = bad.sym.intern("bad_fn");
            let mut bf = FunctionData::new(ClassId::new(0), bfn_name, IrFunctionKind::Function);
            bf.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
            let bbb = erek_ir::BlockId::new(0);
            bad.blocks.push(Block::default());
            bf.blocks.push(bbb);
            let bval = ValueId::new(0);
            bad.values.push(Value {
                def: ValueDef::Inst(InstId::new(0)),
                ty: Ty::Any,
            });
            bad.insts.push(Inst {
                op: Op::AllocArray {
                    shape: Some(bad_cur),
                },
                result: Some(bval),
                block: bbb,
                loc: None,
            });
            bad.insts.push(Inst {
                op: Op::Return { value: Some(bval) },
                result: None,
                block: bbb,
                loc: None,
            });
            bad.blocks[0].insts.extend([InstId::new(0), InstId::new(1)]);
            bad.functions.push(bf);

            assert!(matches!(
                lower_module(&bad, Version::new(12, 0, 6, 0)),
                Err(LowerError::UntraceableEntity {
                    kind: EntityKind::LiteralarrayId,
                    ..
                })
            ));
            assert!(matches!(
                rewrite_file_owned(&bad, decoded.clone(), LowerOptions::default()),
                Err(LowerError::UntraceableEntity {
                    kind: EntityKind::LiteralarrayId,
                    ..
                })
            ));
            let bad_resolver = crate::method_body::EntityResolver::new(&bad, &decoded);
            assert_eq!(bad_resolver.literal_array_idx(bad_cur), None);
        })
        .expect("spawn 256 KiB thread");
    handle
        .join()
        .expect("depth-48 diamond ConstId DAG must lower in O(|ConstPool|) on 256 KiB stack");
}

/// `rewrite_file` / `rewrite_file_owned` pre-index existing class fields by
/// `StringId` (`O(1)` lookup per field, `#103` `P3-LOWER-1`), preserving
/// pre-existing field positions, initializers, and annotations across hundreds
/// of fields while appending newly synthesized fields in deterministic order
/// and remapping shifted `FieldIdx` annotation handles.
#[test]
fn rewrite_file_multi_field_class_merging_preserves_order_annotations_and_remaps() {
    const EXISTING_COUNT: usize = 160;
    const SYNTH_COUNT: usize = 160;

    let mut strings = StringPool::new();
    // Pre-intern `L_AAA;` before `LTarget;` so synthesizing `L_AAA;` with 3
    // fields shifts every `FieldIdx` in `LTarget;` by `+3`.
    let aaa_sid = strings.get_or_intern("L_AAA;");
    let target_sid = strings.get_or_intern("LTarget;");
    let ann_sid = strings.get_or_intern("LFieldAnn;");
    let elem_sid = strings.get_or_intern("ref");
    let fn_sid = strings.get_or_intern("func_main_0");

    let mut existing_fields = Vec::with_capacity(EXISTING_COUNT);
    for i in 0..EXISTING_COUNT {
        let f_sid = strings.get_or_intern(format!("existing_{i}"));
        existing_fields.push(Field {
            name: f_sid,
            offset: 0,
            field_type: Type::I32,
            access_flags: AccessFlags::PUBLIC | AccessFlags::STATIC,
            is_external: false,
            initial_value: Some(FieldValue::I32(i as i32)),
            annotations: Annotations {
                compile_time: vec![Annotation {
                    class_descriptor: ann_sid,
                    elements: vec![AnnotationElem {
                        name: elem_sid,
                        value: AnnotationValue::U32(10_000 + i as u32),
                    }],
                }],
                runtime: Vec::new(),
                compile_time_type: Vec::new(),
                runtime_type: Vec::new(),
            },
        });
    }
    let tracked_existing_idx = 120usize;
    let tracked_existing_name = existing_fields[tracked_existing_idx].name;

    let mut classes = BTreeMap::new();
    classes.insert(
        ann_sid,
        Class {
            descriptor: ann_sid,
            name: ann_sid,
            access_flags: AccessFlags::PUBLIC | AccessFlags::ANNOTATION,
            source_lang: FileSourceLang::EcmaScript,
            source_file: None,
            is_external: true,
            super_class: None,
            interfaces: Vec::new(),
            methods: Vec::new(),
            fields: Vec::new(),
            annotations: Annotations::default(),
        },
    );
    classes.insert(
        target_sid,
        Class {
            descriptor: target_sid,
            name: target_sid,
            access_flags: AccessFlags::PUBLIC,
            source_lang: FileSourceLang::EcmaScript,
            source_file: None,
            is_external: false,
            super_class: None,
            interfaces: Vec::new(),
            methods: vec![Method {
                name: fn_sid,
                offset: 0,
                access_flags: AccessFlags::PUBLIC | AccessFlags::STATIC,
                function_kind: FileFunctionKind::Function,
                source_lang: FileSourceLang::EcmaScript,
                is_external: false,
                return_type: Some(Type::Tagged),
                arg_types: Vec::new(),
                body: Some(MethodBody {
                    num_vregs: 0,
                    num_args: 0,
                    code: MethodCode::Decoded(vec![erek_abc_isa::Bytecode::Returnundefined]),
                    entities: erek_abc_file::MethodEntities::new(),
                    try_blocks: Vec::new(),
                    ic_size: None,
                }),
                annotations: Annotations {
                    compile_time: vec![Annotation {
                        class_descriptor: ann_sid,
                        elements: vec![AnnotationElem {
                            name: elem_sid,
                            value: AnnotationValue::Enum {
                                name: tracked_existing_name,
                                field: Some(FieldIdx(tracked_existing_idx as u32)),
                                offset: 0,
                            },
                        }],
                    }],
                    runtime: Vec::new(),
                    compile_time_type: Vec::new(),
                    runtime_type: Vec::new(),
                },
                param_annotations: ParamAnnotations::default(),
                debug: None,
            }],
            fields: existing_fields,
            annotations: Annotations::default(),
        },
    );

    let base_file = File {
        version: Version::new(12, 0, 6, 0),
        checksum: 0,
        size: 0,
        file_type: FileType::Dynamic,
        strings,
        classes,
        literal_arrays: Vec::new(),
        literal_array_header_offsets: Vec::new(),
    };

    // Build IR `Module`:
    // - Class 0: `LTarget;` merging all 160 existing fields (in reverse order!)
    //   interleaved with 160 newly synthesized fields (with annotations) +
    //   a duplicate reference to `synth_0`.
    // - Class 1: `L_AAA;` (synthesized earlier-sorting class with 3 fields).
    // - Class 2: `LFieldAnn;` (annotation class).
    let mut m = Module::new();
    let t_sym = m.sym.intern("LTarget;");
    let a_sym = m.sym.intern("L_AAA;");
    let ann_sym = m.sym.intern("LFieldAnn;");
    let elem_sym = m.sym.intern("ref");
    let fn_sym = m.sym.intern("func_main_0");

    let mut t_cls = ClassData::new(t_sym, t_sym);
    t_cls.modifiers = Modifiers::PUBLIC;
    t_cls.methods.push(FuncId::new(0));

    let ann_cid = ClassId::new(2);
    for i in 0..EXISTING_COUNT {
        // Reverse order for existing fields so `field_map` exercises random-access lookup.
        let rev = EXISTING_COUNT - 1 - i;
        let ex_sym = m.sym.intern(&format!("existing_{rev}"));
        t_cls.fields.push(FieldData {
            name: ex_sym,
            ty: Ty::Static(StaticTy::I32),
            modifiers: Modifiers::PUBLIC.union(Modifiers::STATIC),
            initial_value: Some(m.consts.intern(Const::Int32(999_999))),
            annotations: Vec::new(),
        });

        let sy_sym = m.sym.intern(&format!("synth_{i}"));
        let sy_val = m.consts.intern(Const::Int32(50_000 + i as u32));
        t_cls.fields.push(FieldData {
            name: sy_sym,
            ty: Ty::Static(StaticTy::I32),
            modifiers: Modifiers::PUBLIC.union(Modifiers::STATIC),
            initial_value: Some(sy_val),
            annotations: vec![erek_ir::Annotation {
                class: ann_cid,
                elements: vec![(elem_sym, AnnValue::Const(sy_val))],
            }],
        });
    }
    // Duplicate synthesized field entry must map to the first-inserted `synth_0`
    // slot without appending a second duplicate `Field` in `out.classes`.
    let dup_sym = m.sym.intern("synth_0");
    t_cls.fields.push(FieldData {
        name: dup_sym,
        ty: Ty::Static(StaticTy::I32),
        modifiers: Modifiers::PUBLIC.union(Modifiers::STATIC),
        initial_value: None,
        annotations: Vec::new(),
    });
    m.classes.push(t_cls);

    let mut a_cls = ClassData::new(a_sym, a_sym);
    a_cls.modifiers = Modifiers::PUBLIC;
    for k in 0..3usize {
        let af_sym = m.sym.intern(&format!("aaa_field_{k}"));
        a_cls.fields.push(FieldData {
            name: af_sym,
            ty: Ty::Static(StaticTy::I32),
            modifiers: Modifiers::PUBLIC.union(Modifiers::STATIC),
            initial_value: Some(m.consts.intern(Const::Int32(k as u32))),
            annotations: Vec::new(),
        });
    }
    m.classes.push(a_cls);

    let mut ann_cls = ClassData::new(ann_sym, ann_sym);
    ann_cls.modifiers = Modifiers::PUBLIC.union(Modifiers::ANNOTATION);
    m.classes.push(ann_cls);

    let mut f0 = FunctionData::new(ClassId::new(0), fn_sym, IrFunctionKind::Function);
    f0.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
    let b0 = erek_ir::BlockId::new(0);
    m.blocks.push(Block::default());
    f0.blocks.push(b0);
    m.insts.push(Inst {
        op: Op::Return { value: None },
        result: None,
        block: b0,
        loc: None,
    });
    m.blocks[0].insts.push(InstId::new(0));
    m.functions.push(f0);

    let rw_ref = rewrite_file(&m, &base_file, LowerOptions::default()).expect("rewrite_file");
    let rw_owned =
        rewrite_file_owned(&m, base_file, LowerOptions::default()).expect("rewrite_file_owned");

    let enc_ref = erek_abc_file::encode(&rw_ref).expect("encode rw_ref");
    let enc_owned = erek_abc_file::encode(&rw_owned).expect("encode rw_owned");
    assert_eq!(enc_ref, enc_owned);

    let out_aaa = &rw_owned.classes[&aaa_sid];
    assert_eq!(out_aaa.fields.len(), 3);

    let out_target = &rw_owned.classes[&target_sid];
    assert_eq!(out_target.fields.len(), EXISTING_COUNT + SYNTH_COUNT);

    // Existing fields `0..EXISTING_COUNT` retained exact original order,
    // initial values (`i`), and base annotations (`10_000 + i`).
    for (i, f) in out_target.fields.iter().enumerate().take(EXISTING_COUNT) {
        assert_eq!(
            rw_owned.strings.as_str(f.name),
            Some(format!("existing_{i}").as_str())
        );
        assert_eq!(f.initial_value, Some(FieldValue::I32(i as i32)));
        assert_eq!(
            f.annotations.compile_time[0].elements[0].value,
            AnnotationValue::U32(10_000 + i as u32)
        );
    }

    // Synthesized fields `EXISTING_COUNT..EXISTING_COUNT + SYNTH_COUNT` appended
    // in exact declaration order with synthesized initializers and annotations.
    for (i, f) in out_target
        .fields
        .iter()
        .skip(EXISTING_COUNT)
        .take(SYNTH_COUNT)
        .enumerate()
    {
        assert_eq!(
            rw_owned.strings.as_str(f.name),
            Some(format!("synth_{i}").as_str())
        );
        assert_eq!(
            f.initial_value,
            Some(FieldValue::I32((50_000 + i as u32) as i32))
        );
        assert_eq!(
            f.annotations.compile_time[0].elements[0].value,
            AnnotationValue::U32(50_000 + i as u32)
        );
    }

    // Pre-existing `FieldIdx(120)` in `func_main_0`'s annotation shifted by `+3`
    // because `L_AAA;` (`StringId(0) < target_sid`) inserted 3 fields ahead of `LTarget;`.
    assert_eq!(
        out_target.methods[0].annotations.compile_time[0].elements[0].value,
        AnnotationValue::Enum {
            name: tracked_existing_name,
            field: Some(FieldIdx((tracked_existing_idx + 3) as u32)),
            offset: 0,
        }
    );

    let decoded = erek_abc_file::decode(&enc_owned).expect("decode multi-field rewritten file");
    let dec_t_sid = decoded.strings.get("LTarget;").unwrap();
    assert_eq!(
        decoded.classes[&dec_t_sid].fields.len(),
        EXISTING_COUNT + SYNTH_COUNT
    );
}

#[test]
fn module_record_class_role_global_and_explicit_frame_abi_roundtrip() {
    use erek_ir::{
        ClassRole, EsModule, ExportDecl, FrameAbi, FrameSlots, FuncRole, ModuleRecord,
        ModuleRecordKind, this_param_index,
    };

    let mut m = Module::new();

    // 0. Non-`L_GLOBAL;` custom carrier marked `ClassRole::Global`.
    let custom_global_desc = m.sym.intern("LEntryGlobal;");
    let mut custom_global = ClassData::new(custom_global_desc, custom_global_desc);
    custom_global.role = ClassRole::Global;
    custom_global.methods = vec![FuncId::new(0)];
    m.classes.push(custom_global);

    // 1. Per-unit `--merge-abc` class owning an `Esm` `ModuleRecord`.
    let unit_desc = m.sym.intern("LSubUnit;");
    let mut unit_cls = ClassData::new(unit_desc, unit_desc);
    unit_cls.modifiers = Modifiers::PUBLIC;
    unit_cls.methods = vec![FuncId::new(1), FuncId::new(2)];
    m.classes.push(unit_cls);

    let sub_dep = m.sym.intern("./sub_dep");
    let sub_sym = m.sym.intern("subVal");
    let _esm_rec = m.add_module_record(ModuleRecord {
        name: unit_desc,
        owner_class: Some(ClassId::new(1)),
        entry_func: Some(FuncId::new(1)),
        kind: ModuleRecordKind::Esm(EsModule {
            imports: vec![ImportDecl::Regular {
                local_name: sub_sym,
                import_name: sub_sym,
                module_request: sub_dep,
            }],
            exports: vec![ExportDecl::Local {
                local_name: sub_sym,
                export_name: sub_sym,
            }],
            module_requests: vec![ModuleRequest {
                specifier: sub_dep,
                lazy: true,
            }],
        }),
    });

    // Also include top-level standalone ESM request so `ClassRole::Global` gets `PUBLIC`.
    let top_dep = m.sym.intern("./top_dep");
    m.module_requests.push(ModuleRequest {
        specifier: top_dep,
        lazy: false,
    });

    // Func 0: `entry` (`FuncRole::ModuleInit`, `FrameAbi::HERMES_DEFAULT` -> `this` at `params[0]`).
    let entry_name = m.sym.intern("entry");
    let mut f0 = FunctionData::new(ClassId::new(0), entry_name, IrFunctionKind::Function);
    f0.role = FuncRole::ModuleInit;
    f0.modifiers = Modifiers::PUBLIC | Modifiers::STATIC | Modifiers::CONCURRENT;
    f0.frame_abi = FrameAbi::HERMES_DEFAULT;
    let b0 = erek_ir::BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    f0.blocks.push(b0);
    let p_this0 = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::Param(0),
        ty: Ty::Any,
    });
    f0.params.push(p_this0);
    let i_ret0 = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::Return {
            value: Some(p_this0),
        },
        result: None,
        block: b0,
        loc: None,
    });
    m.blocks[b0.index()].insts.push(i_ret0);

    // Func 1: `unit_fn` (`FrameAbi::from_call_type_bits(0b1001)` -> `[func][this]`, `this` at `params[1]`).
    let unit_fn_name = m.sym.intern("unit_fn");
    let mut f1 = FunctionData::new(ClassId::new(1), unit_fn_name, IrFunctionKind::Function);
    f1.modifiers = Modifiers::PUBLIC | Modifiers::STATIC | Modifiers::SENDABLE;
    f1.frame_abi = FrameAbi::from_call_type_bits(0b1001);
    let b1 = erek_ir::BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    f1.blocks.push(b1);
    for idx in 0..2u16 {
        let pv = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::Param(idx),
            ty: Ty::Any,
        });
        f1.params.push(pv);
    }
    let p_this1 = f1.params[1];
    let i_ret1 = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::Return {
            value: Some(p_this1),
        },
        result: None,
        block: b1,
        loc: None,
    });
    m.blocks[b1.index()].insts.push(i_ret1);

    // Func 2: external `native` method (`Modifiers::NATIVE`, empty body).
    let native_name = m.sym.intern("native_hook");
    let mut f2 = FunctionData::new(ClassId::new(1), native_name, IrFunctionKind::Function);
    f2.is_external = true;
    f2.modifiers = Modifiers::PUBLIC | Modifiers::NATIVE;

    m.functions.extend([f0, f1, f2]);
    assert!(verify_module(&m).is_ok());

    let lowered = lower_module(&m, Version::new(12, 0, 6, 0)).expect("lower_module");
    let cg_sid = lowered.strings.get("LEntryGlobal;").unwrap();
    assert!(!lowered.classes[&cg_sid].is_external);
    assert!(
        lowered.classes[&cg_sid]
            .access_flags
            .contains(AccessFlags::PUBLIC)
    );
    assert_eq!(
        lowered.classes[&cg_sid].methods[0].function_kind,
        FileFunctionKind::ConcurrentFunction
    );

    let unit_sid = lowered.strings.get("LSubUnit;").unwrap();
    let unit_out = &lowered.classes[&unit_sid];
    assert_eq!(
        unit_out.methods[0].function_kind,
        FileFunctionKind::SendableFunction
    );
    assert!(
        unit_out.methods[1]
            .access_flags
            .contains(AccessFlags::NATIVE)
    );
    assert!(
        unit_out
            .fields
            .iter()
            .any(|f| matches!(f.initial_value, Some(FieldValue::ModuleData(_)))),
        "per-class ModuleRecordKind::Esm must emit FieldValue::ModuleData"
    );
    assert!(
        unit_out
            .fields
            .iter()
            .any(|f| matches!(f.initial_value, Some(FieldValue::ModuleRequestPhase(_)))),
        "lazy per-class request must emit FieldValue::ModuleRequestPhase"
    );

    // Encode -> decode -> lift_file round-trips ConcurrentFunction / SendableFunction,
    // both explicit `FrameAbi`s, and per-class ESM!
    let bytes = erek_abc_file::encode(&lowered).expect("encode");
    let decoded = erek_abc_file::decode(&bytes).expect("decode");
    let dec_cg_sid = decoded.strings.get("LEntryGlobal;").unwrap();
    let dec_unit_sid = decoded.strings.get("LSubUnit;").unwrap();
    assert_eq!(
        decoded.classes[&dec_cg_sid].methods[0].function_kind,
        FileFunctionKind::ConcurrentFunction
    );
    assert_eq!(
        decoded.classes[&dec_unit_sid].methods[0].function_kind,
        FileFunctionKind::SendableFunction
    );
    let relifted = erek_abc_lift::lift_file(&decoded).expect("lift_file");
    assert!(verify_module(&relifted).is_ok());

    let rf_entry = relifted
        .functions
        .iter()
        .find(|f| relifted.sym.as_str(f.name) == Some("entry"))
        .expect("entry lifted");
    assert_eq!(FrameSlots::of(&relifted, rf_entry), FrameSlots::THIS_ONLY);
    assert_eq!(this_param_index(&relifted, rf_entry), Some(0));

    let rf_unit = relifted
        .functions
        .iter()
        .find(|f| relifted.sym.as_str(f.name) == Some("unit_fn"))
        .expect("unit_fn lifted");
    assert_eq!(this_param_index(&relifted, rf_unit), Some(1));

    let r_unit_cid = ClassId::new(
        relifted
            .classes
            .iter()
            .position(|c| relifted.sym.as_str(c.descriptor) == Some("LSubUnit;"))
            .expect("LSubUnit; lifted") as u32,
    );
    let r_esm = relifted
        .class_es_module(r_unit_cid)
        .expect("per-class EsModule preserved across round-trip");
    assert_eq!(r_esm.imports.len(), 1);
    assert_eq!(r_esm.exports.len(), 1);
    assert_eq!(r_esm.module_requests.len(), 1);
    assert!(r_esm.module_requests[0].lazy);
}

#[test]
fn incompatible_and_conflicting_module_records_return_deterministic_errors() {
    use erek_ir::{EsModule, ModuleRecord, ModuleRecordId, ModuleRecordKind};

    let mk_base = || {
        let mut m = Module::new();
        let g_desc = m.sym.intern("L_GLOBAL;");
        let mut cls = ClassData::new(g_desc, g_desc);
        cls.methods = vec![FuncId::new(0)];
        m.classes.push(cls);

        let fn_name = m.sym.intern("func_main_0");
        let mut f0 = FunctionData::new(ClassId::new(0), fn_name, IrFunctionKind::Function);
        let b0 = erek_ir::BlockId::new(0);
        m.blocks.push(Block::default());
        f0.blocks.push(b0);
        m.insts.push(Inst {
            op: Op::Return { value: None },
            result: None,
            block: b0,
            loc: None,
        });
        m.blocks[0].insts.push(InstId::new(0));
        m.functions.push(f0);
        m
    };

    let base_mod = mk_base();
    let base_file = lower_module(&base_mod, Version::new(12, 0, 6, 0)).expect("seed base file");

    // 0. Valid baseline: a single unowned `Esm` record with empty top-level tables lowers cleanly.
    {
        let mut m = mk_base();
        let rec_name = m.sym.intern("standalone_esm");
        let dep = m.sym.intern("./only_dep");
        let _ = m.add_module_record(ModuleRecord {
            name: rec_name,
            owner_class: None,
            entry_func: Some(FuncId::new(0)),
            kind: ModuleRecordKind::Esm(EsModule {
                imports: Vec::new(),
                exports: Vec::new(),
                module_requests: vec![ModuleRequest {
                    specifier: dep,
                    lazy: false,
                }],
            }),
        });
        assert!(verify_module(&m).is_ok());
        let lowered =
            lower_module(&m, Version::new(12, 0, 6, 0)).expect("single unowned ESM must lower");
        let rec_sid = lowered
            .strings
            .get(erek_abc_file::ES_MODULE_RECORD_DESCRIPTOR)
            .expect("_ESModuleRecord emitted");
        assert!(
            lowered.classes[&rec_sid]
                .fields
                .iter()
                .any(|f| matches!(f.initial_value, Some(FieldValue::ModuleData(_))))
        );
    }

    // 1. `ModuleRecordKind::Cjs` -> `LowerError::NonEsmModuleRecord { kind: "Cjs", .. }`
    {
        let mut m = mk_base();
        let cjs_name = m.sym.intern("cjs_unit");
        let cjs_id = m.add_module_record(ModuleRecord {
            name: cjs_name,
            owner_class: None,
            entry_func: Some(FuncId::new(0)),
            kind: ModuleRecordKind::Cjs { module_id: Some(7) },
        });
        assert!(verify_module(&m).is_ok());
        assert!(matches!(
            lower_module(&m, Version::new(12, 0, 6, 0)),
            Err(LowerError::NonEsmModuleRecord { record, kind: "Cjs" }) if record == cjs_id
        ));
        assert!(matches!(
            rewrite_file(&m, &base_file, LowerOptions::default()),
            Err(LowerError::NonEsmModuleRecord { record, kind: "Cjs" }) if record == cjs_id
        ));
    }

    // 2. `ModuleRecordKind::Metro` -> `LowerError::NonEsmModuleRecord { kind: "Metro", .. }`
    {
        let mut m = mk_base();
        let metro_name = m.sym.intern("metro_unit");
        let metro_id = m.add_module_record(ModuleRecord {
            name: metro_name,
            owner_class: None,
            entry_func: Some(FuncId::new(0)),
            kind: ModuleRecordKind::Metro { module_id: 42 },
        });
        assert!(verify_module(&m).is_ok());
        assert!(matches!(
            lower_module(&m, Version::new(12, 0, 6, 0)),
            Err(LowerError::NonEsmModuleRecord { record, kind: "Metro" }) if record == metro_id
        ));
        assert!(matches!(
            rewrite_file(&m, &base_file, LowerOptions::default()),
            Err(LowerError::NonEsmModuleRecord { record, kind: "Metro" }) if record == metro_id
        ));
    }

    // 3. Multiple `owner_class: None` `ModuleRecordKind::Esm` records -> `ConflictingStandaloneEsm`
    {
        let mut m = mk_base();
        let n1 = m.sym.intern("esm_1");
        let n2 = m.sym.intern("esm_2");
        let dep1 = m.sym.intern("./d1");
        let dep2 = m.sym.intern("./d2");
        let _r0 = m.add_module_record(ModuleRecord {
            name: n1,
            owner_class: None,
            entry_func: None,
            kind: ModuleRecordKind::Esm(EsModule {
                imports: Vec::new(),
                exports: Vec::new(),
                module_requests: vec![ModuleRequest {
                    specifier: dep1,
                    lazy: false,
                }],
            }),
        });
        let r1 = m.add_module_record(ModuleRecord {
            name: n2,
            owner_class: None,
            entry_func: None,
            kind: ModuleRecordKind::Esm(EsModule {
                imports: Vec::new(),
                exports: Vec::new(),
                module_requests: vec![ModuleRequest {
                    specifier: dep2,
                    lazy: false,
                }],
            }),
        });
        assert_eq!(r1, ModuleRecordId::new(1));
        assert!(verify_module(&m).is_ok());
        assert!(matches!(
            lower_module(&m, Version::new(12, 0, 6, 0)),
            Err(LowerError::ConflictingStandaloneEsm { record, .. }) if record == r1
        ));
        assert!(matches!(
            rewrite_file(&m, &base_file, LowerOptions::default()),
            Err(LowerError::ConflictingStandaloneEsm { record, .. }) if record == r1
        ));
    }

    // 4. Non-empty top-level `Module.{imports, exports, module_requests}` coexisting
    //    with a non-empty unowned `ModuleRecordKind::Esm` -> `ConflictingStandaloneEsm`
    {
        let mut m = mk_base();
        let top_dep = m.sym.intern("./top");
        m.module_requests.push(ModuleRequest {
            specifier: top_dep,
            lazy: false,
        });
        let rec_name = m.sym.intern("extra_unowned_esm");
        let sub_dep = m.sym.intern("./extra");
        let r0 = m.add_module_record(ModuleRecord {
            name: rec_name,
            owner_class: None,
            entry_func: None,
            kind: ModuleRecordKind::Esm(EsModule {
                imports: Vec::new(),
                exports: Vec::new(),
                module_requests: vec![ModuleRequest {
                    specifier: sub_dep,
                    lazy: false,
                }],
            }),
        });
        assert!(verify_module(&m).is_ok());
        assert!(matches!(
            lower_module(&m, Version::new(12, 0, 6, 0)),
            Err(LowerError::ConflictingStandaloneEsm { record, .. }) if record == r0
        ));
        assert!(matches!(
            rewrite_file(&m, &base_file, LowerOptions::default()),
            Err(LowerError::ConflictingStandaloneEsm { record, .. }) if record == r0
        ));
    }
}

/// `lower_module` -> `erek_abc_file::encode` -> `erek_abc_file::decode`
/// round-trips `.record` fields carrying `u1[]` (`[Z`), `f64[][]` (`[[D`), and
/// `panda.String[]` (`[Lpanda/String;`) literal-array defaults across root
/// `Const::TypedArrayLiteral`, `Const::ArrayLiteral` wrapping
/// `TypedArrayLiteral` / nested `ArrayLiteral`s, `Const::LiteralBufferRef`, and
/// `None` (`#120`).
#[test]
fn standalone_lower_module_record_array_field_defaults_encode_and_decode() {
    let mut m = Module::new();

    // 0..2: external array-type descriptor classes (`[Z`, `[[D`, `[Lpanda/String;`).
    let u1_arr_sym = m.sym.intern("[Z");
    let f64_2d_sym = m.sym.intern("[[D");
    let str_arr_sym = m.sym.intern("[Lpanda/String;");
    let u1_arr_cid = ClassId::new(0);
    let f64_2d_cid = ClassId::new(1);
    let str_arr_cid = ClassId::new(2);
    m.classes.push(ClassData::new(u1_arr_sym, u1_arr_sym));
    m.classes.push(ClassData::new(f64_2d_sym, f64_2d_sym));
    m.classes.push(ClassData::new(str_arr_sym, str_arr_sym));

    // Build literal-array constant shapes:
    let c_true = m.consts.intern(Const::Bool(true));
    let c_false = m.consts.intern(Const::Bool(false));

    // (a) Direct root `Const::TypedArrayLiteral` for `u1[]` (`[Z`): `[true, false, true]`.
    let ta_u1_direct = m.consts.push(Const::TypedArrayLiteral {
        tag: TypedArrayTag::U1,
        items: vec![c_true, c_false, c_true],
    });

    // (b) `Const::ArrayLiteral` wrapping `Const::TypedArrayLiteral` for `u1[]` (`[Z`): `[false, true]`.
    let ta_u1_inner = m.consts.push(Const::TypedArrayLiteral {
        tag: TypedArrayTag::U1,
        items: vec![c_false, c_true],
    });
    let arr_wrapping_u1 = m.consts.push_array(vec![ta_u1_inner]);

    // (c) Nested 2D `f64[][]` (`[[D`): `[[1.5, -0.0, 42.25], [-99.5]]`.
    let c_1_5 = m.consts.intern(Const::number(1.5));
    let c_neg_zero = m.consts.intern(Const::Number((-0.0_f64).to_bits()));
    let c_42_25 = m.consts.intern(Const::number(42.25));
    let c_neg_99_5 = m.consts.intern(Const::number(-99.5));
    let ta_row0 = m.consts.push(Const::TypedArrayLiteral {
        tag: TypedArrayTag::F64,
        items: vec![c_1_5, c_neg_zero, c_42_25],
    });
    let ta_row1 = m.consts.push(Const::TypedArrayLiteral {
        tag: TypedArrayTag::F64,
        items: vec![c_neg_99_5],
    });
    let row0_arr = m.consts.push_array(vec![ta_row0]);
    let row1_arr = m.consts.push_array(vec![ta_row1]);
    let matrix_f64_shape = m.consts.push_array(vec![row0_arr, row1_arr]);

    // (d) `panda.String[]` (`[Lpanda/String;`) via `ArrayLiteral` wrapping `TypedArrayLiteral`:
    //     `["alpha", "beta"]`, plus `Const::LiteralBufferRef` wrapping `["gamma"]`.
    let s_alpha = m.sym.intern("alpha");
    let s_beta = m.sym.intern("beta");
    let s_gamma = m.sym.intern("gamma");
    let c_alpha = m.consts.intern(Const::String(s_alpha));
    let c_beta = m.consts.intern(Const::String(s_beta));
    let c_gamma = m.consts.intern(Const::String(s_gamma));
    let ta_strs = m.consts.push(Const::TypedArrayLiteral {
        tag: TypedArrayTag::String,
        items: vec![c_alpha, c_beta],
    });
    let arr_strs = m.consts.push_array(vec![ta_strs]);
    let ta_gamma = m.consts.push(Const::TypedArrayLiteral {
        tag: TypedArrayTag::String,
        items: vec![c_gamma],
    });
    let buf_ref_strs = m.consts.push(Const::LiteralBufferRef(ta_gamma));

    // 3: `.record LConfigRecord;` with typed array field defaults + unset `[Z` field.
    let rec_desc = m.sym.intern("LConfigRecord;");
    let mut rec_cls = ClassData::new(rec_desc, rec_desc);
    rec_cls.modifiers = Modifiers::PUBLIC;
    let f_flags_direct = m.sym.intern("flags_direct");
    let f_flags_wrapped = m.sym.intern("flags_wrapped");
    let f_matrix = m.sym.intern("matrix_f64");
    let f_labels = m.sym.intern("labels_str");
    let f_labels_buf = m.sym.intern("labels_buf_ref");
    let f_unset = m.sym.intern("unset_arr");
    let pub_static = Modifiers::PUBLIC | Modifiers::STATIC;
    rec_cls.fields.extend([
        FieldData {
            name: f_flags_direct,
            ty: Ty::Static(StaticTy::Reference(u1_arr_cid)),
            modifiers: pub_static,
            initial_value: Some(ta_u1_direct),
            annotations: Vec::new(),
        },
        FieldData {
            name: f_flags_wrapped,
            ty: Ty::Static(StaticTy::Reference(u1_arr_cid)),
            modifiers: pub_static,
            initial_value: Some(arr_wrapping_u1),
            annotations: Vec::new(),
        },
        FieldData {
            name: f_matrix,
            ty: Ty::Static(StaticTy::Reference(f64_2d_cid)),
            modifiers: pub_static,
            initial_value: Some(matrix_f64_shape),
            annotations: Vec::new(),
        },
        FieldData {
            name: f_labels,
            ty: Ty::Static(StaticTy::Reference(str_arr_cid)),
            modifiers: pub_static,
            initial_value: Some(arr_strs),
            annotations: Vec::new(),
        },
        FieldData {
            name: f_labels_buf,
            ty: Ty::Static(StaticTy::Reference(str_arr_cid)),
            modifiers: pub_static,
            initial_value: Some(buf_ref_strs),
            annotations: Vec::new(),
        },
        FieldData {
            name: f_unset,
            ty: Ty::Static(StaticTy::Reference(u1_arr_cid)),
            modifiers: pub_static,
            initial_value: None,
            annotations: Vec::new(),
        },
    ]);
    m.classes.push(rec_cls);

    // 4: `L_GLOBAL;::func_main_0`.
    let g_desc = m.sym.intern("L_GLOBAL;");
    let mut g_cls = ClassData::new(g_desc, g_desc);
    g_cls.modifiers = Modifiers::PUBLIC;
    g_cls.methods.push(FuncId::new(0));
    let g_cid = ClassId::new(m.classes.len() as u32);
    m.classes.push(g_cls);

    let main_sym = m.sym.intern("func_main_0");
    let mut f0 = FunctionData::new(g_cid, main_sym, IrFunctionKind::Function);
    f0.modifiers = pub_static;
    let b0 = erek_ir::BlockId::new(0);
    m.blocks.push(Block::default());
    f0.blocks.push(b0);
    m.insts.push(Inst {
        op: Op::Return { value: None },
        result: None,
        block: b0,
        loc: None,
    });
    m.blocks[0].insts.push(InstId::new(0));
    m.functions.push(f0);

    assert!(verify_module(&m).is_ok());

    let lowered = lower_module(&m, Version::new(12, 0, 6, 0)).expect("lower_module");
    let bytes = erek_abc_file::encode(&lowered).expect("encode record array fields");
    let decoded = erek_abc_file::decode(&bytes).expect("decode record array fields");

    for arr_desc in ["[Z", "[[D", "[Lpanda/String;"] {
        let sid = decoded.strings.get(arr_desc).expect("array descriptor");
        assert!(
            decoded.classes[&sid].is_external,
            "array descriptor {arr_desc} must encode as an external foreign class"
        );
    }

    let rec_sid = decoded.strings.get("LConfigRecord;").expect("record class");
    let u1_sid = decoded.strings.get("[Z").unwrap();
    let f64_2d_sid = decoded.strings.get("[[D").unwrap();
    let str_arr_sid = decoded.strings.get("[Lpanda/String;").unwrap();
    let rec = &decoded.classes[&rec_sid];
    assert_eq!(rec.fields.len(), 6);

    // 0: `flags_direct`: `u1[] = [true, false, true]`
    assert_eq!(rec.fields[0].field_type, Type::Reference(u1_sid));
    let Some(FieldValue::LiteralArrayRef { index: idx0, .. }) = rec.fields[0].initial_value else {
        panic!("expected LiteralArrayRef on flags_direct");
    };
    assert_eq!(
        decoded.literal_arrays[idx0.index()].values,
        vec![LiteralValue::ArrayU1(vec![true, false, true])]
    );

    // 1: `flags_wrapped`: `u1[] = [false, true]`
    assert_eq!(rec.fields[1].field_type, Type::Reference(u1_sid));
    let Some(FieldValue::LiteralArrayRef { index: idx1, .. }) = rec.fields[1].initial_value else {
        panic!("expected LiteralArrayRef on flags_wrapped");
    };
    assert_eq!(
        decoded.literal_arrays[idx1.index()].values,
        vec![LiteralValue::ArrayU1(vec![false, true])]
    );

    // 2: `matrix_f64`: `f64[][] = [[1.5, -0.0, 42.25], [-99.5]]`
    assert_eq!(rec.fields[2].field_type, Type::Reference(f64_2d_sid));
    let Some(FieldValue::LiteralArrayRef { index: idx2, .. }) = rec.fields[2].initial_value else {
        panic!("expected LiteralArrayRef on matrix_f64");
    };
    let outer_vals = &decoded.literal_arrays[idx2.index()].values;
    assert_eq!(outer_vals.len(), 2);
    let (LiteralValue::LiteralArray(r0_idx), LiteralValue::LiteralArray(r1_idx)) =
        (&outer_vals[0], &outer_vals[1])
    else {
        panic!("expected 2 nested LiteralArray entries, got {outer_vals:?}");
    };
    let LiteralValue::ArrayF64(r0_f64) = &decoded.literal_arrays[r0_idx.index()].values[0] else {
        panic!("expected ArrayF64 in row 0");
    };
    assert_eq!(r0_f64.len(), 3);
    assert_eq!(r0_f64[0].to_bits(), 1.5_f64.to_bits());
    assert_eq!(r0_f64[1].to_bits(), (-0.0_f64).to_bits());
    assert_eq!(r0_f64[2].to_bits(), 42.25_f64.to_bits());
    assert_eq!(
        decoded.literal_arrays[r1_idx.index()].values,
        vec![LiteralValue::ArrayF64(vec![-99.5])]
    );

    // 3: `labels_str`: `panda.String[] = ["alpha", "beta"]`
    assert_eq!(rec.fields[3].field_type, Type::Reference(str_arr_sid));
    let Some(FieldValue::LiteralArrayRef { index: idx3, .. }) = rec.fields[3].initial_value else {
        panic!("expected LiteralArrayRef on labels_str");
    };
    let LiteralValue::ArrayString(sids3) = &decoded.literal_arrays[idx3.index()].values[0] else {
        panic!("expected ArrayString on labels_str");
    };
    let strs3: Vec<&str> = sids3
        .iter()
        .map(|&s| decoded.strings.as_str(s).unwrap())
        .collect();
    assert_eq!(strs3, vec!["alpha", "beta"]);

    // 4: `labels_buf_ref`: `panda.String[] = ["gamma"]`
    assert_eq!(rec.fields[4].field_type, Type::Reference(str_arr_sid));
    let Some(FieldValue::LiteralArrayRef { index: idx4, .. }) = rec.fields[4].initial_value else {
        panic!("expected LiteralArrayRef on labels_buf_ref");
    };
    let LiteralValue::ArrayString(sids4) = &decoded.literal_arrays[idx4.index()].values[0] else {
        panic!("expected ArrayString on labels_buf_ref");
    };
    assert_eq!(sids4.len(), 1);
    assert_eq!(decoded.strings.as_str(sids4[0]), Some("gamma"));

    // 5: `unset_arr`: `None`
    assert_eq!(rec.fields[5].field_type, Type::Reference(u1_sid));
    assert_eq!(rec.fields[5].initial_value, None);
}

/// `rewrite_file_owned` / `rewrite_file` on `.record` array field defaults (`#120`):
/// - preserves untouched `FieldValue::LiteralArrayRef` verbatim (retaining BOTH
///   `existing_idx` under duplicate literal arrays AND wire `source_offset`);
/// - leaves `Type::U32` `scopeNames` (`_ESScopeNamesRecord` and per-class) and
///   `typeSummaryOffset` `LiteralArrayRef`s untouched when `fdata.initial_value`
///   is `None`;
/// - updates existing array fields when `fdata.initial_value` changes shape or
///   transitions from `None` -> `Some(...)`;
/// - clears existing `[`-prefixed `Type::Reference` `LiteralArrayRef`s when
///   `fdata.initial_value` becomes `None`;
/// - materializes newly synthesized `.record` array fields on both existing and
///   newly merged classes.
#[test]
fn rewrite_file_owned_preserves_mutates_clears_and_synthesizes_record_array_fields() {
    use erek_abc_file::LiteralArray;

    let mut strings = StringPool::new();
    let u1_arr_sid = strings.get_or_intern("[Z");
    let f64_arr_sid = strings.get_or_intern("[D");
    let f64_2d_sid = strings.get_or_intern("[[D");
    let str_arr_sid = strings.get_or_intern("[Lpanda/String;");
    let scope_rec_sid = strings.get_or_intern(erek_abc_file::ES_SCOPE_NAMES_RECORD_DESCRIPTOR);
    let scope_file_sid = strings.get_or_intern("entry.ets");
    let unit_sid = strings.get_or_intern("LModuleUnit;");
    let scope_names_sid = strings.get_or_intern(erek_abc_file::SCOPE_NAMES_FIELD);
    let type_summary_sid = strings.get_or_intern(erek_abc_file::TYPE_SUMMARY_OFFSET_FIELD);
    let f_untouched_dup_sid = strings.get_or_intern("untouched_dup");
    let f_mutated_f64_sid = strings.get_or_intern("mutated_f64");
    let f_populated_sid = strings.get_or_intern("populated_from_none");
    let f_cleared_sid = strings.get_or_intern("cleared_strs");
    let main_sid = strings.get_or_intern("func_main_0");
    let old_tag_sid = strings.get_or_intern("old_tag");
    let scope_var_sid = strings.get_or_intern("capturedVar");
    let user_scope_sid = strings.get_or_intern("user_scope");

    let literal_arrays = vec![
        // 0 & 1: duplicate literal arrays `[true, false]` at distinct offsets!
        LiteralArray::with_source_offset(0x1100, vec![LiteralValue::ArrayU1(vec![true, false])]),
        LiteralArray::with_source_offset(0x2200, vec![LiteralValue::ArrayU1(vec![true, false])]),
        // 2: initial `[10.0, 20.0]` for `mutated_f64`
        LiteralArray::with_source_offset(0x3300, vec![LiteralValue::ArrayF64(vec![10.0, 20.0])]),
        // 3: initial `["old_tag"]` for `cleared_strs`
        LiteralArray::with_source_offset(
            0x4400,
            vec![LiteralValue::ArrayString(vec![old_tag_sid])],
        ),
        // 4: `scopeNames` literal array
        LiteralArray::with_source_offset(
            0x5500,
            vec![
                LiteralValue::Integer(1),
                LiteralValue::String(scope_var_sid),
            ],
        ),
        // 5: `typeSummaryOffset` literal array
        LiteralArray::with_source_offset(0x6600, vec![LiteralValue::Integer(0)]),
        // 6: overloaded `panda.String[] scopeNames = ["user_scope"]` literal array
        LiteralArray::with_source_offset(
            0x7700,
            vec![LiteralValue::ArrayString(vec![user_scope_sid])],
        ),
    ];

    let mk_foreign = |sid: StringId| Class {
        descriptor: sid,
        name: sid,
        access_flags: AccessFlags::empty(),
        source_lang: FileSourceLang::PandaAssembly,
        source_file: None,
        is_external: true,
        super_class: None,
        interfaces: Vec::new(),
        methods: Vec::new(),
        fields: Vec::new(),
        annotations: Annotations::default(),
    };

    let mut classes = BTreeMap::new();
    for sid in [u1_arr_sid, f64_arr_sid, f64_2d_sid, str_arr_sid] {
        classes.insert(sid, mk_foreign(sid));
    }
    classes.insert(
        scope_rec_sid,
        Class {
            descriptor: scope_rec_sid,
            name: scope_rec_sid,
            access_flags: AccessFlags::PUBLIC,
            source_lang: FileSourceLang::EcmaScript,
            source_file: None,
            is_external: false,
            super_class: None,
            interfaces: Vec::new(),
            methods: Vec::new(),
            fields: vec![Field {
                name: scope_file_sid,
                offset: 0x100,
                field_type: Type::U32,
                access_flags: AccessFlags::STATIC,
                is_external: false,
                initial_value: Some(FieldValue::LiteralArrayRef {
                    index: LiteralArrayIdx(4),
                    source_offset: Some(0x5500),
                }),
                annotations: Annotations::default(),
            }],
            annotations: Annotations::default(),
        },
    );
    classes.insert(
        unit_sid,
        Class {
            descriptor: unit_sid,
            name: unit_sid,
            access_flags: AccessFlags::PUBLIC,
            source_lang: FileSourceLang::EcmaScript,
            source_file: None,
            is_external: false,
            super_class: None,
            interfaces: Vec::new(),
            methods: vec![Method {
                name: main_sid,
                offset: 0,
                access_flags: AccessFlags::PUBLIC | AccessFlags::STATIC,
                function_kind: FileFunctionKind::Function,
                source_lang: FileSourceLang::EcmaScript,
                is_external: false,
                return_type: Some(Type::Tagged),
                arg_types: Vec::new(),
                body: Some(MethodBody {
                    num_vregs: 0,
                    num_args: 0,
                    code: MethodCode::Decoded(vec![erek_abc_isa::Bytecode::Returnundefined]),
                    entities: erek_abc_file::MethodEntities::new(),
                    try_blocks: Vec::new(),
                    ic_size: None,
                }),
                annotations: Annotations::default(),
                param_annotations: ParamAnnotations::default(),
                debug: None,
            }],
            fields: vec![
                Field {
                    name: scope_names_sid,
                    offset: 0x200,
                    field_type: Type::U32,
                    access_flags: AccessFlags::STATIC,
                    is_external: false,
                    initial_value: Some(FieldValue::LiteralArrayRef {
                        index: LiteralArrayIdx(4),
                        source_offset: Some(0x5500),
                    }),
                    annotations: Annotations::default(),
                },
                Field {
                    name: type_summary_sid,
                    offset: 0x204,
                    field_type: Type::U32,
                    access_flags: AccessFlags::STATIC,
                    is_external: false,
                    initial_value: Some(FieldValue::LiteralArrayRef {
                        index: LiteralArrayIdx(5),
                        source_offset: Some(0x6600),
                    }),
                    annotations: Annotations::default(),
                },
                Field {
                    name: f_untouched_dup_sid,
                    offset: 0x208,
                    field_type: Type::Reference(u1_arr_sid),
                    access_flags: AccessFlags::PUBLIC | AccessFlags::STATIC,
                    is_external: false,
                    // Intentionally points at duplicate `LiteralArrayIdx(1)` (not min `0`)!
                    initial_value: Some(FieldValue::LiteralArrayRef {
                        index: LiteralArrayIdx(1),
                        source_offset: Some(0x2200),
                    }),
                    annotations: Annotations::default(),
                },
                Field {
                    name: f_mutated_f64_sid,
                    offset: 0x20C,
                    field_type: Type::Reference(f64_arr_sid),
                    access_flags: AccessFlags::PUBLIC | AccessFlags::STATIC,
                    is_external: false,
                    initial_value: Some(FieldValue::LiteralArrayRef {
                        index: LiteralArrayIdx(2),
                        source_offset: Some(0x3300),
                    }),
                    annotations: Annotations::default(),
                },
                Field {
                    name: f_populated_sid,
                    offset: 0x210,
                    field_type: Type::Reference(u1_arr_sid),
                    access_flags: AccessFlags::PUBLIC | AccessFlags::STATIC,
                    is_external: false,
                    initial_value: None,
                    annotations: Annotations::default(),
                },
                Field {
                    name: f_cleared_sid,
                    offset: 0x214,
                    field_type: Type::Reference(str_arr_sid),
                    access_flags: AccessFlags::PUBLIC | AccessFlags::STATIC,
                    is_external: false,
                    initial_value: Some(FieldValue::LiteralArrayRef {
                        index: LiteralArrayIdx(3),
                        source_offset: Some(0x4400),
                    }),
                    annotations: Annotations::default(),
                },
                Field {
                    // Overloaded `(scopeNames, [Lpanda/String;)` coexisting with `(scopeNames, u32)`!
                    name: scope_names_sid,
                    offset: 0x218,
                    field_type: Type::Reference(str_arr_sid),
                    access_flags: AccessFlags::PUBLIC | AccessFlags::STATIC,
                    is_external: false,
                    initial_value: Some(FieldValue::LiteralArrayRef {
                        index: LiteralArrayIdx(6),
                        source_offset: Some(0x7700),
                    }),
                    annotations: Annotations::default(),
                },
            ],
            annotations: Annotations::default(),
        },
    );

    let base_file = File {
        version: Version::new(12, 0, 6, 0),
        checksum: 0,
        size: 0,
        file_type: FileType::Dynamic,
        strings,
        classes,
        literal_arrays,
        literal_array_header_offsets: Vec::new(),
    };

    // Build IR `Module` with untouched, mutated, cleared, and synthesized fields.
    let mut m = Module::new();
    let u1_arr_sym = m.sym.intern("[Z");
    let f64_arr_sym = m.sym.intern("[D");
    let f64_2d_sym = m.sym.intern("[[D");
    let str_arr_sym = m.sym.intern("[Lpanda/String;");
    let u1_cid = ClassId::new(0);
    let f64_cid = ClassId::new(1);
    let f64_2d_cid = ClassId::new(2);
    let str_cid = ClassId::new(3);
    m.classes.push(ClassData::new(u1_arr_sym, u1_arr_sym));
    m.classes.push(ClassData::new(f64_arr_sym, f64_arr_sym));
    m.classes.push(ClassData::new(f64_2d_sym, f64_2d_sym));
    m.classes.push(ClassData::new(str_arr_sym, str_arr_sym));

    // `_ESScopeNamesRecord` (`ClassId(4)`)
    let scope_rec_sym = m
        .sym
        .intern(erek_abc_file::ES_SCOPE_NAMES_RECORD_DESCRIPTOR);
    let scope_file_sym = m.sym.intern("entry.ets");
    let mut scope_rec_cls = ClassData::new(scope_rec_sym, scope_rec_sym);
    scope_rec_cls.modifiers = Modifiers::PUBLIC;
    scope_rec_cls.fields.push(FieldData {
        name: scope_file_sym,
        ty: Ty::Static(StaticTy::U32),
        modifiers: Modifiers::STATIC,
        initial_value: None,
        annotations: Vec::new(),
    });
    m.classes.push(scope_rec_cls);

    // Const shapes in IR:
    let c_true = m.consts.intern(Const::Bool(true));
    let c_false = m.consts.intern(Const::Bool(false));
    let ta_same_u1 = m.consts.push(Const::TypedArrayLiteral {
        tag: TypedArrayTag::U1,
        items: vec![c_true, c_false],
    });
    let same_u1_wrapped = m.consts.push_array(vec![ta_same_u1]);

    let c_99_5 = m.consts.intern(Const::number(99.5));
    let c_neg_12_25 = m.consts.intern(Const::number(-12.25));
    let c_0_5 = m.consts.intern(Const::number(0.5));
    let new_f64_ta = m.consts.push(Const::TypedArrayLiteral {
        tag: TypedArrayTag::F64,
        items: vec![c_99_5, c_neg_12_25, c_0_5],
    });

    let c_3_25 = m.consts.intern(Const::number(3.25));
    let c_6_5 = m.consts.intern(Const::number(6.5));
    let c_7_5 = m.consts.intern(Const::number(7.5));
    let r0_ta = m.consts.push(Const::TypedArrayLiteral {
        tag: TypedArrayTag::F64,
        items: vec![c_3_25],
    });
    let r1_ta = m.consts.push(Const::TypedArrayLiteral {
        tag: TypedArrayTag::F64,
        items: vec![c_6_5, c_7_5],
    });
    let r0_arr = m.consts.push_array(vec![r0_ta]);
    let r1_arr = m.consts.push_array(vec![r1_ta]);
    let synth_2d_shape = m.consts.push_array(vec![r0_arr, r1_arr]);

    let s_merged_a = m.sym.intern("merged_a");
    let s_merged_b = m.sym.intern("merged_b");
    let c_merged_a = m.consts.intern(Const::String(s_merged_a));
    let c_merged_b = m.consts.intern(Const::String(s_merged_b));
    let synth_strs_ta = m.consts.push(Const::TypedArrayLiteral {
        tag: TypedArrayTag::String,
        items: vec![c_merged_a, c_merged_b],
    });
    let synth_strs_shape = m.consts.push_array(vec![synth_strs_ta]);

    let s_cap = m.sym.intern("capturedVar");
    let c_one = m.consts.intern(Const::Int32(1));
    let c_cap = m.consts.intern(Const::String(s_cap));
    let scope_shape = m.consts.push_array(vec![c_one, c_cap]);

    let s_user_scope = m.sym.intern("user_scope");
    let c_user_scope = m.consts.intern(Const::String(s_user_scope));
    let user_scope_ta = m.consts.push(Const::TypedArrayLiteral {
        tag: TypedArrayTag::String,
        items: vec![c_user_scope],
    });
    let user_scope_shape = m.consts.push_array(vec![user_scope_ta]);

    // `LModuleUnit;` (`ClassId(5)`)
    let unit_sym = m.sym.intern("LModuleUnit;");
    let mut unit_cls = ClassData::new(unit_sym, unit_sym);
    unit_cls.modifiers = Modifiers::PUBLIC;
    unit_cls.scope_names = Some(scope_shape);
    unit_cls.methods.push(FuncId::new(0));
    let pub_static = Modifiers::PUBLIC | Modifiers::STATIC;
    let sn_sym = m.sym.intern(erek_abc_file::SCOPE_NAMES_FIELD);
    let ts_sym = m.sym.intern(erek_abc_file::TYPE_SUMMARY_OFFSET_FIELD);
    let untouched_sym = m.sym.intern("untouched_dup");
    let mutated_sym = m.sym.intern("mutated_f64");
    let populated_sym = m.sym.intern("populated_from_none");
    let cleared_sym = m.sym.intern("cleared_strs");
    let synth_2d_sym = m.sym.intern("synth_2d");
    unit_cls.fields.extend([
        FieldData {
            name: sn_sym,
            ty: Ty::Static(StaticTy::U32),
            modifiers: Modifiers::STATIC,
            initial_value: None,
            annotations: Vec::new(),
        },
        FieldData {
            name: ts_sym,
            ty: Ty::Static(StaticTy::U32),
            modifiers: Modifiers::STATIC,
            initial_value: None,
            annotations: Vec::new(),
        },
        FieldData {
            name: untouched_sym,
            ty: Ty::Static(StaticTy::Reference(u1_cid)),
            modifiers: pub_static,
            initial_value: Some(same_u1_wrapped),
            annotations: Vec::new(),
        },
        FieldData {
            name: mutated_sym,
            ty: Ty::Static(StaticTy::Reference(f64_cid)),
            modifiers: pub_static,
            initial_value: Some(new_f64_ta),
            annotations: Vec::new(),
        },
        FieldData {
            name: populated_sym,
            ty: Ty::Static(StaticTy::Reference(u1_cid)),
            modifiers: pub_static,
            initial_value: Some(ta_same_u1),
            annotations: Vec::new(),
        },
        FieldData {
            name: cleared_sym,
            ty: Ty::Static(StaticTy::Reference(str_cid)),
            modifiers: pub_static,
            initial_value: None,
            annotations: Vec::new(),
        },
        FieldData {
            name: sn_sym,
            ty: Ty::Static(StaticTy::Reference(str_cid)),
            modifiers: pub_static,
            initial_value: Some(user_scope_shape),
            annotations: Vec::new(),
        },
        FieldData {
            name: synth_2d_sym,
            ty: Ty::Static(StaticTy::Reference(f64_2d_cid)),
            modifiers: pub_static,
            initial_value: Some(synth_2d_shape),
            annotations: Vec::new(),
        },
    ]);
    let unit_cid = ClassId::new(m.classes.len() as u32);
    m.classes.push(unit_cls);

    // Newly synthesized `--merge-abc` record class `LSynthRecord;` (`ClassId(6)`),
    // also carrying BOTH `scope_names` (`u32 scopeNames`) and `panda.String[] scopeNames`!
    let synth_rec_sym = m.sym.intern("LSynthRecord;");
    let mut synth_rec_cls = ClassData::new(synth_rec_sym, synth_rec_sym);
    synth_rec_cls.modifiers = Modifiers::PUBLIC;
    synth_rec_cls.scope_names = Some(scope_shape);
    synth_rec_cls.fields.push(FieldData {
        name: sn_sym,
        ty: Ty::Static(StaticTy::Reference(str_cid)),
        modifiers: pub_static,
        initial_value: Some(synth_strs_shape),
        annotations: Vec::new(),
    });
    m.classes.push(synth_rec_cls);

    let main_sym = m.sym.intern("func_main_0");
    let mut f0 = FunctionData::new(unit_cid, main_sym, IrFunctionKind::Function);
    f0.modifiers = pub_static;
    let b0 = erek_ir::BlockId::new(0);
    m.blocks.push(Block::default());
    f0.blocks.push(b0);
    m.insts.push(Inst {
        op: Op::Return { value: None },
        result: None,
        block: b0,
        loc: None,
    });
    m.blocks[0].insts.push(InstId::new(0));
    m.functions.push(f0);

    assert!(verify_module(&m).is_ok());

    let rw_ref = rewrite_file(&m, &base_file, LowerOptions::default()).expect("rewrite_file");
    let rw_owned =
        rewrite_file_owned(&m, base_file, LowerOptions::default()).expect("rewrite_file_owned");
    let enc_ref = erek_abc_file::encode(&rw_ref).expect("encode rw_ref");
    let enc_owned = erek_abc_file::encode(&rw_owned).expect("encode rw_owned");
    assert_eq!(enc_ref, enc_owned);

    // 1. Standalone `_ESScopeNamesRecord` (`Type::U32`) preserved untouched!
    assert_eq!(
        rw_owned.classes[&scope_rec_sid].fields[0].initial_value,
        Some(FieldValue::LiteralArrayRef {
            index: LiteralArrayIdx(4),
            source_offset: Some(0x5500),
        })
    );

    let out_unit = &rw_owned.classes[&unit_sid];
    assert_eq!(out_unit.fields.len(), 8);

    // 2. Per-class `scopeNames` and `typeSummaryOffset` (`Type::U32`) preserved untouched!
    assert_eq!(
        out_unit.fields[0].initial_value,
        Some(FieldValue::LiteralArrayRef {
            index: LiteralArrayIdx(4),
            source_offset: Some(0x5500),
        })
    );
    assert_eq!(
        out_unit.fields[1].initial_value,
        Some(FieldValue::LiteralArrayRef {
            index: LiteralArrayIdx(5),
            source_offset: Some(0x6600),
        })
    );

    // 3. `untouched_dup` preserved BOTH duplicate `LiteralArrayIdx(1)` AND `source_offset: Some(0x2200)`!
    assert_eq!(
        out_unit.fields[2].initial_value,
        Some(FieldValue::LiteralArrayRef {
            index: LiteralArrayIdx(1),
            source_offset: Some(0x2200),
        })
    );

    // 4. `mutated_f64` materialized `[99.5, -12.25, 0.5]` with `source_offset: None`!
    let Some(FieldValue::LiteralArrayRef {
        index: mut_idx,
        source_offset: None,
    }) = out_unit.fields[3].initial_value
    else {
        panic!(
            "expected offsetless LiteralArrayRef on mutated_f64, got {:?}",
            out_unit.fields[3].initial_value
        );
    };
    assert_eq!(
        rw_owned.literal_arrays[mut_idx.index()].values,
        vec![LiteralValue::ArrayF64(vec![99.5, -12.25, 0.5])]
    );

    // 5. `populated_from_none` reused `base_index`'s min matching `LiteralArrayIdx(0)`!
    assert_eq!(
        out_unit.fields[4].initial_value,
        Some(FieldValue::LiteralArrayRef {
            index: LiteralArrayIdx(0),
            source_offset: None,
        })
    );

    // 6. `cleared_strs` (`[Lpanda/String;` with `fdata.initial_value = None`) cleared to `None`!
    assert_eq!(out_unit.fields[5].initial_value, None);

    // 6b. Overloaded `panda.String[] scopeNames = ["user_scope"]` preserved alongside `u32 scopeNames`!
    assert_eq!(out_unit.fields[6].field_type, Type::Reference(str_arr_sid));
    assert_eq!(
        out_unit.fields[6].initial_value,
        Some(FieldValue::LiteralArrayRef {
            index: LiteralArrayIdx(6),
            source_offset: Some(0x7700),
        })
    );

    // 7. Newly synthesized field `synth_2d` on existing class `LModuleUnit;` materialized `[[3.25], [6.5, 7.5]]`!
    let Some(FieldValue::LiteralArrayRef {
        index: synth_2d_idx,
        source_offset: None,
    }) = out_unit.fields[7].initial_value
    else {
        panic!("expected LiteralArrayRef on synth_2d");
    };
    assert_eq!(
        rw_owned.literal_arrays[synth_2d_idx.index()].values.len(),
        2
    );

    // 8. Newly synthesized class `LSynthRecord;` materialized BOTH `panda.String[] scopeNames = ["merged_a", "merged_b"]`
    //    AND `u32 scopeNames` (`ClassData::scope_names`) without colliding!
    let out_synth_rec_sid = rw_owned.strings.get("LSynthRecord;").unwrap();
    let out_synth_rec = &rw_owned.classes[&out_synth_rec_sid];
    assert_eq!(out_synth_rec.fields.len(), 2);
    assert_eq!(
        out_synth_rec.fields[0].field_type,
        Type::Reference(str_arr_sid)
    );
    let Some(FieldValue::LiteralArrayRef {
        index: synth_strs_idx,
        source_offset: None,
    }) = out_synth_rec.fields[0].initial_value
    else {
        panic!("expected LiteralArrayRef on LSynthRecord::scopeNames ([Lpanda/String;)");
    };
    let LiteralValue::ArrayString(merged_sids) =
        &rw_owned.literal_arrays[synth_strs_idx.index()].values[0]
    else {
        panic!("expected ArrayString on LSynthRecord::scopeNames ([Lpanda/String;)");
    };
    let merged_strs: Vec<&str> = merged_sids
        .iter()
        .map(|&s| rw_owned.strings.as_str(s).unwrap())
        .collect();
    assert_eq!(merged_strs, vec!["merged_a", "merged_b"]);
    assert_eq!(out_synth_rec.fields[1].field_type, Type::U32);
    assert_eq!(
        out_synth_rec.fields[1].initial_value,
        Some(FieldValue::LiteralArrayRef {
            index: LiteralArrayIdx(4),
            source_offset: None,
        })
    );

    // 9. Decode encoded bytes and verify round-trip integrity!
    let decoded = erek_abc_file::decode(&enc_owned).expect("decode rewritten record array fields");
    let dec_unit_sid = decoded.strings.get("LModuleUnit;").unwrap();
    let dec_unit = &decoded.classes[&dec_unit_sid];
    assert_eq!(dec_unit.fields[5].initial_value, None);
    let Some(FieldValue::LiteralArrayRef {
        index: dec_user_scope_idx,
        ..
    }) = dec_unit.fields[6].initial_value
    else {
        panic!("expected decoded LiteralArrayRef on overloaded panda.String[] scopeNames");
    };
    let LiteralValue::ArrayString(dec_user_sids) =
        &decoded.literal_arrays[dec_user_scope_idx.index()].values[0]
    else {
        panic!("expected ArrayString on overloaded panda.String[] scopeNames");
    };
    assert_eq!(dec_user_sids.len(), 1);
    assert_eq!(decoded.strings.as_str(dec_user_sids[0]), Some("user_scope"));
    let Some(FieldValue::LiteralArrayRef {
        index: dec_mut_idx, ..
    }) = dec_unit.fields[3].initial_value
    else {
        panic!("expected decoded LiteralArrayRef on mutated_f64");
    };
    assert_eq!(
        decoded.literal_arrays[dec_mut_idx.index()].values,
        vec![LiteralValue::ArrayF64(vec![99.5, -12.25, 0.5])]
    );
    let dec_synth_sid = decoded.strings.get("LSynthRecord;").unwrap();
    assert_eq!(decoded.classes[&dec_synth_sid].fields.len(), 2);
    assert!(matches!(
        decoded.classes[&dec_synth_sid].fields[0].initial_value,
        Some(FieldValue::LiteralArrayRef { .. })
    ));
    assert!(matches!(
        decoded.classes[&dec_synth_sid].fields[1].initial_value,
        Some(FieldValue::LiteralArrayRef { .. })
    ));
}

/// Out-of-bounds `ConstId`s and untraceable/invalid literal-array shapes in
/// `FieldData::initial_value` fail loudly with `LowerError::UntraceableEntity`
/// (`EntityKind::LiteralarrayId`) in both `lower_module` and `rewrite_file_owned`
/// (`#120`).
#[test]
fn invalid_or_out_of_bounds_field_literal_array_initializers_error_loudly() {
    let mk_seed = || {
        let mut m = Module::new();
        let u1_sym = m.sym.intern("[Z");
        let pstr_sym = m.sym.intern("Lpanda/String;");
        m.classes.push(ClassData::new(u1_sym, u1_sym));
        m.classes.push(ClassData::new(pstr_sym, pstr_sym));

        let rec_sym = m.sym.intern("LBadRec;");
        let f_sym = m.sym.intern("arr");
        let f_i32_sym = m.sym.intern("scalar_i32");
        let f_str_sym = m.sym.intern("scalar_str");
        let c_true = m.consts.intern(Const::Bool(true));
        let ok_ta = m.consts.push(Const::TypedArrayLiteral {
            tag: TypedArrayTag::U1,
            items: vec![c_true],
        });
        let mut rec = ClassData::new(rec_sym, rec_sym);
        rec.modifiers = Modifiers::PUBLIC;
        rec.fields.extend([
            FieldData {
                name: f_sym,
                ty: Ty::Static(StaticTy::Reference(ClassId::new(0))),
                modifiers: Modifiers::PUBLIC | Modifiers::STATIC,
                initial_value: Some(ok_ta),
                annotations: Vec::new(),
            },
            FieldData {
                name: f_i32_sym,
                ty: Ty::Static(StaticTy::I32),
                modifiers: Modifiers::PUBLIC | Modifiers::STATIC,
                initial_value: None,
                annotations: Vec::new(),
            },
            FieldData {
                name: f_str_sym,
                ty: Ty::Static(StaticTy::Reference(ClassId::new(1))),
                modifiers: Modifiers::PUBLIC | Modifiers::STATIC,
                initial_value: None,
                annotations: Vec::new(),
            },
        ]);
        m.classes.push(rec);
        m
    };

    let seed = mk_seed();
    let base_file = lower_module(&seed, Version::new(12, 0, 6, 0)).expect("seed valid base_file");

    // 1. Out-of-bounds `ConstId(999)` on existing field:
    {
        let mut m = mk_seed();
        m.classes[2].fields[0].initial_value = Some(ConstId::new(999));
        assert!(matches!(
            lower_module(&m, Version::new(12, 0, 6, 0)),
            Err(LowerError::UntraceableEntity {
                func,
                kind: EntityKind::LiteralarrayId,
                raw: 999,
            }) if func == FuncId::new(0)
        ));
        assert!(matches!(
            rewrite_file(&m, &base_file, LowerOptions::default()),
            Err(LowerError::UntraceableEntity {
                func,
                kind: EntityKind::LiteralarrayId,
                raw: 999,
            }) if func == FuncId::new(0)
        ));
    }

    // 2. Untraceable `TypedArrayLiteral` (`U1` containing a `String` constant) on synthesized field:
    {
        let mut m = mk_seed();
        let bad_str = m.sym.intern("not_a_bool");
        let c_str = m.consts.intern(Const::String(bad_str));
        let bad_ta = m.consts.push(Const::TypedArrayLiteral {
            tag: TypedArrayTag::U1,
            items: vec![c_str],
        });
        let synth_f = m.sym.intern("synth_bad");
        m.classes[2].fields.push(FieldData {
            name: synth_f,
            ty: Ty::Static(StaticTy::Reference(ClassId::new(0))),
            modifiers: Modifiers::PUBLIC | Modifiers::STATIC,
            initial_value: Some(bad_ta),
            annotations: Vec::new(),
        });
        assert!(matches!(
            lower_module(&m, Version::new(12, 0, 6, 0)),
            Err(LowerError::UntraceableEntity {
                func,
                kind: EntityKind::LiteralarrayId,
                raw,
            }) if func == FuncId::new(0) && raw == bad_ta.0
        ));
        assert!(matches!(
            rewrite_file(&m, &base_file, LowerOptions::default()),
            Err(LowerError::UntraceableEntity {
                func,
                kind: EntityKind::LiteralarrayId,
                raw,
            }) if func == FuncId::new(0) && raw == bad_ta.0
        ));
    }

    // 3. Non-literal-array `Const` (`Const::Null`) on `[Z` array-ranked field:
    {
        let mut m = mk_seed();
        let c_null = m.consts.intern(Const::Null);
        m.classes[2].fields[0].initial_value = Some(c_null);
        assert!(matches!(
            lower_module(&m, Version::new(12, 0, 6, 0)),
            Err(LowerError::UntraceableEntity {
                func,
                kind: EntityKind::LiteralarrayId,
                raw,
            }) if func == FuncId::new(0) && raw == c_null.0
        ));
        assert!(matches!(
            rewrite_file(&m, &base_file, LowerOptions::default()),
            Err(LowerError::UntraceableEntity {
                func,
                kind: EntityKind::LiteralarrayId,
                raw,
            }) if func == FuncId::new(0) && raw == c_null.0
        ));
    }

    // 4. Literal-array `Const` on non-array fields (`Ty::Static(StaticTy::I32)` and
    //    non-`[` `Lpanda/String;` reference), both existing and synthesized:
    for (is_synth, non_array_ty) in [
        (false, Ty::Static(StaticTy::I32)),
        (false, Ty::Static(StaticTy::Reference(ClassId::new(1)))),
        (true, Ty::Static(StaticTy::I32)),
        (true, Ty::Static(StaticTy::Reference(ClassId::new(1)))),
    ] {
        let mut m = mk_seed();
        let c_one = m.consts.intern(Const::Int32(1));
        let arr_cid = m.consts.push_array(vec![c_one]);
        if is_synth {
            let synth_name = m.sym.intern("synth_non_array");
            m.classes[2].fields.push(FieldData {
                name: synth_name,
                ty: non_array_ty,
                modifiers: Modifiers::PUBLIC | Modifiers::STATIC,
                initial_value: Some(arr_cid),
                annotations: Vec::new(),
            });
        } else if non_array_ty == Ty::Static(StaticTy::I32) {
            m.classes[2].fields[1].initial_value = Some(arr_cid);
        } else {
            m.classes[2].fields[2].initial_value = Some(arr_cid);
        }
        assert!(matches!(
            lower_module(&m, Version::new(12, 0, 6, 0)),
            Err(LowerError::UntraceableEntity {
                func,
                kind: EntityKind::LiteralarrayId,
                raw,
            }) if func == FuncId::new(0) && raw == arr_cid.0
        ));
        assert!(matches!(
            rewrite_file(&m, &base_file, LowerOptions::default()),
            Err(LowerError::UntraceableEntity {
                func,
                kind: EntityKind::LiteralarrayId,
                raw,
            }) if func == FuncId::new(0) && raw == arr_cid.0
        ));
    }
}
