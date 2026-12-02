//! Focused unit tests for the v0.2 lift (synthetic Builder-made files,
//! plus one struct-literal model test). Every test also runs the v0.2
//! verifier on the lifted module — zero errors required.

use erek_abc_file::{
    AccessFlags, Builder, CatchBlockDef, FieldValue, ModuleRecordDef, SourceLang, Type, decode,
};
use erek_abc_isa::{Bytecode, EntityId, Imm, Reg, encode as encode_bytecodes};
use erek_abc_lift::{LiftError, SuperKeyForm, lift_file, super_key};
use erek_ir::{
    self, AnnValue, Const, EdgeKind, ExportDecl, FunctionKind as IrFunctionKind, ImportDecl, Op,
    ValueDef,
};

/// Builder helper: run `setup`, finalize, decode.
fn build(setup: impl FnOnce(&mut Builder)) -> erek_abc_file::File {
    let mut b = Builder::new();
    setup(&mut b);
    decode(&b.finalize().expect("finalize")).expect("decode")
}

/// Placeholder entity id wired later via `relocate_code_id`.
const PLACEHOLDER: EntityId = EntityId(u16::MAX as u32);

/// The lifted module must verify with ZERO errors.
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

// ─── 1. Parameter seeding from the code-header num_args (B5) ────────

#[test]
fn params_seeded_from_code_header_num_args() {
    // 12.x identity: proto carries no shorty (#A7), but the code header
    // declares num_args = 1. Body: lda v1 (arg0); return.
    let file = build(|b| {
        b.set_api(12, "");
        let cls = b.add_global_class();
        let proto = b.create_proto(Type::Void, &[]);
        let (code, _) = encode_bytecodes(&[Bytecode::Lda(Reg(1)), Bytecode::Return]).unwrap();
        b.class_add_method(cls, "identity", proto, AccessFlags::STATIC, &code, 1, 1);
    });

    let m = lift_file(&file).expect("lift");
    verify_clean(&m);
    let f = &m.functions[0];
    assert_eq!(f.params.len(), 1, "param from the code header, not proto");
    assert_eq!(m.values[f.params[0].index()].def, ValueDef::Param(0));
    // #A7: no shorty on 12.x → no signature.
    assert!(f.sig.is_none());
    // The entry block ends in Return{value: params[0]}.
    let entry = f.blocks[0];
    let insts = &m.blocks[entry.index()].insts;
    let ret = m.insts[insts.last().unwrap().index()].clone();
    match ret.op {
        Op::Return { value: Some(v) } => assert_eq!(v, f.params[0]),
        other => panic!("expected Return of the param, got {other:?}"),
    }
}

// ─── 2. Handler seeding (N13) + exceptional edges ───────────────────

#[test]
fn handler_gets_exception_param_and_exceptional_edges() {
    // [0] callarg0 0    ┐ try (may_throw)
    // [1] return        ┘
    // [2] sta v0        ┐ handler: acc (the exception) → v0
    // [3] lda v0        │
    // [4] return        ┘
    let file = build(|b| {
        b.set_api(12, "");
        let cls = b.add_global_class();
        let proto = b.create_proto(Type::Void, &[]);
        let (insns, offsets) = encode_bytecodes(&[
            Bytecode::Callarg0(Imm(0)),
            Bytecode::Return,
            Bytecode::Sta(Reg(0)),
            Bytecode::Lda(Reg(0)),
            Bytecode::Return,
        ])
        .unwrap();
        let code = b.create_code(&insns, 1, 0);
        b.code_add_try_block(
            code,
            offsets[0],
            offsets[2] - offsets[0],
            &[CatchBlockDef {
                type_class: None,
                handler_pc: offsets[2],
                code_size: insns.len() as u32 - offsets[2],
            }],
        );
        let m = b.class_add_method(cls, "f", proto, AccessFlags::STATIC, &[], 0, 0);
        b.method_set_code(m, code);
    });

    let m = lift_file(&file).expect("lift");
    verify_clean(&m);
    let f = &m.functions[0];
    assert_eq!(f.try_regions.len(), 1);
    let region = &f.try_regions[0];
    assert_eq!(region.catches.len(), 1);
    let catch = &region.catches[0];
    // The exception value is defined by the dispatch at the handler.
    assert_eq!(
        m.values[catch.exception.index()].def,
        ValueDef::ExceptionParam(catch.handler)
    );
    // Every protected block is an Exceptional predecessor of the
    // handler (MissingExceptionalPred rule).
    let handler = &m.blocks[catch.handler.index()];
    for &p in &region.protected {
        assert!(
            handler.preds.contains(&erek_ir::Edge {
                from: p,
                kind: EdgeKind::Exceptional,
            }),
            "missing exceptional pred {p:?}"
        );
    }
    // The handler's sta/lda/return chain carries the exception value:
    // the handler's Return uses it (through the v0 alias).
    let handler_insts = &m.blocks[catch.handler.index()].insts;
    let ret = m.insts[handler_insts.last().unwrap().index()].clone();
    match ret.op {
        Op::Return { value: Some(v) } => assert_eq!(v, catch.exception),
        other => panic!("expected Return of the exception, got {other:?}"),
    }
}

// ─── 3. Literal arrays → ConstPool (nested + method ref) ────────────

#[test]
fn literal_array_nested_and_method_ref() {
    let file = build(|b| {
        b.set_api(12, "");
        let cls = b.add_global_class();
        let proto = b.create_proto(Type::Void, &[]);
        let (ret, _) = encode_bytecodes(&[Bytecode::Returnundefined]).unwrap();
        let target = b.class_add_method(cls, "target", proto, AccessFlags::STATIC, &ret, 0, 0);

        let inner = b.add_literal_array("inner");
        let x = b.add_string("x");
        b.literal_array_add_string(inner, x);
        let outer = b.add_literal_array("outer");
        b.literal_array_add_integer(outer, 7);
        b.literal_array_add_literalarray(outer, inner);
        b.literal_array_add_method(outer, target);

        let (code, offsets) = encode_bytecodes(&[
            Bytecode::Createarraywithbuffer(Imm(1), PLACEHOLDER),
            Bytecode::Returnundefined,
        ])
        .unwrap();
        let owner = b.class_add_method(cls, "main", proto, AccessFlags::STATIC, &code, 0, 0);
        b.relocate_code_id(
            owner,
            offsets[0],
            0,
            erek_abc_file::CodeEntity::LiteralArray(outer),
        )
        .unwrap();
        b.deduplicate();
    });

    let mut m = lift_file(&file).expect("lift");
    verify_clean(&m);
    // Find the AllocArray (N59: createarraywithbuffer carries the
    // ARRAY tag) and inspect its shape constant.
    let alloc = m
        .insts
        .iter()
        .find(|i| matches!(i.op, Op::AllocArray { shape: Some(_) }))
        .expect("AllocArray emitted");
    let Op::AllocArray { shape: Some(shape) } = alloc.op else {
        unreachable!()
    };
    // Method order in the decoded class is the Builder's layout order,
    // not necessarily creation order — resolve by name.
    let target_fid = erek_ir::FuncId::new(
        m.functions
            .iter()
            .position(|f| resolve(&m, f.name) == "target")
            .expect("target function") as u32,
    );
    let x_sym = m.sym.intern("x");
    let c_seven = m.consts.intern(Const::Int32(7));
    let c_x = m.consts.intern(Const::String(x_sym));
    let c_nested = m.consts.intern(Const::ArrayLiteral(vec![c_x]));
    let c_target = m.consts.intern(Const::method_ref(target_fid));
    let expected = Const::ArrayLiteral(vec![c_seven, c_nested, c_target]);
    assert_eq!(m.consts.get(shape), Some(&expected));
    // The MethodRef points at the function named "target".
    let target_name = resolve(&m, m.functions[target_fid.index()].name);
    assert_eq!(target_name, "target");
}

// ─── 4. Module records → imports/exports/module_requests ────────────

#[test]
fn module_record_becomes_declarations() {
    let file = build(|b| {
        b.set_api(12, "beta1");
        // _ESModuleRecord with one request + two records.
        let rec_cls = b.add_class("L_ESModuleRecord;");
        let field = b.class_add_field(rec_cls, "test.js", Type::U32, AccessFlags::PUBLIC);
        let dep = b.add_string("dep1");
        let module_la = b.add_literal_array("module");
        let records = vec![
            ModuleRecordDef::RegularImport {
                local_name: b.add_string("local1"),
                import_name: b.add_string("imp1"),
                module_request_idx: 0,
            },
            ModuleRecordDef::StarExport {
                module_request_idx: 0,
            },
        ];
        b.literal_array_add_module_data(module_la, &[dep], &records)
            .expect("stage module data");
        b.field_set_value_literalarray(field, module_la)
            .expect("wire module field");

        // NOTE: no phase blob here — the Builder path for
        // `literal_array_add_module_request_phase` has no working
        // precedent and corrupts the module blob's string offsets when
        // combined (suspected bridge staging-order issue, reported —
        // erek-abc-file is read-only for this worker). The lazy-flag
        // conversion is covered by a struct-literal model test below.

        // Minimal global class so the file is well-formed.
        let global = b.add_global_class();
        let proto = b.create_proto(Type::Void, &[]);
        let (code, _) = encode_bytecodes(&[Bytecode::Returnundefined]).unwrap();
        b.class_add_method(global, "main", proto, AccessFlags::STATIC, &code, 0, 0);
    });

    let m = lift_file(&file).expect("lift");
    verify_clean(&m);

    // Imports.
    assert_eq!(m.imports.len(), 1);
    let ImportDecl::Regular {
        local_name,
        import_name,
        module_request,
    } = &m.imports[0]
    else {
        panic!("expected regular import: {:?}", m.imports);
    };
    assert_eq!(resolve(&m, *local_name), "local1");
    assert_eq!(resolve(&m, *import_name), "imp1");
    assert_eq!(resolve(&m, *module_request), "dep1");

    // Exports.
    assert_eq!(m.exports.len(), 1);
    let ExportDecl::Star { module_request } = &m.exports[0] else {
        panic!("expected star export: {:?}", m.exports);
    };
    assert_eq!(resolve(&m, *module_request), "dep1");

    // Module requests (no phase blob → eager, documented pairing).
    assert_eq!(m.module_requests.len(), 1);
    assert_eq!(resolve(&m, m.module_requests[0].specifier), "dep1");
    assert!(!m.module_requests[0].lazy);
}

/// N7 lazy flags: a `moduleRequestPhaseIdx` blob pairs with the module
/// record's request list positionally (struct-literal model — the
/// Builder's phase-blob path is under suspicion, see above).
#[test]
fn module_request_phase_flags_become_lazy_requests() {
    use erek_abc_file::{FileType, ModuleData, ModuleRecord, ModuleRequestPhase, Version};

    let mut strings = erek_abc_file::StringPool::default();
    let rec_desc = strings.get_or_intern("L_ESModuleRecord;");
    let field_name = strings.get_or_intern("test.js");
    let phase_name = strings.get_or_intern("moduleRequestPhaseIdx");
    let dep = strings.get_or_intern("dep1");
    let lazy_dep = strings.get_or_intern("lazy2");
    let local = strings.get_or_intern("local1");
    let imp = strings.get_or_intern("imp1");
    let class = erek_abc_file::Class {
        descriptor: rec_desc,
        name: rec_desc,
        access_flags: AccessFlags::PUBLIC,
        source_lang: SourceLang::EcmaScript,
        source_file: None,
        is_external: false,
        super_class: None,
        interfaces: Vec::new(),
        methods: Vec::new(),
        fields: vec![
            erek_abc_file::Field {
                name: field_name,
                offset: 0,
                field_type: Type::U32,
                access_flags: AccessFlags::PUBLIC,
                is_external: false,
                initial_value: Some(FieldValue::ModuleData(ModuleData {
                    source_offset: 0,
                    requests: vec![dep, lazy_dep],
                    records: vec![ModuleRecord::RegularImport {
                        local_name: local,
                        import_name: imp,
                        module_request_idx: 1,
                    }],
                })),
                annotations: Default::default(),
            },
            erek_abc_file::Field {
                name: phase_name,
                offset: 0,
                field_type: Type::U32,
                access_flags: AccessFlags::PUBLIC,
                is_external: false,
                initial_value: Some(FieldValue::ModuleRequestPhase(ModuleRequestPhase {
                    source_offset: 0,
                    flags: vec![0, 7],
                })),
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
        classes: [(rec_desc, class)].into_iter().collect(),
        literal_arrays: vec![],
        literal_array_header_offsets: Vec::new(),
    };

    let m = lift_file(&file).expect("lift");
    verify_clean(&m);
    let laziness: Vec<(&str, bool)> = m
        .module_requests
        .iter()
        .map(|r| (resolve(&m, r.specifier), r.lazy))
        .collect();
    assert_eq!(laziness, [("dep1", false), ("lazy2", true)]);
    // The record's module_request_idx resolves to the second request.
    let ImportDecl::Regular { module_request, .. } = &m.imports[0] else {
        panic!("expected regular import");
    };
    assert_eq!(resolve(&m, *module_request), "lazy2");
}

/// `_ESScopeNamesRecord` fields attach to DebugData.scope_names of the
/// function whose debug source file matches the field name.
#[test]
fn scope_names_record_attaches_by_source_file() {
    let file = build(|b| {
        b.set_api(12, "beta1");
        let scope_cls = b.add_class("L_ESScopeNamesRecord;");
        let scope_field = b.class_add_field(scope_cls, "test.js", Type::U32, AccessFlags::PUBLIC);
        let scope_la = b.add_literal_array("scope");
        let box_name = b.add_string("Box");
        b.literal_array_add_string(scope_la, box_name);
        b.field_set_value_literalarray(scope_field, scope_la)
            .expect("wire scope field");

        let global = b.add_global_class();
        let proto = b.create_proto(Type::Void, &[]);
        let (code, _) = encode_bytecodes(&[Bytecode::Returnundefined]).unwrap();
        let m = b.class_add_method(global, "main", proto, AccessFlags::STATIC, &code, 0, 0);
        let lnp = b.create_lnp();
        let debug = b.create_debug_info(lnp, 1);
        let src = b.add_string("test.js");
        b.lnp_emit_set_file(lnp, debug, src);
        b.lnp_emit_end(lnp);
        b.method_set_debug_info(m, debug);
    });

    let mut m = lift_file(&file).expect("lift");
    verify_clean(&m);
    let main_fn = m
        .functions
        .iter()
        .find(|f| resolve(&m, f.name) == "main")
        .expect("main function");
    let debug = main_fn.debug.as_ref().expect("debug data");
    let scope_const = debug.scope_names.expect("scope names attached");
    let box_sym = m.sym.intern("Box");
    let box_cid = m.consts.intern(Const::String(box_sym));
    assert_eq!(
        m.consts.get(scope_const),
        Some(&Const::ArrayLiteral(vec![box_cid]))
    );
}

// ─── 5. Annotation merge order (struct-literal model) ───────────────

#[test]
fn annotation_buckets_merge_in_documented_order() {
    use erek_abc_file::{AnnotationValue, FileType, Version};

    let mut strings = erek_abc_file::StringPool::default();
    let desc = strings.get_or_intern("Lglobal;");
    let ann_desc = |strings: &mut erek_abc_file::StringPool, i: u32| {
        strings.get_or_intern(format!("LAnn{i};"))
    };
    let level = |strings: &mut erek_abc_file::StringPool| strings.get_or_intern("level");
    let mk_ann = |strings: &mut erek_abc_file::StringPool, i: u32| erek_abc_file::Annotation {
        class_descriptor: ann_desc(strings, i),
        elements: vec![erek_abc_file::AnnotationElem {
            name: level(strings),
            value: AnnotationValue::U32(i),
        }],
    };
    let annotations = erek_abc_file::Annotations {
        compile_time: vec![mk_ann(&mut strings, 1)],
        runtime: vec![mk_ann(&mut strings, 2)],
        compile_time_type: vec![mk_ann(&mut strings, 3)],
        runtime_type: vec![mk_ann(&mut strings, 4)],
    };
    let class = erek_abc_file::Class {
        descriptor: desc,
        name: desc,
        access_flags: AccessFlags::PUBLIC,
        source_lang: SourceLang::EcmaScript,
        source_file: None,
        is_external: false,
        super_class: None,
        interfaces: Vec::new(),
        methods: Vec::new(),
        fields: Vec::new(),
        annotations,
    };
    let file = erek_abc_file::File {
        version: Version::new(12, 0, 6, 0),
        checksum: 0,
        size: 0,
        file_type: FileType::Dynamic,
        strings,
        classes: [(desc, class)].into_iter().collect(),
        literal_arrays: vec![],
        literal_array_header_offsets: Vec::new(),
    };

    let m = lift_file(&file).expect("lift");
    verify_clean(&m);
    let anns = &m.classes[0].annotations;
    assert_eq!(anns.len(), 4, "four buckets fold into one list");
    // Merge order: compile_time, runtime, compile_time_type,
    // runtime_type (values 1, 2, 3, 4).
    for (i, ann) in anns.iter().enumerate() {
        let desc = resolve(&m, m.classes[ann.class.index()].descriptor);
        assert_eq!(desc, format!("LAnn{};", i + 1));
        let AnnValue::Const(c) = ann.elements[0].1 else {
            panic!("expected const element: {:?}", ann.elements[0]);
        };
        assert_eq!(
            m.consts.get(c),
            Some(&Const::number((i + 1) as f64)),
            "merge order position {i}"
        );
    }
}

// ─── 6. Debug: LNP → DebugData ──────────────────────────────────────

#[test]
fn debug_locals_lines_and_params() {
    let file = build(|b| {
        b.set_api(12, "beta1");
        let cls = b.add_global_class();
        b.class_set_source_lang(cls, SourceLang::EcmaScript);
        let proto = b.create_proto(Type::Tagged, &[]);
        let (code, _) = encode_bytecodes(&[
            Bytecode::Ldtrue,  // 0
            Bytecode::Ldfalse, // 1
            Bytecode::Return,  // 2
        ])
        .unwrap();
        let m = b.class_add_method(cls, "f", proto, AccessFlags::PUBLIC, &code, 2, 0);

        let lnp = b.create_lnp();
        let debug = b.create_debug_info(lnp, 10);
        let src = b.add_string("main.js");
        b.lnp_emit_set_file(lnp, debug, src);
        let src_code = b.add_string("function f() {}");
        b.lnp_emit_set_source_code(lnp, debug, src_code);
        let p1 = b.add_string("param1");
        b.debug_add_param(debug, p1);
        let p2 = b.add_string("param2");
        b.debug_add_param(debug, p2);
        b.lnp_emit_advance_pc(lnp, debug, 1);
        b.lnp_emit_advance_line(lnp, debug, 2);
        b.lnp_emit_column(lnp, debug, 0, 3);
        let vname = b.add_string("local_var");
        let vtype = b.add_string("i32");
        b.lnp_emit_start_local(lnp, debug, 1, vname, vtype);
        b.lnp_emit_advance_pc(lnp, debug, 1);
        b.lnp_emit_end_local(lnp, 1);
        b.lnp_emit_end(lnp);
        b.method_set_debug_info(m, debug);
    });

    let m = lift_file(&file).expect("lift");
    verify_clean(&m);
    let f = &m.functions[0];
    let debug = f.debug.as_ref().expect("debug data");
    assert_eq!(resolve(&m, debug.source_file.unwrap()), "main.js");
    assert_eq!(debug.source_code.as_deref(), Some("function f() {}"));
    let names: Vec<&str> = debug.param_names.iter().map(|&s| resolve(&m, s)).collect();
    assert_eq!(names, ["param1", "param2"]);

    // Line table keyed by the LIFTED InstIds; the running-line
    // semantics cover pcs between change entries.
    assert!(!debug.line_table.is_empty());
    let entry = f.blocks[0];
    let block_insts = &m.blocks[entry.index()].insts;
    for e in &debug.line_table {
        assert!(
            block_insts.contains(&e.inst),
            "line entry keys on a lifted inst"
        );
    }
    // The vendored extractor emits the initial row (pc 0 → line 10);
    // the lift's running-line semantics then cover EVERY pc — all
    // emitted insts carry a location (T8), none fabricated.
    let first = m.insts[block_insts[0].index()].clone();
    assert_eq!(first.loc.map(|l| l.line), Some(10));
    for &iid in block_insts {
        assert!(
            m.insts[iid.index()].loc.is_some(),
            "running line must cover {iid}"
        );
    }

    // The local has a name, a parsed type, and a scope over lifted
    // instructions (#5 extents: pc 1..2 → the covering insts).
    assert_eq!(debug.local_names.len(), 1);
    let lv = &debug.local_names[0];
    assert_eq!(resolve(&m, lv.name), "local_var");
    assert_eq!(lv.ty, Some(erek_ir::Ty::Static(erek_ir::StaticTy::I32)));
    let scope = lv.scope.expect("scope extents mapped");
    assert!(block_insts.contains(&scope.start));
    assert!(block_insts.contains(&scope.end));
}

// ─── 7. Deprecated opcodes fold to modern ops ───────────────────────

#[test]
fn deprecated_opcodes_fold_to_modern() {
    // [0] deprecated.tonumber v0   (v0 never written → frame-initial)
    // [1] sta v1
    // [2] deprecated.delobjprop v1 v0
    // [3] return
    let file = build(|b| {
        b.set_api(9, "");
        let cls = b.add_global_class();
        let proto = b.create_proto(Type::Tagged, &[]);
        let (code, _) = encode_bytecodes(&[
            Bytecode::DeprecatedTonumber(Reg(0)),
            Bytecode::Sta(Reg(1)),
            Bytecode::DeprecatedDelobjprop(Reg(1), Reg(0)),
            Bytecode::Return,
        ])
        .unwrap();
        b.class_add_method(cls, "f", proto, AccessFlags::STATIC, &code, 2, 0);
    });

    let m = lift_file(&file).expect("lift");
    verify_clean(&m);
    let entry = m.functions[0].blocks[0];
    let ops: Vec<&Op> = m.blocks[entry.index()]
        .insts
        .iter()
        .map(|&iid| &m.insts[iid.index()].op)
        .collect();
    // deprecated.tonumber → UnaryOp{ToNumber} over the frame-initial
    // UNDEFINED constant (v0 was never written — P3-T7).
    let Some(Op::UnaryOp {
        op: erek_ir::UnOp::ToNumber,
        operand,
    }) = ops.first()
    else {
        panic!("expected UnaryOp::ToNumber first, got {ops:?}");
    };
    let ValueDef::Const(c) = m.values[operand.index()].def else {
        panic!(
            "frame-initial value must be a Const: {:?}",
            m.values[operand.index()]
        );
    };
    assert_eq!(m.consts.get(c), Some(&Const::Undefined));
    // deprecated.delobjprop → DeleteProp.
    assert!(
        ops.iter().any(|op| matches!(op, Op::DeleteProp { .. })),
        "DeleteProp expected: {ops:?}"
    );
}

// ─── 8. Super-by-index is a hard error ──────────────────────────────

#[test]
fn super_by_index_is_a_hard_error() {
    // The ISA has name/dynamic super forms only; a constant-index super
    // key can never come from real bytecode, and no semantics may be
    // invented for it.
    assert!(matches!(
        super_key(SuperKeyForm::Index(3)),
        Err(LiftError::UnsupportedSuperByIndex)
    ));
    let m = erek_ir::Module::new();
    let _ = m;
    let name = erek_ir::Sym::new(0);
    assert!(super_key(SuperKeyForm::Name(name)).is_ok());
    assert!(super_key(SuperKeyForm::Dynamic(erek_ir::ValueId::new(0))).is_ok());
}

// ─── Function kind mapping smoke ────────────────────────────────────

#[test]
fn function_kind_maps_generator_and_async() {
    let file = build(|b| {
        b.set_api(12, "");
        let cls = b.add_global_class();
        let proto = b.create_proto(Type::Void, &[]);
        let (code, _) = encode_bytecodes(&[Bytecode::Returnundefined]).unwrap();
        let g = b.class_add_method(cls, "gen", proto, AccessFlags::STATIC, &code, 0, 0);
        b.method_set_function_kind(g, erek_abc_file::FunctionKind::GeneratorFunction);
        let a = b.class_add_method(cls, "fut", proto, AccessFlags::STATIC, &code, 0, 0);
        b.method_set_function_kind(a, erek_abc_file::FunctionKind::AsyncFunction);
        // The CONSTRUCTOR access flag selects FunctionKind::Constructor
        // when present; the Builder path does not round-trip that flag
        // (probe-verified), so it is not exercised here.
    });
    let m = lift_file(&file).expect("lift");
    verify_clean(&m);
    let kind_of = |name: &str| {
        m.functions
            .iter()
            .find(|f| resolve(&m, f.name) == name)
            .map(|f| f.kind)
            .expect("function")
    };
    assert_eq!(kind_of("gen"), IrFunctionKind::Generator);
    assert_eq!(kind_of("fut"), IrFunctionKind::Async);
}

/// The `_ESModuleRecord` field surfaces as FieldValue::ModuleData on
/// the file model (sanity that the test wiring works as intended).
#[test]
fn module_field_wiring_is_as_expected() {
    let file = build(|b| {
        b.set_api(12, "beta1");
        let rec_cls = b.add_class("L_ESModuleRecord;");
        let field = b.class_add_field(rec_cls, "test.js", Type::U32, AccessFlags::PUBLIC);
        let dep = b.add_string("dep1");
        let module_la = b.add_literal_array("module");
        b.literal_array_add_module_data(module_la, &[dep], &[])
            .expect("stage module data");
        b.field_set_value_literalarray(field, module_la)
            .expect("wire module field");
        let global = b.add_global_class();
        let proto = b.create_proto(Type::Void, &[]);
        let (code, _) = encode_bytecodes(&[Bytecode::Returnundefined]).unwrap();
        b.class_add_method(global, "main", proto, AccessFlags::STATIC, &code, 0, 0);
    });
    let rec = file
        .class_by_str("L_ESModuleRecord;")
        .expect("record class");
    assert!(matches!(
        rec.fields[0].initial_value,
        Some(FieldValue::ModuleData(_))
    ));
}

// ─── N65: delobjprop operand roles (vendor: object=v0, key=acc) ─────

#[test]
fn delobjprop_operand_roles() {
    // [0] ldai 42   (acc := 42 — the KEY)
    // [1] delobjprop v1   (v1 = frame-initial — the OBJECT)
    // [2] return
    let file = build(|b| {
        b.set_api(12, "");
        let cls = b.add_global_class();
        let proto = b.create_proto(Type::Tagged, &[]);
        let (code, _) = encode_bytecodes(&[
            Bytecode::Ldai(Imm(42)),
            Bytecode::Delobjprop(Reg(1)),
            Bytecode::Return,
        ])
        .unwrap();
        b.class_add_method(cls, "f", proto, AccessFlags::STATIC, &code, 2, 0);
    });

    let m = lift_file(&file).expect("lift");
    verify_clean(&m);
    let entry = m.functions[0].blocks[0];
    let ops: Vec<&Op> = m.blocks[entry.index()]
        .insts
        .iter()
        .map(|&iid| &m.insts[iid.index()].op)
        .collect();
    let del = ops
        .iter()
        .find_map(|op| match op {
            Op::DeleteProp { object, key } => Some((*object, *key)),
            _ => None,
        })
        .expect("DeleteProp present");
    // N65: the OBJECT is the register operand (v1 — a frame-initial
    // param/undefined), the KEY is the acc (the ldai 42 constant).
    let key_const = match &m.values[del.1.index()].def {
        ValueDef::Inst(iid) => match &m.insts[iid.index()].op {
            Op::LoadConst(c) => *c,
            other => panic!("key should be the ldai constant, got {other:?}"),
        },
        other => panic!("key should be the ldai instruction, got {other:?}"),
    };
    assert_eq!(m.consts.get(key_const), Some(&Const::number(42.0)));
    // The object is NOT the constant (it is v1's frame-initial value).
    assert!(
        !matches!(&m.values[del.0.index()].def, ValueDef::Inst(iid) if matches!(m.insts[iid.index()].op, Op::LoadConst(_))),
        "object must come from the register, not the acc constant"
    );
}

// ─── `--merge-abc` per-record EsModule, phase pairing & scopeNames ──

#[test]
fn merge_abc_records_pair_phase_and_scope_names_per_class() {
    use erek_abc_file::ModuleRecordDef;

    let file = build(|b| {
        b.set_api(12, "beta1");

        // La;: moduleRecordIdx (1 request, NO phase field) + scopeNames + debug method
        let cls_a = b.add_class("La;");
        b.class_set_source_lang(cls_a, SourceLang::EcmaScript);
        let mod_a = b.class_add_field(
            cls_a,
            erek_abc_file::MODULE_RECORD_IDX_FIELD,
            Type::U32,
            AccessFlags::PUBLIC,
        );
        let scope_a = b.class_add_field(
            cls_a,
            erek_abc_file::SCOPE_NAMES_FIELD,
            Type::U32,
            AccessFlags::PUBLIC,
        );
        let dep_b = b.add_string("./b");
        let mod_a_la = b.add_literal_array("La_mod");
        let recs_a = [ModuleRecordDef::RegularImport {
            local_name: b.add_string("x"),
            import_name: b.add_string("x"),
            module_request_idx: 0,
        }];
        b.literal_array_add_module_data(mod_a_la, &[dep_b], &recs_a)
            .expect("La module data");
        b.field_set_value_literalarray(mod_a, mod_a_la)
            .expect("wire La moduleRecordIdx");
        let scope_a_la = b.add_literal_array("La_scope");
        let s_alpha = b.add_string("alpha");
        b.literal_array_add_string(scope_a_la, s_alpha);
        b.field_set_value_literalarray(scope_a, scope_a_la)
            .expect("wire La scopeNames");
        let proto = b.create_proto(Type::Tagged, &[]);
        let (code, _) = encode_bytecodes(&[Bytecode::Returnundefined]).unwrap();
        let ma = b.class_add_method(
            cls_a,
            "func_main_0",
            proto,
            AccessFlags::STATIC,
            &code,
            0,
            0,
        );
        let lnp = b.create_lnp();
        let dbg = b.create_debug_info(lnp, 1);
        let src_a = b.add_string("a.ts");
        b.lnp_emit_set_file(lnp, dbg, src_a);
        b.lnp_emit_end(lnp);
        b.method_set_debug_info(ma, dbg);

        // Lb;: moduleRecordIdx (2 requests) + moduleRequestPhaseIdx ([0, 1]) + scopeNames (debug-less method)
        let cls_b = b.add_class("Lb;");
        b.class_set_source_lang(cls_b, SourceLang::EcmaScript);
        let mod_b = b.class_add_field(
            cls_b,
            erek_abc_file::MODULE_RECORD_IDX_FIELD,
            Type::U32,
            AccessFlags::PUBLIC,
        );
        let phase_b = b.class_add_field(
            cls_b,
            erek_abc_file::MODULE_REQUEST_PHASE_FIELD,
            Type::U32,
            AccessFlags::PUBLIC,
        );
        let scope_b = b.class_add_field(
            cls_b,
            erek_abc_file::SCOPE_NAMES_FIELD,
            Type::U32,
            AccessFlags::PUBLIC,
        );
        let dep_c = b.add_string("./c");
        let dep_lazy = b.add_string("./lazy");
        let mod_b_la = b.add_literal_array("Lb_mod");
        let recs_b = [ModuleRecordDef::LocalExport {
            local_name: b.add_string("y"),
            export_name: b.add_string("default"),
        }];
        b.literal_array_add_module_data(mod_b_la, &[dep_c, dep_lazy], &recs_b)
            .expect("Lb module data");
        b.field_set_value_literalarray(mod_b, mod_b_la)
            .expect("wire Lb moduleRecordIdx");
        let phase_b_la = b.add_literal_array("Lb_phase");
        b.literal_array_add_module_request_phase(phase_b_la, &[0, 1])
            .expect("Lb phase");
        b.field_set_value_literalarray(phase_b, phase_b_la)
            .expect("wire Lb phase");
        let scope_b_la = b.add_literal_array("Lb_scope");
        let s_beta = b.add_string("beta");
        b.literal_array_add_string(scope_b_la, s_beta);
        b.field_set_value_literalarray(scope_b, scope_b_la)
            .expect("wire Lb scopeNames");
        let proto_b = b.create_proto(Type::Tagged, &[]);
        b.class_add_method(
            cls_b,
            "func_main_0",
            proto_b,
            AccessFlags::STATIC,
            &code,
            0,
            0,
        );

        // Lcfg;: jsonFileContent
        let cls_json = b.add_class("Lcfg;");
        b.class_set_source_lang(cls_json, SourceLang::EcmaScript);
        let json_f = b.class_add_field(
            cls_json,
            erek_abc_file::JSON_FILE_CONTENT_FIELD,
            Type::U32,
            AccessFlags::PUBLIC,
        );
        let json_s = b.add_string("{\"v\":1}");
        b.field_set_value_string(json_f, json_s)
            .expect("wire jsonFileContent");
    });

    let mut m = lift_file(&file).expect("lift merge-abc");
    verify_clean(&m);

    // Multi-record merge-abc does not flatten heterogeneous module records onto Module.
    assert!(m.imports.is_empty());
    assert!(m.exports.is_empty());
    assert!(m.module_requests.is_empty());

    fn find_class_with_id<'a>(
        m: &'a erek_ir::Module,
        desc: &str,
    ) -> (erek_ir::ClassId, &'a erek_ir::ClassData) {
        m.classes
            .iter()
            .enumerate()
            .find(|(_, c)| resolve(m, c.descriptor) == desc)
            .map(|(idx, c)| (erek_ir::ClassId::new(idx as u32), c))
            .unwrap_or_else(|| panic!("missing class {desc}"))
    }

    // La; has NO phase field -> its request must stay eager (not steal Lb;'s phase!).
    let (la_cid, la_ref) = find_class_with_id(&m, "La;");
    let la = la_ref.clone();
    assert_eq!(la.role, erek_ir::ClassRole::ModuleRecord);
    let rec_a = m.class_module_record(la_cid).expect("La.module_record");
    assert_eq!(rec_a.owner_class, Some(la_cid));
    assert_eq!(rec_a.entry_func, Some(la.methods[0]));
    let es_a = m.class_es_module(la_cid).expect("La es_module").clone();
    assert_eq!(es_a.module_requests.len(), 1);
    assert_eq!(resolve(&m, es_a.module_requests[0].specifier), "./b");
    assert!(!es_a.module_requests[0].lazy);
    assert_eq!(es_a.imports.len(), 1);
    let alpha_sym = m.sym.intern("alpha");
    let alpha_cid = m.consts.intern(Const::String(alpha_sym));
    let scope_a_cid = la.scope_names.expect("La.scope_names");
    assert_eq!(
        m.consts.get(scope_a_cid),
        Some(&Const::ArrayLiteral(vec![alpha_cid]))
    );
    let fn_a = &m.functions[la.methods[0].index()];
    assert_eq!(fn_a.role, erek_ir::FuncRole::ModuleInit);
    assert_eq!(
        fn_a.debug.as_ref().and_then(|d| d.scope_names),
        Some(scope_a_cid),
        "finish_debug must attach owning class scopeNames even when source_file is a.ts"
    );

    // Lb; owns its [0, 1] phase blob.
    let (lb_cid, lb_ref) = find_class_with_id(&m, "Lb;");
    let lb = lb_ref.clone();
    assert_eq!(lb.role, erek_ir::ClassRole::ModuleRecord);
    let rec_b = m.class_module_record(lb_cid).expect("Lb.module_record");
    assert_eq!(rec_b.owner_class, Some(lb_cid));
    assert_eq!(rec_b.entry_func, Some(lb.methods[0]));
    let es_b = m.class_es_module(lb_cid).expect("Lb es_module").clone();
    let reqs_b: Vec<(&str, bool)> = es_b
        .module_requests
        .iter()
        .map(|r| (resolve(&m, r.specifier), r.lazy))
        .collect();
    assert_eq!(reqs_b, [("./c", false), ("./lazy", true)]);
    assert_eq!(es_b.exports.len(), 1);
    let beta_sym = m.sym.intern("beta");
    let beta_cid = m.consts.intern(Const::String(beta_sym));
    let scope_b_cid = lb.scope_names.expect("Lb.scope_names");
    assert_eq!(
        m.consts.get(scope_b_cid),
        Some(&Const::ArrayLiteral(vec![beta_cid]))
    );

    // Lcfg; jsonFileContent lifts to Const::String.
    let (_, lcfg_ref) = find_class_with_id(&m, "Lcfg;");
    let lcfg = lcfg_ref.clone();
    let json_sym = m.sym.intern("{\"v\":1}");
    let init_cid = lcfg.fields[0].initial_value.expect("json initial_value");
    assert_eq!(m.consts.get(init_cid), Some(&Const::String(json_sym)));
}

// ─── R2-D1 (`#51`): exact try boundaries & pre-write block splitting ──

#[test]
fn r2_d1_try_splits_before_reg_write_after_throwing_call() {
    // let ok = false; try { call0(); ok = true; call1(); } catch { return ok; }
    // [0] ldfalse
    // [1] sta v0              // ok = false (outside try)
    // [2] callarg0 0          // try_start: call0() (may_throw)
    // [3] ldtrue
    // [4] sta v0              // ok = true (split leader before reg write!)
    // [5] callarg0 1          // call1() (may_throw)
    // [6] returnundefined     // try_end (post-try)
    // [7] lda v0              // catch handler: return ok
    // [8] return
    let file = build(|b| {
        b.set_api(12, "");
        let cls = b.add_global_class();
        let proto = b.create_proto(Type::Void, &[]);
        let (insns, offsets) = encode_bytecodes(&[
            Bytecode::Ldfalse,
            Bytecode::Sta(Reg(0)),
            Bytecode::Callarg0(Imm(0)),
            Bytecode::Ldtrue,
            Bytecode::Sta(Reg(0)),
            Bytecode::Callarg0(Imm(1)),
            Bytecode::Returnundefined,
            Bytecode::Lda(Reg(0)),
            Bytecode::Return,
        ])
        .unwrap();
        let code = b.create_code(&insns, 1, 0);
        b.code_add_try_block(
            code,
            offsets[2],
            offsets[6] - offsets[2],
            &[CatchBlockDef {
                type_class: None,
                handler_pc: offsets[7],
                code_size: insns.len() as u32 - offsets[7],
            }],
        );
        let m = b.class_add_method(cls, "f", proto, AccessFlags::STATIC, &[], 0, 0);
        b.method_set_code(m, code);
    });

    let ir = lift_file(&file).expect("lift");
    let report = erek_ir::verify_module(&ir);
    assert!(report.is_ok(), "verifier errors: {:?}", report.errors);

    let f = &ir.functions[0];
    assert_eq!(f.try_regions.len(), 1);
    let region = &f.try_regions[0];
    assert_eq!(
        region.protected.len(),
        2,
        "protected range splits before `sta v0` following `callarg0`"
    );
    let handler = region.catches[0].handler;
    let handler_block = &ir.blocks[handler.index()];
    let mut joined_bools = Vec::new();
    for &iid in &handler_block.insts {
        if let Op::Phi { entries } = &ir.insts[iid.index()].op {
            for (edge, val) in entries {
                assert_eq!(edge.kind, EdgeKind::Exceptional);
                if let ValueDef::Inst(def_iid) = ir.values[val.index()].def
                    && let Op::LoadConst(cid) = ir.insts[def_iid.index()].op
                    && let Some(Const::Bool(b)) = ir.consts.get(cid)
                {
                    joined_bools.push(*b);
                }
            }
        }
    }
    joined_bools.sort_unstable();
    assert_eq!(
        joined_bools,
        vec![false, true],
        "catch handler phi must join both pre-write `false` and post-write `true`"
    );
}

#[test]
fn r2_d1_pre_try_fallthrough_instruction_not_in_protected_region() {
    // [0] callarg0 0          // call_outside() immediately preceding try_start (no jump)
    // [1] callarg0 1          // try_start: call_inside()
    // [2] returnundefined     // try_end: post-try instruction
    // [3] returnundefined     // catch handler
    let file = build(|b| {
        b.set_api(12, "");
        let cls = b.add_global_class();
        let proto = b.create_proto(Type::Void, &[]);
        let (insns, offsets) = encode_bytecodes(&[
            Bytecode::Callarg0(Imm(0)),
            Bytecode::Callarg0(Imm(1)),
            Bytecode::Returnundefined,
            Bytecode::Returnundefined,
        ])
        .unwrap();
        let code = b.create_code(&insns, 0, 0);
        b.code_add_try_block(
            code,
            offsets[1],
            offsets[2] - offsets[1],
            &[CatchBlockDef {
                type_class: None,
                handler_pc: offsets[3],
                code_size: insns.len() as u32 - offsets[3],
            }],
        );
        let m = b.class_add_method(cls, "f", proto, AccessFlags::STATIC, &[], 0, 0);
        b.method_set_code(m, code);
    });

    let ir = lift_file(&file).expect("lift");
    let report = erek_ir::verify_module(&ir);
    assert!(report.is_ok(), "verifier errors: {:?}", report.errors);

    let f = &ir.functions[0];
    assert_eq!(f.try_regions.len(), 1);
    let region = &f.try_regions[0];
    assert_eq!(
        region.protected.len(),
        1,
        "only the `[try_start, try_end)` block is protected"
    );
    let entry_bb = f.blocks[0];
    assert!(
        !region.protected.contains(&entry_bb),
        "entry block containing pre-try `call_outside()` must not be in TryRegion.protected"
    );
    let entry_has_call = ir.blocks[entry_bb.index()]
        .insts
        .iter()
        .any(|&iid| matches!(ir.insts[iid.index()].op, Op::Call { .. }));
    assert!(
        entry_has_call,
        "pre-try call stays in the unprotected entry block"
    );
}

// ─── #100(a): Prune non-throwing Exceptional edges & inert handlers ──

#[test]
fn issue_100a_mixed_throwing_and_non_throwing_protected_blocks_prune_catch_phi() {
    use erek_abc_isa::Label;
    use erek_abc_lift::{LiftOptions, lift_file_with_options};

    // Build >= 32 methods (>= 1,024 bytecodes total) so `parallel: true` also
    // runs the full Rayon worker pipeline and verifies bit-exact equivalence!
    //
    // Method 0 (`mixed_multi_throw`):
    //   [0]  ldai 10
    //   [1]  sta v0              // v0 = 10
    //   [2]  callarg0 0          // throwing block A ([0..4))
    //   [3]  ldai 20
    //   [4]  sta v0              // split leader (R2-D1): throwing block B ([4..7)), v0 = 20
    //   [5]  callarg0 1
    //   [6]  jeqz 10             // branch to non-throwing protected blocks
    //   [7]  ldai 30             // non-throwing protected block C ([7..10)): sets v0 = 30
    //   [8]  sta v0
    //   [9]  jmp 13              // jumps to unprotected post-try exit [13]
    //   [10] ldai 40             // non-throwing protected block D ([10..13)): sets v0 = 40
    //   [11] sta v0
    //   [12] return
    //   [13] lda v0              // post-try exit (try_end = offsets[13])
    //   [14] return
    //   [15] lda v0              // catch handler: must ONLY join {10, 20}, NEVER 30 or 40!
    //   [16] return
    //
    // Method 1 (`mixed_single_throw`):
    //   [0]  ldai 7              // throwing block ([0..4)): v0 = 7
    //   [1]  sta v0
    //   [2]  callarg0 0
    //   [3]  jeqz 7
    //   [4]  ldai 99             // non-throwing protected block ([4..7)): sets v0 = 99
    //   [5]  sta v0
    //   [6]  return
    //   [7]  ldai 88             // non-throwing protected block ([7..10)): sets v0 = 88
    //   [8]  sta v0
    //   [9]  return
    //   [10] lda v0              // catch handler: single throwing pred -> ZERO catch phis, returns 7!
    //   [11] return
    let file = build(|b| {
        b.set_api(12, "");
        let cls = b.add_global_class();
        let proto = b.create_proto(Type::Void, &[]);

        let (insns_m0, off_m0) = encode_bytecodes(&[
            Bytecode::Ldai(Imm(10)),
            Bytecode::Sta(Reg(0)),
            Bytecode::Callarg0(Imm(0)),
            Bytecode::Ldai(Imm(20)),
            Bytecode::Sta(Reg(0)),
            Bytecode::Callarg0(Imm(1)),
            Bytecode::Jeqz(Label(10)),
            Bytecode::Ldai(Imm(30)),
            Bytecode::Sta(Reg(0)),
            Bytecode::Jmp(Label(13)),
            Bytecode::Ldai(Imm(40)),
            Bytecode::Sta(Reg(0)),
            Bytecode::Return,
            Bytecode::Lda(Reg(0)),
            Bytecode::Return,
            Bytecode::Lda(Reg(0)),
            Bytecode::Return,
        ])
        .unwrap();
        let code_m0 = b.create_code(&insns_m0, 1, 0);
        b.code_add_try_block(
            code_m0,
            off_m0[0],
            off_m0[13] - off_m0[0],
            &[CatchBlockDef {
                type_class: None,
                handler_pc: off_m0[15],
                code_size: insns_m0.len() as u32 - off_m0[15],
            }],
        );
        let m0 = b.class_add_method(
            cls,
            "mixed_multi_throw",
            proto,
            AccessFlags::STATIC,
            &[],
            0,
            0,
        );
        b.method_set_code(m0, code_m0);

        let (insns_m1, off_m1) = encode_bytecodes(&[
            Bytecode::Ldai(Imm(7)),
            Bytecode::Sta(Reg(0)),
            Bytecode::Callarg0(Imm(0)),
            Bytecode::Jeqz(Label(7)),
            Bytecode::Ldai(Imm(99)),
            Bytecode::Sta(Reg(0)),
            Bytecode::Return,
            Bytecode::Ldai(Imm(88)),
            Bytecode::Sta(Reg(0)),
            Bytecode::Return,
            Bytecode::Lda(Reg(0)),
            Bytecode::Return,
        ])
        .unwrap();
        let code_m1 = b.create_code(&insns_m1, 1, 0);
        b.code_add_try_block(
            code_m1,
            off_m1[0],
            off_m1[10] - off_m1[0],
            &[CatchBlockDef {
                type_class: None,
                handler_pc: off_m1[10],
                code_size: insns_m1.len() as u32 - off_m1[10],
            }],
        );
        let m1 = b.class_add_method(
            cls,
            "mixed_single_throw",
            proto,
            AccessFlags::STATIC,
            &[],
            0,
            0,
        );
        b.method_set_code(m1, code_m1);

        // Pad 32 replicas of `mixed_multi_throw` so total methods >= 34 and
        // total bytecodes >= 1,024 (exercising production Rayon parallel lifting).
        for idx in 0..32u32 {
            let code_p = b.create_code(&insns_m0, 1, 0);
            b.code_add_try_block(
                code_p,
                off_m0[0],
                off_m0[13] - off_m0[0],
                &[CatchBlockDef {
                    type_class: None,
                    handler_pc: off_m0[15],
                    code_size: insns_m0.len() as u32 - off_m0[15],
                }],
            );
            let mp = b.class_add_method(
                cls,
                &format!("pad_{idx}"),
                proto,
                AccessFlags::STATIC,
                &[],
                0,
                0,
            );
            b.method_set_code(mp, code_p);
        }
    });

    let seq = lift_file_with_options(
        &file,
        &LiftOptions {
            retain_tail_capacity: false,
            parallel: false,
        },
    )
    .expect("sequential lift");
    verify_clean(&seq);

    let par = lift_file_with_options(
        &file,
        &LiftOptions {
            retain_tail_capacity: false,
            parallel: true,
        },
    )
    .expect("parallel lift");
    verify_clean(&par);
    assert_eq!(erek_ir::modules_structurally_eq(&seq, &par), Ok(()));

    // Inspect `mixed_multi_throw`:
    let f0 = seq
        .functions
        .iter()
        .find(|f| resolve(&seq, f.name) == "mixed_multi_throw")
        .expect("mixed_multi_throw");
    assert_eq!(f0.try_regions.len(), 1);
    let reg0 = &f0.try_regions[0];
    assert_eq!(
        reg0.protected.len(),
        4,
        "X5: TryRegion.protected retains BOTH 2 throwing blocks AND 2 non-throwing blocks"
    );
    let (throwing_prot, non_throwing_prot): (Vec<_>, Vec<_>) = reg0
        .protected
        .iter()
        .copied()
        .partition(|&bb| erek_ir::block_may_throw(&seq, bb));
    assert_eq!(throwing_prot.len(), 2);
    assert_eq!(non_throwing_prot.len(), 2);

    let h0 = reg0.catches[0].handler;
    let h0_block = &seq.blocks[h0.index()];
    assert_eq!(
        h0_block.preds.len(),
        2,
        "handler.preds has Exceptional edges ONLY from the 2 throwing blocks"
    );
    for &tb in &throwing_prot {
        assert!(h0_block.preds.contains(&erek_ir::Edge {
            from: tb,
            kind: EdgeKind::Exceptional,
        }));
    }
    for &ntb in &non_throwing_prot {
        assert!(!h0_block.preds.iter().any(|e| e.from == ntb));
    }

    let mut phi_nums = Vec::new();
    for &iid in &h0_block.insts {
        if let Op::Phi { entries } = &seq.insts[iid.index()].op {
            assert_eq!(entries.len(), 2);
            for (edge, val) in entries {
                assert_eq!(edge.kind, EdgeKind::Exceptional);
                assert!(throwing_prot.contains(&edge.from));
                let ValueDef::Inst(def_iid) = seq.values[val.index()].def else {
                    panic!(
                        "expected LoadConst inst def, got {:?}",
                        seq.values[val.index()]
                    );
                };
                let Op::LoadConst(cid) = seq.insts[def_iid.index()].op else {
                    panic!(
                        "expected LoadConst, got {:?}",
                        seq.insts[def_iid.index()].op
                    );
                };
                let Some(&Const::Number(bits)) = seq.consts.get(cid) else {
                    panic!("expected Number const");
                };
                phi_nums.push(f64::from_bits(bits));
            }
        }
    }
    phi_nums.sort_by(f64::total_cmp);
    assert_eq!(
        phi_nums,
        vec![10.0, 20.0],
        "non-throwing blocks (30.0, 40.0) must NEVER pollute catch handler Op::Phi"
    );

    // Inspect `mixed_single_throw`: single throwing pred means catch handler needs ZERO Op::Phi!
    let f1 = seq
        .functions
        .iter()
        .find(|f| resolve(&seq, f.name) == "mixed_single_throw")
        .expect("mixed_single_throw");
    let reg1 = &f1.try_regions[0];
    assert_eq!(
        reg1.protected.len(),
        3,
        "X5: 1 throwing + 2 non-throwing blocks all stay in TryRegion.protected"
    );
    let h1 = reg1.catches[0].handler;
    let h1_block = &seq.blocks[h1.index()];
    assert_eq!(h1_block.preds.len(), 1);
    assert_eq!(h1_block.preds[0].kind, EdgeKind::Exceptional);
    assert!(
        !h1_block
            .insts
            .iter()
            .any(|&iid| seq.insts[iid.index()].op.is_phi()),
        "single-throwing-pred catch handler must have zero Op::Phi after pruning non-throwing arms"
    );
    let Op::Return {
        value: Some(ret_v1),
    } = seq.insts[h1_block.insts.last().unwrap().index()].op
    else {
        panic!("expected Return(v0)");
    };
    let ValueDef::Inst(ret_def1) = seq.values[ret_v1.index()].def else {
        panic!("expected LoadConst(7)");
    };
    let Op::LoadConst(cid7) = seq.insts[ret_def1.index()].op else {
        panic!("expected LoadConst(7)");
    };
    assert_eq!(seq.consts.get(cid7), Some(&Const::number(7.0)));
}

#[test]
fn issue_100a_live_non_throwing_try_retains_lexical_region_without_exc_edges_and_dead_try_sweeps() {
    use erek_abc_isa::Label;

    // Case A (live non-throwing `protected` with typed catch `LMyError;` — `ADR-24` `X5`):
    //   `try { ldai 42; jmp 5; } catch (e: LMyError;) { sta v0; lda v0; return; }`
    //   `fd.try_regions` and `c.handler` MUST survive (preserving `LMyError;` for
    //   lowering/decompilation), while `blocks[handler].preds` has ZERO
    //   `EdgeKind::Exceptional` edges and ZERO `Op::Phi`s!
    let file_a = build(|b| {
        b.set_api(12, "");
        let cls = b.add_global_class();
        let my_err = b.add_foreign_class("LMyError;");
        let proto = b.create_proto(Type::Void, &[]);
        let (insns, offsets) = encode_bytecodes(&[
            Bytecode::Ldai(Imm(42)),
            Bytecode::Jmp(Label(5)),
            Bytecode::Sta(Reg(0)),
            Bytecode::Lda(Reg(0)),
            Bytecode::Return,
            Bytecode::Return,
        ])
        .unwrap();
        let code = b.create_code(&insns, 1, 0);
        b.code_add_try_block(
            code,
            offsets[0],
            offsets[2] - offsets[0],
            &[CatchBlockDef {
                type_class: Some(my_err),
                handler_pc: offsets[2],
                code_size: offsets[5] - offsets[2],
            }],
        );
        let m = b.class_add_method(
            cls,
            "live_inert_typed",
            proto,
            AccessFlags::STATIC,
            &[],
            0,
            0,
        );
        b.method_set_code(m, code);

        // Dead-island `TryRegion` where 100% of `protected` is unreachable:
        //   [0] returnundefined
        //   [1] callarg0 0       ┐ unreachable try [1..3)
        //   [2] return           ┘
        //   [3] sta v0           ┐ unreferenced catch [3..6)
        //   [4] lda v0           │
        //   [5] return           ┘
        let (insns_dead, off_dead) = encode_bytecodes(&[
            Bytecode::Returnundefined,
            Bytecode::Callarg0(Imm(0)),
            Bytecode::Return,
            Bytecode::Sta(Reg(0)),
            Bytecode::Lda(Reg(0)),
            Bytecode::Return,
        ])
        .unwrap();
        let code_dead = b.create_code(&insns_dead, 1, 0);
        b.code_add_try_block(
            code_dead,
            off_dead[1],
            off_dead[3] - off_dead[1],
            &[CatchBlockDef {
                type_class: Some(my_err),
                handler_pc: off_dead[3],
                code_size: insns_dead.len() as u32 - off_dead[3],
            }],
        );
        let m_dead = b.class_add_method(
            cls,
            "dead_island_try",
            proto,
            AccessFlags::STATIC,
            &[],
            0,
            0,
        );
        b.method_set_code(m_dead, code_dead);
    });

    let ir_a = lift_file(&file_a).expect("lift live inert + dead island try");
    verify_clean(&ir_a);

    let fa = ir_a
        .functions
        .iter()
        .find(|f| resolve(&ir_a, f.name) == "live_inert_typed")
        .expect("live_inert_typed");
    assert_eq!(
        fa.try_regions.len(),
        1,
        "X5: lexical TryRegion must survive when protected block is reachable"
    );
    let catch_a = &fa.try_regions[0].catches[0];
    let tc_a = catch_a.type_class.expect("typed catch class preserved");
    assert_eq!(
        resolve(&ir_a, ir_a.classes[tc_a.index()].descriptor),
        "LMyError;"
    );
    let ha_block = &ir_a.blocks[catch_a.handler.index()];
    assert!(
        ha_block.preds.is_empty(),
        "non-throwing TryRegion handler must have zero Exceptional preds"
    );
    assert!(
        !ha_block
            .insts
            .iter()
            .any(|&iid| ir_a.insts[iid.index()].op.is_phi()),
        "handler must have zero Op::Phi instructions"
    );
    assert_eq!(
        ir_a.insts[ha_block.insts.last().unwrap().index()].op,
        Op::Return {
            value: Some(catch_a.exception)
        }
    );

    let f_dead = ir_a
        .functions
        .iter()
        .find(|f| resolve(&ir_a, f.name) == "dead_island_try")
        .expect("dead_island_try");
    assert_eq!(f_dead.blocks.len(), 1, "dead try and handler blocks swept");
    assert!(
        f_dead.try_regions.is_empty(),
        "dead-island TryRegion with 0 reachable protected blocks must be swept"
    );

    // Case B (post-translation IR consistency pass):
    //   `DeprecatedLdmodulevar(eid, Imm(1))` has `!cannot_throw_ir(bc)` pre-SSA,
    //   but translates to `Op::LoadModuleVar { kind: Local }` (`may_throw == false`).
    //   Post-translation consistency pass strips the `Exceptional` edge, while
    //   `sweep_dead_blocks` keeps the lexical `TryRegion` & `handler` with 0 preds!
    let mut strings = erek_abc_file::StringPool::default();
    let desc = strings.get_or_intern("LLegacyInert;");
    let mname = strings.get_or_intern("f");
    let mod_sym = strings.get_or_intern("local_slot");
    let method = erek_abc_file::Method {
        name: mname,
        offset: 0x100,
        access_flags: AccessFlags::PUBLIC | AccessFlags::STATIC,
        function_kind: erek_abc_file::FunctionKind::Function,
        source_lang: SourceLang::EcmaScript,
        is_external: false,
        return_type: None,
        arg_types: Vec::new(),
        body: Some(erek_abc_file::MethodBody {
            num_vregs: 1,
            num_args: 0,
            code: erek_abc_file::MethodCode::Decoded(vec![
                Bytecode::DeprecatedLdmodulevar(EntityId(0), Imm(1)), // 0: Local -> may_throw == false
                Bytecode::Return,                                     // 1
                Bytecode::Sta(Reg(0)),                                // 2: handler
                Bytecode::Lda(Reg(0)),                                // 3
                Bytecode::Return,                                     // 4
            ]),
            entities: std::collections::HashMap::from([(
                (erek_abc_isa::EntityKind::StringId, 0),
                erek_abc_file::EntityRef::string(mod_sym),
            )])
            .into(),
            try_blocks: vec![erek_abc_file::TryBlock {
                start: 0,
                len: 2,
                catches: vec![erek_abc_file::CatchBlock {
                    type_class: None,
                    handler: 2,
                    len: 3,
                }],
            }],
            ic_size: None,
        }),
        annotations: Default::default(),
        param_annotations: Default::default(),
        debug: None,
    };
    let cls = erek_abc_file::Class {
        descriptor: desc,
        name: desc,
        access_flags: AccessFlags::PUBLIC,
        source_lang: SourceLang::EcmaScript,
        source_file: None,
        is_external: false,
        super_class: None,
        interfaces: Vec::new(),
        methods: vec![method],
        fields: Vec::new(),
        annotations: Default::default(),
    };
    let file_b = erek_abc_file::File {
        version: erek_abc_file::Version::new(0, 0, 0, 2),
        checksum: 0,
        size: 0,
        file_type: erek_abc_file::FileType::Dynamic,
        strings,
        classes: [(desc, cls)].into_iter().collect(),
        literal_arrays: Vec::new(),
        literal_array_header_offsets: Vec::new(),
    };

    let ir_b = lift_file(&file_b).expect("lift post-translation inert try");
    verify_clean(&ir_b);
    let fb = &ir_b.functions[0];
    assert_eq!(fb.blocks.len(), 2);
    assert_eq!(fb.try_regions.len(), 1);
    let hb = fb.try_regions[0].catches[0].handler;
    assert!(ir_b.blocks[hb.index()].preds.is_empty());
    assert!(
        !ir_b.blocks[hb.index()]
            .insts
            .iter()
            .any(|&iid| ir_b.insts[iid.index()].op.is_phi())
    );
}

#[test]
fn issue_100a_normal_only_and_post_pruned_handler_preserves_normal_acc() {
    use erek_abc_isa::Label;

    // Method 0 (`dead_try_normal_jmp_42`):
    //   [0] ldai 42
    //   [1] jmp 3            // Normal jump into handler [3] carrying Acc = 42!
    //   [2] throw            // 100% unreachable try [2..3) -> swept!
    //   [3] sta v0           // handler [3..6): must return 42 (NEVER Const::Hole)!
    //   [4] lda v0
    //   [5] return
    //
    // Method 1 (`non_throwing_try_fallthrough_42`):
    //   [0] ldai 42          // non-throwing try [0..1), falls through via Normal edge into [1]
    //   [1] sta v0           // handler [1..4): Normal-only preds -> returns 42, TryRegion kept!
    //   [2] lda v0
    //   [3] return
    let file = build(|b| {
        b.set_api(12, "");
        let cls = b.add_global_class();
        let proto = b.create_proto(Type::Void, &[]);

        // Method 0: dead try body + live `ldai 42; jmp handler`
        let (insns0, off0) = encode_bytecodes(&[
            Bytecode::Ldai(Imm(42)),
            Bytecode::Jmp(Label(3)),
            Bytecode::Throw,
            Bytecode::Sta(Reg(0)),
            Bytecode::Lda(Reg(0)),
            Bytecode::Return,
        ])
        .unwrap();
        let code0 = b.create_code(&insns0, 1, 0);
        b.code_add_try_block(
            code0,
            off0[2],
            off0[3] - off0[2],
            &[CatchBlockDef {
                type_class: None,
                handler_pc: off0[3],
                code_size: insns0.len() as u32 - off0[3],
            }],
        );
        let m0 = b.class_add_method(
            cls,
            "dead_try_normal_jmp_42",
            proto,
            AccessFlags::STATIC,
            &[],
            0,
            0,
        );
        b.method_set_code(m0, code0);

        // Method 1: live non-throwing try + fallthrough into handler carrying `42`
        let (insns1, off1) = encode_bytecodes(&[
            Bytecode::Ldai(Imm(42)),
            Bytecode::Sta(Reg(0)),
            Bytecode::Lda(Reg(0)),
            Bytecode::Return,
        ])
        .unwrap();
        let code1 = b.create_code(&insns1, 1, 0);
        b.code_add_try_block(
            code1,
            off1[0],
            off1[1] - off1[0],
            &[CatchBlockDef {
                type_class: None,
                handler_pc: off1[1],
                code_size: insns1.len() as u32 - off1[1],
            }],
        );
        let m1 = b.class_add_method(
            cls,
            "non_throwing_try_fallthrough_42",
            proto,
            AccessFlags::STATIC,
            &[],
            0,
            0,
        );
        b.method_set_code(m1, code1);
    });

    let ir = lift_file(&file).expect("lift normal-edge handler acc fixtures");
    verify_clean(&ir);

    // Check (a): `dead_try_normal_jmp_42` -> dead TryRegion swept, handler returns 42 (not Hole!)
    let f0 = ir
        .functions
        .iter()
        .find(|f| resolve(&ir, f.name) == "dead_try_normal_jmp_42")
        .expect("dead_try_normal_jmp_42");
    assert!(f0.try_regions.is_empty());
    assert_eq!(f0.blocks.len(), 2);
    let h0 = f0.blocks[1];
    assert!(
        !ir.blocks[h0.index()]
            .insts
            .iter()
            .any(|&iid| ir.insts[iid.index()].op.is_phi()),
        "1-entry Acc Phi after sweeping dead try must collapse to 42"
    );
    let Op::Return {
        value: Some(ret_v0),
    } = ir.insts[ir.blocks[h0.index()].insts.last().unwrap().index()].op
    else {
        panic!("expected Return(42)");
    };
    let ValueDef::Inst(def0) = ir.values[ret_v0.index()].def else {
        panic!(
            "expected LoadConst(42), got {:?}",
            ir.values[ret_v0.index()]
        );
    };
    let Op::LoadConst(cid0) = ir.insts[def0.index()].op else {
        panic!("expected LoadConst(42)");
    };
    assert_eq!(ir.consts.get(cid0), Some(&Const::number(42.0)));

    // Check `non_throwing_try_fallthrough_42`: TryRegion survives, 1 Normal pred, returns 42!
    let f1 = ir
        .functions
        .iter()
        .find(|f| resolve(&ir, f.name) == "non_throwing_try_fallthrough_42")
        .expect("non_throwing_try_fallthrough_42");
    assert_eq!(f1.try_regions.len(), 1);
    let h1 = f1.try_regions[0].catches[0].handler;
    assert_eq!(ir.blocks[h1.index()].preds.len(), 1);
    assert_eq!(ir.blocks[h1.index()].preds[0].kind, EdgeKind::Normal);
    let Op::Return {
        value: Some(ret_v1),
    } = ir.insts[ir.blocks[h1.index()].insts.last().unwrap().index()].op
    else {
        panic!("expected Return(42)");
    };
    let ValueDef::Inst(def1) = ir.values[ret_v1.index()].def else {
        panic!(
            "expected LoadConst(42), got {:?}",
            ir.values[ret_v1.index()]
        );
    };
    let Op::LoadConst(cid1) = ir.insts[def1.index()].op else {
        panic!("expected LoadConst(42)");
    };
    assert_eq!(ir.consts.get(cid1), Some(&Const::number(42.0)));

    // Also verify post-translation `prune_non_throwing_exceptional_edges` stripping
    // an `Exceptional` arm from a mixed handler (`DeprecatedLdmodulevar` local mode
    // + `ldai 42` normal fallthrough) collapses the `Acc` `Phi` to `42`:
    let mut strings = erek_abc_file::StringPool::default();
    let desc = strings.get_or_intern("LLegacyMixedPruned;");
    let mname = strings.get_or_intern("f");
    let mod_sym = strings.get_or_intern("local_slot");
    let method = erek_abc_file::Method {
        name: mname,
        offset: 0x100,
        access_flags: AccessFlags::PUBLIC | AccessFlags::STATIC,
        function_kind: erek_abc_file::FunctionKind::Function,
        source_lang: SourceLang::EcmaScript,
        is_external: false,
        return_type: None,
        arg_types: Vec::new(),
        body: Some(erek_abc_file::MethodBody {
            num_vregs: 1,
            num_args: 1,
            code: erek_abc_file::MethodCode::Decoded(vec![
                Bytecode::Lda(Reg(1)),                                // 0
                Bytecode::Jeqz(Label(4)),                             // 1
                Bytecode::DeprecatedLdmodulevar(EntityId(0), Imm(1)), // 2: try [2..4) -> Local (non-throwing IR)
                Bytecode::Return,                                     // 3
                Bytecode::Ldai(Imm(42)), // 4: normal fallthrough into handler [5]
                Bytecode::Sta(Reg(0)),   // 5: handler
                Bytecode::Lda(Reg(0)),   // 6
                Bytecode::Return,        // 7
            ]),
            entities: std::collections::HashMap::from([(
                (erek_abc_isa::EntityKind::StringId, 0),
                erek_abc_file::EntityRef::string(mod_sym),
            )])
            .into(),
            try_blocks: vec![erek_abc_file::TryBlock {
                start: 2,
                len: 2,
                catches: vec![erek_abc_file::CatchBlock {
                    type_class: None,
                    handler: 5,
                    len: 3,
                }],
            }],
            ic_size: None,
        }),
        annotations: Default::default(),
        param_annotations: Default::default(),
        debug: None,
    };
    let cls = erek_abc_file::Class {
        descriptor: desc,
        name: desc,
        access_flags: AccessFlags::PUBLIC,
        source_lang: SourceLang::EcmaScript,
        source_file: None,
        is_external: false,
        super_class: None,
        interfaces: Vec::new(),
        methods: vec![method],
        fields: Vec::new(),
        annotations: Default::default(),
    };
    let file_pruned = erek_abc_file::File {
        version: erek_abc_file::Version::new(0, 0, 0, 2),
        checksum: 0,
        size: 0,
        file_type: erek_abc_file::FileType::Dynamic,
        strings,
        classes: [(desc, cls)].into_iter().collect(),
        literal_arrays: Vec::new(),
        literal_array_header_offsets: Vec::new(),
    };

    let ir_pruned = lift_file(&file_pruned).expect("lift post-pruned mixed handler");
    verify_clean(&ir_pruned);
    let fp = &ir_pruned.functions[0];
    assert_eq!(fp.try_regions.len(), 1);
    let hp = fp.try_regions[0].catches[0].handler;
    assert_eq!(ir_pruned.blocks[hp.index()].preds.len(), 1);
    assert_eq!(ir_pruned.blocks[hp.index()].preds[0].kind, EdgeKind::Normal);
    assert!(
        !ir_pruned.blocks[hp.index()]
            .insts
            .iter()
            .any(|&iid| ir_pruned.insts[iid.index()].op.is_phi()),
        "post-pruned 1-arm Acc Phi must collapse to 42"
    );
    let Op::Return {
        value: Some(ret_vp),
    } = ir_pruned.insts[ir_pruned.blocks[hp.index()].insts.last().unwrap().index()].op
    else {
        panic!("expected Return(42)");
    };
    let ValueDef::Inst(defp) = ir_pruned.values[ret_vp.index()].def else {
        panic!("expected LoadConst(42)");
    };
    let Op::LoadConst(cidp) = ir_pruned.insts[defp.index()].op else {
        panic!("expected LoadConst(42)");
    };
    assert_eq!(ir_pruned.consts.get(cidp), Some(&Const::number(42.0)));
}

#[test]
fn issue_100a_mixed_throwing_try_and_normal_jmp_merges_acc_and_exception_param() {
    use erek_abc_isa::Label;

    // Mixed throwing try body + normal branch `ldai 42` into handler:
    //   [0] lda v1           // cond (arg0)
    //   [1] jeqz 4           // false -> throwing try [2..4), true -> normal branch [4..5)
    //   [2] callarg0 0       // throwing try [2..4) -> Exceptional edge to handler [5]
    //   [3] return
    //   [4] ldai 42          // normal branch -> Normal edge to handler [5] carrying Acc = 42!
    //   [5] sta v0           // handler [5..8): Acc Phi merges {Normal: 42, Exceptional: ExceptionParam}
    //   [6] lda v0
    //   [7] return
    let file = build(|b| {
        b.set_api(12, "");
        let cls = b.add_global_class();
        let proto = b.create_proto(Type::Void, &[]);

        let (insns2, off2) = encode_bytecodes(&[
            Bytecode::Lda(Reg(1)),
            Bytecode::Jeqz(Label(4)),
            Bytecode::Callarg0(Imm(0)),
            Bytecode::Return,
            Bytecode::Ldai(Imm(42)),
            Bytecode::Sta(Reg(0)),
            Bytecode::Lda(Reg(0)),
            Bytecode::Return,
        ])
        .unwrap();
        let code2 = b.create_code(&insns2, 1, 1);
        b.code_add_try_block(
            code2,
            off2[2],
            off2[4] - off2[2],
            &[CatchBlockDef {
                type_class: None,
                handler_pc: off2[5],
                code_size: insns2.len() as u32 - off2[5],
            }],
        );
        let m2 = b.class_add_method(
            cls,
            "mixed_throwing_try_and_normal_jmp_42",
            proto,
            AccessFlags::STATIC,
            &[],
            0,
            0,
        );
        b.method_set_code(m2, code2);
    });

    let ir = lift_file(&file).expect("lift mixed throwing + normal handler acc");
    let f2 = &ir.functions[0];
    assert_eq!(f2.try_regions.len(), 1);
    let catch2 = &f2.try_regions[0].catches[0];
    let h2 = catch2.handler;
    let h2_insts = &ir.blocks[h2.index()].insts;
    let Op::Phi { entries } = &ir.insts[h2_insts[0].index()].op else {
        panic!("expected Acc Op::Phi at mixed handler head");
    };
    assert_eq!(entries.len(), 2);
    let mut saw_normal_42 = false;
    let mut saw_exc_param = false;
    for &(edge, val) in entries {
        match edge.kind {
            EdgeKind::Normal => {
                if let ValueDef::Inst(di) = ir.values[val.index()].def
                    && let Op::LoadConst(cid) = ir.insts[di.index()].op
                    && ir.consts.get(cid) == Some(&Const::number(42.0))
                {
                    saw_normal_42 = true;
                }
            }
            EdgeKind::Exceptional => {
                if val == catch2.exception
                    && ir.values[val.index()].def == ValueDef::ExceptionParam(h2)
                {
                    saw_exc_param = true;
                }
            }
        }
    }
    assert!(saw_normal_42, "Normal arm must carry 42: {entries:?}");
    assert!(
        saw_exc_param,
        "Exceptional arm must carry ExceptionParam(handler): {entries:?}"
    );

    verify_clean(&ir);
}

#[test]
fn issue_100b_inert_inner_catch_preserves_dominating_locals_and_async_funcobj() {
    use erek_abc_isa::Label;

    // Real-world HarmonyOS `.hap` `async` shape (`Settings` / `Photos` / `Launcher`):
    //   `let x = 99` (`v0 = 99`), `v1 = AsyncFunctionEnter`, followed by an outer
    //   `try` containing a throwing block (`callarg0`) and a nested non-throwing
    //   `try { ldai 1; } catch (e) { /* H_inner: reads v0 & v1, throws to H_outer */ }`.
    //   Tests BOTH in-order (`dom_bb` before `H_inner`) and out-of-order cold
    //   handler (`H_inner` physically before `dom_bb`) layouts.
    let file = build(|b| {
        b.set_api(12, "");
        let cls = b.add_global_class();
        let proto = b.create_proto(Type::Void, &[]);

        // Method 0 (in-order layout):
        //   [0]  ldai 99
        //   [1]  sta v0                        // v0 = 99
        //   [2]  asyncfunctionenter
        //   [3]  sta v1                        // v1 = funcObj
        //   [4]  callarg0 0                    // outer try [4..11) -> H_outer [13..18)
        //   [5]  ldai 1                        // inner try [5..7) -> H_inner [7..11) (non-throwing!)
        //   [6]  jmp 11
        //   [7]  sta v2                        // H_inner: `preds` is empty, reads v0 & v1, throws to H_outer
        //   [8]  callargs2 1, v0, v1
        //   [9]  lda v2
        //   [10] throw
        //   [11] asyncfunctionresolve v1
        //   [12] return
        //   [13] sta v2                        // H_outer: reads v0 & v1 (`0` Op::Phi!)
        //   [14] callarg1 2, v0
        //   [15] lda v2
        //   [16] asyncfunctionreject v1
        //   [17] return
        let (insns0, off0) = encode_bytecodes(&[
            Bytecode::Ldai(Imm(99)),
            Bytecode::Sta(Reg(0)),
            Bytecode::Asyncfunctionenter,
            Bytecode::Sta(Reg(1)),
            Bytecode::Callarg0(Imm(0)),
            Bytecode::Ldai(Imm(1)),
            Bytecode::Jmp(Label(11)),
            Bytecode::Sta(Reg(2)),
            Bytecode::Callargs2(Imm(1), Reg(0), Reg(1)),
            Bytecode::Lda(Reg(2)),
            Bytecode::Throw,
            Bytecode::Asyncfunctionresolve(Reg(1)),
            Bytecode::Return,
            Bytecode::Sta(Reg(2)),
            Bytecode::Callarg1(Imm(2), Reg(0)),
            Bytecode::Lda(Reg(2)),
            Bytecode::Asyncfunctionreject(Reg(1)),
            Bytecode::Return,
        ])
        .unwrap();
        let code0 = b.create_code(&insns0, 3, 0);
        b.code_add_try_block(
            code0,
            off0[5],
            off0[7] - off0[5],
            &[CatchBlockDef {
                type_class: None,
                handler_pc: off0[7],
                code_size: off0[11] - off0[7],
            }],
        );
        b.code_add_try_block(
            code0,
            off0[4],
            off0[11] - off0[4],
            &[CatchBlockDef {
                type_class: None,
                handler_pc: off0[13],
                code_size: insns0.len() as u32 - off0[13],
            }],
        );
        let m0 = b.class_add_method(
            cls,
            "async_nested_inert_try_inorder",
            proto,
            AccessFlags::STATIC,
            &[],
            0,
            0,
        );
        b.method_set_code(m0, code0);

        // Method 1 (out-of-line cold inner handler placed BEFORE its `dom_bb`):
        //   [0]  ldai 99
        //   [1]  sta v0
        //   [2]  asyncfunctionenter
        //   [3]  sta v1
        //   [4]  callarg0 0                    // outer try [4..12) -> H_outer [13..18)
        //   [5]  jmp 10                        // jump over cold H_inner [6..10) into inner try [10..12)
        //   [6]  sta v2                        // H_inner [6..10): translated BEFORE `dom_bb` [10]!
        //   [7]  callargs2 1, v0, v1
        //   [8]  lda v2
        //   [9]  throw
        //   [10] ldai 1                        // inner try [10..11) -> H_inner [6..10)
        //   [11] asyncfunctionresolve v1
        //   [12] return
        //   [13] sta v2                        // H_outer [13..18)
        //   [14] callarg1 2, v0
        //   [15] lda v2
        //   [16] asyncfunctionreject v1
        //   [17] return
        let (insns1, off1) = encode_bytecodes(&[
            Bytecode::Ldai(Imm(99)),
            Bytecode::Sta(Reg(0)),
            Bytecode::Asyncfunctionenter,
            Bytecode::Sta(Reg(1)),
            Bytecode::Callarg0(Imm(0)),
            Bytecode::Jmp(Label(10)),
            Bytecode::Sta(Reg(2)),
            Bytecode::Callargs2(Imm(1), Reg(0), Reg(1)),
            Bytecode::Lda(Reg(2)),
            Bytecode::Throw,
            Bytecode::Ldai(Imm(1)),
            Bytecode::Asyncfunctionresolve(Reg(1)),
            Bytecode::Return,
            Bytecode::Sta(Reg(2)),
            Bytecode::Callarg1(Imm(2), Reg(0)),
            Bytecode::Lda(Reg(2)),
            Bytecode::Asyncfunctionreject(Reg(1)),
            Bytecode::Return,
        ])
        .unwrap();
        let code1 = b.create_code(&insns1, 3, 0);
        b.code_add_try_block(
            code1,
            off1[10],
            off1[11] - off1[10],
            &[CatchBlockDef {
                type_class: None,
                handler_pc: off1[6],
                code_size: off1[10] - off1[6],
            }],
        );
        b.code_add_try_block(
            code1,
            off1[4],
            off1[12] - off1[4],
            &[CatchBlockDef {
                type_class: None,
                handler_pc: off1[13],
                code_size: insns1.len() as u32 - off1[13],
            }],
        );
        let m1 = b.class_add_method(
            cls,
            "async_nested_inert_try_out_of_order",
            proto,
            AccessFlags::STATIC,
            &[],
            0,
            0,
        );
        b.method_set_code(m1, code1);
    });

    let ir = lift_file(&file).expect("lift nested inert catch inside async try");
    verify_clean(&ir);

    for fn_name in [
        "async_nested_inert_try_inorder",
        "async_nested_inert_try_out_of_order",
    ] {
        let f = ir
            .functions
            .iter()
            .find(|f| resolve(&ir, f.name) == fn_name)
            .expect(fn_name);
        assert_eq!(f.try_regions.len(), 2, "{fn_name}: both try regions kept");

        // Locate the single `AsyncFunctionEnter` result `ValueId` and `LoadConst(99)` `ValueId`.
        let mut func_obj_val = None;
        for &bb in &f.blocks {
            for &iid in &ir.blocks[bb.index()].insts {
                let inst = &ir.insts[iid.index()];
                if matches!(inst.op, Op::AsyncFunctionEnter) {
                    func_obj_val = inst.result;
                }
            }
        }
        let func_obj_val = func_obj_val.expect("AsyncFunctionEnter result");

        let h_inner = f.try_regions[0].catches[0].handler;
        let h_outer = f.try_regions[1].catches[0].handler;
        let outer_exc = f.try_regions[1].catches[0].exception;

        // Inner handler has empty `preds` and zero `Op::Phi`s, yet resolves `v0 == 99`
        // and `v1 == funcObj` (NEVER `Const::Undefined`!).
        let inner_blk = &ir.blocks[h_inner.index()];
        assert!(
            inner_blk.preds.is_empty(),
            "{fn_name}: inner non-throwing try handler must have empty preds"
        );
        assert!(
            !inner_blk
                .insts
                .iter()
                .any(|&iid| ir.insts[iid.index()].op.is_phi()),
            "{fn_name}: inner handler must have zero Op::Phi instructions"
        );
        let inner_call_args = inner_blk
            .insts
            .iter()
            .find_map(|&iid| match &ir.insts[iid.index()].op {
                Op::Call { args, .. } => Some(args.as_slice()),
                _ => None,
            })
            .expect("Callargs2 in H_inner");
        assert_eq!(inner_call_args.len(), 2);
        let ValueDef::Inst(v0_def) = ir.values[inner_call_args[0].index()].def else {
            panic!(
                "{fn_name}: expected LoadConst(99) for v0 in H_inner, got {:?}",
                ir.values[inner_call_args[0].index()]
            );
        };
        let Op::LoadConst(v0_cid) = ir.insts[v0_def.index()].op else {
            panic!("{fn_name}: expected LoadConst(99)");
        };
        assert_eq!(ir.consts.get(v0_cid), Some(&Const::number(99.0)));
        assert_eq!(
            inner_call_args[1], func_obj_val,
            "{fn_name}: H_inner must read the dominating AsyncFunctionEnter ValueId"
        );

        // Outer handler has 2 Exceptional preds (outer `callarg0` + `H_inner`),
        // yet ZERO `Op::Phi`s: both `v0` (`99`) and `v1` (`funcObj`) collapse!
        let outer_blk = &ir.blocks[h_outer.index()];
        assert_eq!(
            outer_blk.preds.len(),
            2,
            "{fn_name}: outer handler receives Exceptional edges from outer try and H_inner"
        );
        assert!(
            !outer_blk
                .insts
                .iter()
                .any(|&iid| ir.insts[iid.index()].op.is_phi()),
            "{fn_name}: outer handler must have zero Op::Phi on v0 or v1 (funcObj)"
        );
        let outer_call_args = outer_blk
            .insts
            .iter()
            .find_map(|&iid| match &ir.insts[iid.index()].op {
                Op::Call { args, .. } => Some(args.as_slice()),
                _ => None,
            })
            .expect("Callarg1 in H_outer");
        assert_eq!(outer_call_args, &[inner_call_args[0]]);
        let (rej_funcobj, rej_val) = outer_blk
            .insts
            .iter()
            .find_map(|&iid| match ir.insts[iid.index()].op {
                Op::AsyncReject { funcobj, value } => Some((funcobj, value)),
                _ => None,
            })
            .expect("AsyncReject in H_outer");
        assert_eq!(
            rej_funcobj, func_obj_val,
            "{fn_name}: H_outer AsyncReject funcobj must collapse directly to AsyncFunctionEnter"
        );
        assert_eq!(rej_val, outer_exc);
    }
}

#[test]
fn issue_100b_pruning_all_non_throwing_exceptional_edges_eliminates_empty_phi() {
    use erek_abc_isa::Label;

    // Legacy `0.0.0.2` fixture where TWO protected blocks inside `TryRegion`
    // write differing values (`v0 = 10` vs `v0 = 20`) and each execute
    // `DeprecatedLdmodulevar(eid, Imm(1))` (`!cannot_throw_ir` pre-SSA, so
    // `SsaBuilder` emits a 2-entry `Op::Phi(10, 20)` at handler `H`, but
    // `Op::LoadModuleVar { kind: Local }` has `may_throw == false` post-SSA):
    // `prune_non_throwing_exceptional_edges` strips BOTH `Exceptional` edges,
    // replaces the emptied `Op::Phi` with the lexical-dominator value (`v0 = 7`
    // before `try`), and removes the empty `Op::Phi` cleanly (`verify_module` OK!).
    let mut strings = erek_abc_file::StringPool::default();
    let desc = strings.get_or_intern("LLegacyTwoBranchPruned;");
    let mname = strings.get_or_intern("f");
    let mod_sym = strings.get_or_intern("local_slot");
    let method = erek_abc_file::Method {
        name: mname,
        offset: 0x100,
        access_flags: AccessFlags::PUBLIC | AccessFlags::STATIC,
        function_kind: erek_abc_file::FunctionKind::Function,
        source_lang: SourceLang::EcmaScript,
        is_external: false,
        return_type: None,
        arg_types: Vec::new(),
        body: Some(erek_abc_file::MethodBody {
            num_vregs: 1,
            num_args: 1,
            code: erek_abc_file::MethodCode::Decoded(vec![
                Bytecode::Ldai(Imm(7)),                               // 0: v0 = 7 before try
                Bytecode::Sta(Reg(0)),                                // 1
                Bytecode::Lda(Reg(1)),                                // 2: cond = arg0
                Bytecode::Jeqz(Label(8)),                             // 3
                Bytecode::Ldai(Imm(10)), // 4: try arm A [4..8) -> v0 = 10
                Bytecode::Sta(Reg(0)),   // 5
                Bytecode::DeprecatedLdmodulevar(EntityId(0), Imm(1)), // 6: Local (may_throw == false)
                Bytecode::Return,                                     // 7
                Bytecode::Ldai(Imm(20)), // 8: try arm B [8..12) -> v0 = 20
                Bytecode::Sta(Reg(0)),   // 9
                Bytecode::DeprecatedLdmodulevar(EntityId(0), Imm(1)), // 10: Local (may_throw == false)
                Bytecode::Return,                                     // 11
                Bytecode::Lda(Reg(0)),                                // 12: handler H [12..14)
                Bytecode::Return,                                     // 13
            ]),
            entities: std::collections::HashMap::from([(
                (erek_abc_isa::EntityKind::StringId, 0),
                erek_abc_file::EntityRef::string(mod_sym),
            )])
            .into(),
            try_blocks: vec![erek_abc_file::TryBlock {
                start: 4,
                len: 8,
                catches: vec![erek_abc_file::CatchBlock {
                    type_class: None,
                    handler: 12,
                    len: 2,
                }],
            }],
            ic_size: None,
        }),
        annotations: Default::default(),
        param_annotations: Default::default(),
        debug: None,
    };
    let cls = erek_abc_file::Class {
        descriptor: desc,
        name: desc,
        access_flags: AccessFlags::PUBLIC,
        source_lang: SourceLang::EcmaScript,
        source_file: None,
        is_external: false,
        super_class: None,
        interfaces: Vec::new(),
        methods: vec![method],
        fields: Vec::new(),
        annotations: Default::default(),
    };
    let file = erek_abc_file::File {
        version: erek_abc_file::Version::new(0, 0, 0, 2),
        checksum: 0,
        size: 0,
        file_type: erek_abc_file::FileType::Dynamic,
        strings,
        classes: [(desc, cls)].into_iter().collect(),
        literal_arrays: Vec::new(),
        literal_array_header_offsets: Vec::new(),
    };

    let ir = lift_file(&file).expect("lift two-branch non-throwing DeprecatedLdmodulevar try");
    verify_clean(&ir);

    let f = &ir.functions[0];
    assert_eq!(f.try_regions.len(), 1);
    let h = f.try_regions[0].catches[0].handler;
    let h_blk = &ir.blocks[h.index()];
    assert!(
        h_blk.preds.is_empty(),
        "both non-throwing Exceptional edges must be pruned"
    );
    assert!(
        !h_blk
            .insts
            .iter()
            .any(|&iid| ir.insts[iid.index()].op.is_phi()),
        "emptied 2-arm Op::Phi must be eliminated from handler block"
    );
    let Op::Return {
        value: Some(ret_val),
    } = ir.insts[h_blk.insts.last().unwrap().index()].op
    else {
        panic!("expected Return(v0) in handler");
    };
    let ValueDef::Inst(def_iid) = ir.values[ret_val.index()].def else {
        panic!(
            "expected LoadConst(7) in handler return, got {:?}",
            ir.values[ret_val.index()]
        );
    };
    let Op::LoadConst(cid) = ir.insts[def_iid.index()].op else {
        panic!("expected LoadConst(7)");
    };
    assert_eq!(ir.consts.get(cid), Some(&Const::number(7.0)));
}

// ─── Stage 0 (`#107`): `lhs OP rhs` normalization, `EnvBase::Current`, roles & `FrameAbi` ───

#[test]
fn stage0_sub2_and_less_normalize_vreg_op_acc_to_lhs_op_rhs_preserving_unsealed_value_ids() {
    // 1. Straight-line `a - b` and `a < b`:
    //    `num_vregs = 1` => `params[2] = a` (`Reg(3)`), `params[3] = b` (`Reg(4)`):
    //    `lda v4` (`acc = b`); `sub2 0, v3` (`v3 - acc = a - b`) -> `lhs = a`, `rhs = b`.
    //    `lda v4` (`acc = b`); `less 0, v3` (`v3 < acc = a < b`) -> `lhs = a`, `rhs = b`.
    let file = build(|b| {
        b.set_api(12, "");
        let cls = b.add_global_class();
        let proto = b.create_proto(Type::Void, &[]);
        let (code, _) = encode_bytecodes(&[
            Bytecode::Lda(Reg(4)),
            Bytecode::Sub2(Imm(0), Reg(3)),
            Bytecode::Sta(Reg(0)),
            Bytecode::Lda(Reg(4)),
            Bytecode::Less(Imm(0), Reg(3)),
            Bytecode::Add2(Imm(0), Reg(0)),
            Bytecode::Return,
        ])
        .unwrap();
        b.class_add_method(cls, "sub_and_cmp", proto, AccessFlags::STATIC, &code, 1, 5);
    });
    let m = lift_file(&file).expect("lift sub_and_cmp");
    verify_clean(&m);
    let f = &m.functions[0];
    let param_a = f.params[2];
    let param_b = f.params[3];
    let ops: Vec<&Op> = m.blocks[f.blocks[0].index()]
        .insts
        .iter()
        .map(|&iid| &m.insts[iid.index()].op)
        .collect();
    assert!(
        ops.contains(&&Op::BinaryOp {
            op: erek_ir::BinOp::Sub,
            lhs: param_a,
            rhs: param_b,
        }),
        "Sub2(v3) with acc=v4 must lift to BinaryOp::Sub {{ lhs: a, rhs: b }}, got {ops:?}"
    );
    assert!(
        ops.contains(&&Op::Compare {
            op: erek_ir::CmpOp::Less,
            lhs: param_a,
            rhs: param_b,
        }),
        "Less(v3) with acc=v4 must lift to Compare::Less {{ lhs: a, rhs: b }}, got {ops:?}"
    );

    // 2. Unsealed loop header: `acc` is read BEFORE `vreg` so `rhs` (`acc` phi)
    //    receives the lower `ValueId` and `lhs` (`vreg` phi) receives `rhs + 1`.
    //    [0] lda v3          // acc = params[2]
    //    [1] sta v0          // v0 = params[2]
    //    [2] lda v4          // acc = params[3] (before loop header)
    //    [3] sub2 0, v0      // loop header (target of jnez Label(3)):
    //                        //   unsealed header reads `acc` FIRST (phi_acc), then `v0` (phi_v0)!
    //    [4] sta v0          // v0 = v0 - acc (both v0 and acc join with sub_res across back-edge)
    //    [5] jnez 3          // back-edge to instruction [3]
    //    [6] return
    let loop_file = build(|b| {
        b.set_api(12, "");
        let cls = b.add_global_class();
        let proto = b.create_proto(Type::Void, &[]);
        let (code, _) = encode_bytecodes(&[
            Bytecode::Lda(Reg(3)),
            Bytecode::Sta(Reg(0)),
            Bytecode::Lda(Reg(4)),
            Bytecode::Sub2(Imm(0), Reg(0)),
            Bytecode::Sta(Reg(0)),
            Bytecode::Jnez(erek_abc_isa::Label(3)),
            Bytecode::Return,
        ])
        .unwrap();
        b.class_add_method(cls, "loop_sub", proto, AccessFlags::STATIC, &code, 1, 5);
    });
    let lm = lift_file(&loop_file).expect("lift loop_sub");
    verify_clean(&lm);
    let lf = &lm.functions[0];
    let hdr_bb = lf.blocks[1];
    let sub_op = lm.blocks[hdr_bb.index()]
        .insts
        .iter()
        .map(|&iid| &lm.insts[iid.index()].op)
        .find(|op| {
            matches!(
                op,
                Op::BinaryOp {
                    op: erek_ir::BinOp::Sub,
                    ..
                }
            )
        })
        .expect("loop Sub2");
    let Op::BinaryOp {
        lhs: phi_v0,
        rhs: phi_acc,
        ..
    } = *sub_op
    else {
        unreachable!()
    };
    assert_eq!(
        phi_acc.raw() + 1,
        phi_v0.raw(),
        "unsealed loop header must allocate acc phi ({phi_acc:?}) immediately before vreg phi ({phi_v0:?})"
    );
}

#[test]
fn stage0_static_arkts_and_dynamic_frame_abi_roles_modifiers_and_env_base() {
    // 1. Static ArkTS (`0.1.0.7`, `FileType::Static`) static vs instance `FrameAbi`.
    let mut s_static = erek_abc_file::StringPool::new();
    let ark_cls_desc = s_static.get_or_intern("LPkg/ArkWidget;");
    let m_static_name = s_static.get_or_intern("staticCompute");
    let m_inst_name = s_static.get_or_intern("render");
    let ark_cls = erek_abc_file::Class {
        descriptor: ark_cls_desc,
        name: ark_cls_desc,
        access_flags: AccessFlags::PUBLIC,
        source_lang: SourceLang::ArkTs,
        source_file: None,
        is_external: false,
        super_class: None,
        interfaces: Vec::new(),
        methods: vec![
            erek_abc_file::Method {
                name: m_static_name,
                offset: 0,
                access_flags: AccessFlags::PUBLIC | AccessFlags::STATIC,
                function_kind: erek_abc_file::FunctionKind::None,
                source_lang: SourceLang::ArkTs,
                is_external: false,
                return_type: None,
                arg_types: vec![Type::I32],
                body: Some(erek_abc_file::MethodBody {
                    num_vregs: 0,
                    num_args: 1,
                    code: erek_abc_file::MethodCode::Decoded(vec![
                        Bytecode::Ldthis,
                        Bytecode::Return,
                    ]),
                    entities: erek_abc_file::MethodEntities::new(),
                    try_blocks: Vec::new(),
                    ic_size: None,
                }),
                annotations: Default::default(),
                param_annotations: Default::default(),
                debug: None,
            },
            erek_abc_file::Method {
                name: m_inst_name,
                offset: 0,
                access_flags: AccessFlags::PUBLIC,
                function_kind: erek_abc_file::FunctionKind::None,
                source_lang: SourceLang::ArkTs,
                is_external: false,
                return_type: None,
                arg_types: vec![Type::Reference(ark_cls_desc), Type::I32],
                body: Some(erek_abc_file::MethodBody {
                    num_vregs: 0,
                    num_args: 2,
                    code: erek_abc_file::MethodCode::Decoded(vec![
                        Bytecode::Ldthis,
                        Bytecode::Return,
                    ]),
                    entities: erek_abc_file::MethodEntities::new(),
                    try_blocks: Vec::new(),
                    ic_size: None,
                }),
                annotations: Default::default(),
                param_annotations: Default::default(),
                debug: None,
            },
        ],
        fields: Vec::new(),
        annotations: Default::default(),
    };
    let static_file = erek_abc_file::File {
        version: erek_abc_file::Version::new(0, 1, 0, 7),
        checksum: 0,
        size: 0,
        file_type: erek_abc_file::FileType::Static,
        strings: s_static,
        classes: [(ark_cls_desc, ark_cls)].into_iter().collect(),
        literal_arrays: Vec::new(),
        literal_array_header_offsets: Vec::new(),
    };
    let sm = lift_file(&static_file).expect("lift StaticArkTS model");
    verify_clean(&sm);
    assert_eq!(sm.dialect, erek_ir::Dialect::StaticArkTS);
    assert_eq!(sm.classes[0].role, erek_ir::ClassRole::Normal);
    let f_static = &sm.functions[0];
    assert_eq!(f_static.dialect, erek_ir::Dialect::StaticArkTS);
    assert_eq!(
        f_static.frame_abi,
        erek_ir::FrameAbi::for_static_arkts(true)
    );
    assert_eq!(erek_ir::this_param_index(&sm, f_static), None);

    let f_inst = &sm.functions[1];
    assert_eq!(f_inst.dialect, erek_ir::Dialect::StaticArkTS);
    assert_eq!(f_inst.frame_abi, erek_ir::FrameAbi::for_static_arkts(false));
    assert_eq!(erek_ir::this_param_index(&sm, f_inst), Some(0));

    // 2. Dynamic EcmaScript: `NewLexEnvWithName` + `DefineFunc` `EnvBase::Current` + `I32`/`U8` `callType`.
    let dyn_file = build(|b| {
        b.set_api(12, "");
        let cls = b.add_global_class();
        let proto = b.create_proto(Type::Void, &[]);
        let (inner_code, _) = encode_bytecodes(&[Bytecode::Returnundefined]).unwrap();
        let inner_m =
            b.class_add_method(cls, "inner", proto, AccessFlags::STATIC, &inner_code, 0, 3);

        let ann_cls = b.add_class("L_ESCallTypeAnnotation;");
        b.class_set_access_flags(ann_cls, AccessFlags::PUBLIC | AccessFlags::ANNOTATION);
        let ct_elem = b.add_string("callType");
        let ann_i32 = b.create_annotation(
            ann_cls,
            &[erek_abc_file::AnnotationElemDef {
                name: ct_elem,
                tag: b'6', // I32 scalar element (-1 -> all bits 1)
                value: (-1i32) as u32,
            }],
        );
        b.method_add_annotation(inner_m, ann_i32);

        let scope_la = b.add_literal_array("scope_names_la");
        let vname = b.add_string("captured");
        b.literal_array_add_string(scope_la, vname);

        let (outer_code, offsets) = encode_bytecodes(&[
            Bytecode::Newlexenvwithname(Imm(1), PLACEHOLDER),
            Bytecode::Definefunc(Imm(0), PLACEHOLDER, Imm(0)),
            Bytecode::Return,
        ])
        .unwrap();
        let outer_m = b.class_add_method(
            cls,
            "func_main_0",
            proto,
            AccessFlags::STATIC,
            &outer_code,
            0,
            3,
        );
        b.relocate_code_id(
            outer_m,
            offsets[0],
            0,
            erek_abc_file::CodeEntity::LiteralArray(scope_la),
        )
        .unwrap();
        b.relocate_code_id(
            outer_m,
            offsets[1],
            0,
            erek_abc_file::CodeEntity::Method(inner_m),
        )
        .unwrap();
    });
    let dm = lift_file(&dyn_file).expect("lift dynamic env_base + callType I32");
    verify_clean(&dm);
    let inner_fn = dm
        .functions
        .iter()
        .find(|f| resolve(&dm, f.name) == "inner")
        .unwrap();
    assert_eq!(
        inner_fn.frame_abi,
        erek_ir::FrameAbi::from_call_type_bits(u32::MAX)
    );
    let outer_fn = dm
        .functions
        .iter()
        .find(|f| resolve(&dm, f.name) == "func_main_0")
        .unwrap();
    assert_eq!(outer_fn.role, erek_ir::FuncRole::ModuleInit);
    let outer_ops: Vec<&Op> = dm.blocks[outer_fn.blocks[0].index()]
        .insts
        .iter()
        .map(|&iid| &dm.insts[iid.index()].op)
        .collect();
    assert!(outer_ops.iter().any(|op| matches!(
        op,
        Op::NewLexEnvWithName {
            parent: erek_ir::EnvBase::Current,
            num_vars: 1,
            ..
        }
    )));
    assert!(outer_ops.iter().any(|op| matches!(
        op,
        Op::DefineFunc {
            env: erek_ir::EnvBase::Current,
            length: 0,
            ..
        }
    )));
}
