//! Module-level reference integrity, class-method bijection, field/annotation/debug
//! table bounds, constant-pool shapes, diagnostic formatting, and Quick Start
//! verification tests.

use super::*;

#[test]
fn verify_module_covers_all_funcs() {
    let mut m = mk_module();
    let f1 = add_func(&mut m);
    let e1 = entry_of(&m, f1);
    emit_void(&mut m, e1, Op::Return { value: None });
    let f2 = add_func(&mut m);
    let e2 = entry_of(&m, f2);
    emit_void(&mut m, e2, Op::Return { value: None });

    let r = verify_module(&m);
    assert!(r.is_ok(), "got: {:?}", r.errors);
}

// ── Module-level reference integrity & class-method bijection ────────────

#[test]
fn class_super_and_interface_out_of_range_are_errors() {
    let (mut m, _f) = minimal_func_module();
    let bogus_super = ClassId::new(99);
    let bogus_iface = ClassId::new(98);
    m.classes[0].super_class = Some(bogus_super);
    m.classes[0].interfaces.push(bogus_iface);
    let r = verify_module(&m);
    expect_error(
        &r,
        |k| matches!(k, VerifyErrorKind::ClassOutOfRange(c) if *c == bogus_super),
        "ClassOutOfRange(super)",
    );
    let e = expect_error(
        &r,
        |k| matches!(k, VerifyErrorKind::ClassOutOfRange(c) if *c == bogus_iface),
        "ClassOutOfRange(interface)",
    );
    assert_eq!(
        format!("{e}"),
        format!("verify error: class {bogus_iface} is outside the class table")
    );
}

#[test]
fn class_method_out_of_range_is_error() {
    let (mut m, _f) = minimal_func_module();
    let bogus = FuncId::new(99);
    m.classes[0].methods.push(bogus);
    let r = verify_module(&m);
    let e = expect_error(
        &r,
        |k| matches!(k, VerifyErrorKind::FuncOutOfRange(id) if *id == bogus),
        "FuncOutOfRange(class method)",
    );
    assert_eq!(
        format!("{e}"),
        format!("verify error: function {bogus} is outside the function table")
    );
}

#[test]
fn func_class_out_of_range_is_error() {
    let (mut m, _f) = minimal_func_module();
    let name = m.sym.intern("orphan");
    let bogus_class = ClassId::new(99);
    m.functions.push(FunctionData {
        class_id: bogus_class,
        is_external: true, // isolate from MissingBody
        ..FunctionData::new(ClassId::new(0), name, FunctionKind::Function)
    });
    let r = verify_module(&m);
    let e = expect_error(
        &r,
        |k| matches!(k, VerifyErrorKind::ClassOutOfRange(c) if *c == bogus_class),
        "ClassOutOfRange(func.class_id)",
    );
    assert_eq!(
        format!("{e}"),
        format!("verify error: class {bogus_class} is outside the class table")
    );
}

/// Const-pool `MethodRef` payloads are checked, including nested inside
/// `ObjectLiteral` and `ArrayLiteral` trees.
#[test]
fn const_method_ref_out_of_range_is_error() {
    let (mut m, _f) = minimal_func_module();
    let bogus_direct = FuncId::new(77);
    let bogus_nested = FuncId::new(78);
    let bogus_in_array = FuncId::new(79);
    m.consts.push(Const::method_ref(bogus_direct));
    let key = m.sym.intern("k");
    let k_cid = m.consts.push(Const::String(key));
    let nested_cid = m.consts.push(Const::method_ref(bogus_nested));
    m.consts.push(Const::ObjectLiteral {
        keys: vec![k_cid],
        values: vec![nested_cid],
    });
    let null_cid = m.consts.push(Const::Null);
    let arr_m_cid = m.consts.push(Const::method_ref(bogus_in_array));
    m.consts
        .push(Const::ArrayLiteral(vec![null_cid, arr_m_cid]));
    let r = verify_module(&m);
    expect_error(
        &r,
        |k| matches!(k, VerifyErrorKind::FuncOutOfRange(id) if *id == bogus_direct),
        "FuncOutOfRange(direct const)",
    );
    expect_error(
        &r,
        |k| matches!(k, VerifyErrorKind::FuncOutOfRange(id) if *id == bogus_nested),
        "FuncOutOfRange(nested const)",
    );
    expect_error(
        &r,
        |k| matches!(k, VerifyErrorKind::FuncOutOfRange(id) if *id == bogus_in_array),
        "FuncOutOfRange(array const)",
    );
}

/// Valid shapes: a class with a super class and interfaces verifies clean.
#[test]
fn valid_super_class_and_interfaces_pass() {
    let (mut m, _f) = minimal_func_module();
    m.classes[0].super_class = Some(ClassId::new(0)); // self
    m.classes[0].interfaces.push(ClassId::new(0));
    let r = verify_module(&m);
    assert!(
        r.is_ok(),
        "valid super/interfaces must pass: {:?}",
        r.errors
    );
}

#[test]
fn detached_inst_value_class_methods_bijection_debug_and_const_shapes_are_checked() {
    use crate::function::{ColumnEntry, DebugData, LineEntry, LocalName, LocalScope};
    use crate::module::Annotation;

    // 1. Detached `ValueDef::Inst` (instruction in arena with `block = entry`,
    //    but unlinked from `entry.insts`) MUST be rejected!
    let (mut m1, f1) = minimal_func_module();
    let e1 = entry_of(&m1, f1);
    let c1 = m1.consts.push(Const::number(42.0));
    let detached_iid = InstId::new(m1.insts.len() as u32);
    let detached_val = ValueId::new(m1.values.len() as u32);
    m1.values.push(Value {
        def: ValueDef::Inst(detached_iid),
        ty: Ty::Any,
    });
    m1.insts.push(Inst {
        op: Op::LoadConst(c1),
        result: Some(detached_val),
        block: e1,
        loc: None,
    });
    m1.block_mut(e1).unwrap().insts.clear();
    emit_void(
        &mut m1,
        e1,
        Op::Return {
            value: Some(detached_val),
        },
    );
    let r1 = verify_func(&m1, f1);
    expect_error(
        &r1,
        |k| matches!(k, VerifyErrorKind::ForeignValue(v) if *v == detached_val),
        "ForeignValue(detached inst)",
    );

    // 2. ClassData::methods <-> FunctionData::class_id bijection, AnnValue::Field,
    //    ExternalFunctionHasBody, DebugData InstIds, and Const payload shapes.
    let (mut m2, f2) = minimal_func_module();
    let e2 = entry_of(&m2, f2);
    let sym = m2.sym.intern("x");
    m2.classes.push(ClassData::new(sym, sym)); // ClassId(1)

    // Duplicate method + owner mismatch (`f2` has `class_id == ClassId(0)`, also listed in `ClassId(1)`).
    m2.classes[1].methods.push(f2);

    // Unlisted method (`f_unlisted` has `class_id == ClassId(1)`, not in `classes[1].methods`)
    // AND is external with non-empty blocks (`ExternalFunctionHasBody`).
    let f_unlisted = FuncId::new(m2.functions.len() as u32);
    let b_ext = BlockId::new(m2.blocks.len() as u32);
    m2.blocks.push(Block::default());
    emit_void(&mut m2, b_ext, Op::Return { value: None });
    let mut ext_fd = FunctionData::new(ClassId::new(1), sym, FunctionKind::Function);
    ext_fd.is_external = true;
    ext_fd.blocks.push(b_ext);
    m2.functions.push(ext_fd);

    // AnnValue::Field out of range on `ClassId(0)` (`0` fields).
    m2.classes[0].annotations.push(Annotation {
        class: ClassId::new(0),
        elements: vec![(sym, AnnValue::Field(ClassId::new(0), FieldId::new(3)))],
    });

    // DebugData referencing an instruction of `f_unlisted` (foreign to `f2`) + out-of-arena InstId.
    let foreign_iid = m2.block(b_ext).unwrap().insts[0];
    m2.func_mut(f2).unwrap().debug = Some(DebugData {
        line_table: vec![LineEntry {
            inst: foreign_iid,
            line: 1,
        }],
        column_table: vec![ColumnEntry {
            inst: InstId::new(9999),
            column: 1,
        }],
        local_names: vec![LocalName {
            name: sym,
            ty: None,
            scope: Some(LocalScope {
                start: foreign_iid,
                end: foreign_iid,
            }),
        }],
        ..DebugData::default()
    });

    // InvalidConstShape: LiteralBufferRef pointing to scalar + AllocObject pointing to scalar + LoadConst of ArrayLiteral.
    let c_scalar = m2.consts.push(Const::Null);
    let c_bad_bref = m2.consts.push(Const::LiteralBufferRef(c_scalar));
    let c_arr = m2.consts.push_array(vec![c_scalar]);
    m2.block_mut(e2).unwrap().insts.clear();
    let _ = emit(&mut m2, e2, Op::AllocObject { shape: c_scalar });
    let _ = emit(&mut m2, e2, Op::LoadConst(c_arr));
    emit_void(&mut m2, e2, Op::Return { value: None });

    let r2 = verify_module(&m2);
    expect_error(
        &r2,
        |k| matches!(k, VerifyErrorKind::DuplicateClassMethod(id) if *id == f2),
        "DuplicateClassMethod",
    );
    expect_error(
        &r2,
        |k| {
            matches!(
                k,
                VerifyErrorKind::ClassMethodOwnerMismatch {
                    class,
                    func,
                    actual_class,
                } if *class == ClassId::new(1) && *func == f2 && *actual_class == ClassId::new(0)
            )
        },
        "ClassMethodOwnerMismatch",
    );
    expect_error(
        &r2,
        |k| {
            matches!(
                k,
                VerifyErrorKind::UnlistedClassMethod { class, func }
                    if *class == ClassId::new(1) && *func == f_unlisted
            )
        },
        "UnlistedClassMethod",
    );
    expect_error(
        &r2,
        |k| matches!(k, VerifyErrorKind::ExternalFunctionHasBody),
        "ExternalFunctionHasBody",
    );
    expect_error(
        &r2,
        |k| {
            matches!(
                k,
                VerifyErrorKind::FieldOutOfRange { class, field }
                    if *class == ClassId::new(0) && *field == FieldId::new(3)
            )
        },
        "FieldOutOfRange",
    );
    assert!(has_error(&r2, |k| {
        matches!(k, VerifyErrorKind::DebugInstNotInFunc(id) if *id == foreign_iid)
    }));
    assert!(has_error(&r2, |k| {
        matches!(k, VerifyErrorKind::InstOutOfArena(id) if *id == InstId::new(9999))
    }));
    expect_error(
        &r2,
        |k| matches!(k, VerifyErrorKind::InvalidConstShape { const_id, .. } if *const_id == c_bad_bref),
        "InvalidConstShape(LiteralBufferRef)",
    );
    expect_error(
        &r2,
        |k| matches!(k, VerifyErrorKind::InvalidConstShape { const_id, .. } if *const_id == c_scalar),
        "InvalidConstShape(AllocObject)",
    );
    expect_error(
        &r2,
        |k| matches!(k, VerifyErrorKind::InvalidConstShape { const_id, .. } if *const_id == c_arr),
        "InvalidConstShape(LoadConst)",
    );
}

// ── Diagnostic Display + Error::source() & Quick Start smoke ─────────────

#[test]
fn error_and_warning_display_cover_all_location_combos() {
    let kind = || VerifyErrorKind::MissingTerminator;
    let combos = [
        (
            None,
            None,
            None,
            "verify error: block does not end with a terminator",
        ),
        (
            Some(FuncId::new(1)),
            None,
            None,
            "verify error in FuncId(1): block does not end with a terminator",
        ),
        (
            Some(FuncId::new(1)),
            Some(BlockId::new(2)),
            None,
            "verify error in FuncId(1) BlockId(2): block does not end with a terminator",
        ),
        (
            Some(FuncId::new(1)),
            Some(BlockId::new(2)),
            Some(InstId::new(3)),
            "verify error in FuncId(1) BlockId(2) InstId(3): block does not end with a terminator",
        ),
    ];
    for (func, block, inst, want) in combos {
        let e = VerifyError {
            func,
            block,
            inst,
            kind: kind(),
        };
        assert_eq!(format!("{e}"), want);
        assert_eq!(
            format!("{}", std::error::Error::source(&e).unwrap()),
            "block does not end with a terminator"
        );
    }

    let w_combos = [
        (
            None,
            None,
            None,
            "verify warning: handler phi joins 2 distinct values across exceptional edges — imprecise join; passes must NOT constant-fold it (N38)",
        ),
        (
            Some(FuncId::new(1)),
            Some(BlockId::new(4)),
            Some(InstId::new(5)),
            "verify warning in FuncId(1) BlockId(4) InstId(5): handler phi joins 2 distinct values across exceptional edges — imprecise join; passes must NOT constant-fold it (N38)",
        ),
    ];
    for (func, block, inst, want) in w_combos {
        let w = VerifyWarning {
            func,
            block,
            inst,
            kind: VerifyWarningKind::HandlerPhiImpreciseJoin {
                handler: BlockId::new(4),
                count: 2,
            },
        };
        assert_eq!(format!("{w}"), want);
        assert!(std::error::Error::source(&w).is_some());
    }
}

#[test]
fn readme_quick_start_module_verifies_clean() {
    let mut module = Module::new();
    let desc = module.sym.intern("LMain;");
    module.classes.push(ClassData::new(desc, desc));

    let fname = module.sym.intern("add");
    let entry = BlockId::new(0);
    module.blocks.push(Block::default());

    let mut func = FunctionData::new(ClassId::new(0), fname, FunctionKind::Function);
    func.blocks.push(entry);
    for idx in 0..5u16 {
        let vid = ValueId::new(module.values.len() as u32);
        module.values.push(Value {
            def: ValueDef::Param(idx),
            ty: Ty::Any,
        });
        func.params.push(vid);
    }
    let (a, b) = (func.params[3], func.params[4]);
    module.functions.push(func);
    module.classes[0].methods.push(FuncId::new(0));

    let sum_inst = InstId::new(0);
    let sum_val = ValueId::new(module.values.len() as u32);
    module.values.push(Value {
        def: ValueDef::Inst(sum_inst),
        ty: Ty::Any,
    });
    module.insts.push(Inst {
        op: Op::BinaryOp {
            op: BinOp::Add,
            lhs: a,
            rhs: b,
        },
        result: Some(sum_val),
        block: entry,
        loc: None,
    });
    let ret_inst = InstId::new(1);
    module.insts.push(Inst {
        op: Op::Return {
            value: Some(sum_val),
        },
        result: None,
        block: entry,
        loc: None,
    });
    module.blocks[entry.index()]
        .insts
        .extend([sum_inst, ret_inst]);

    assert!(verify_module(&module).is_ok());
}

#[test]
fn module_records_esm_cjs_metro_and_owner_bijection_are_verified() {
    use crate::module::{EsModule, ModuleRecord, ModuleRecordKind, ModuleRequest};

    // 1. Valid Esm + Cjs + Metro records verify clean.
    let (mut m, f) = minimal_func_module();
    let esm_name = m.sym.intern("mod_esm");
    let cjs_name = m.sym.intern("mod_cjs");
    let metro_name = m.sym.intern("mod_metro");
    let spec = m.sym.intern("./dep");

    let esm_id = m.add_module_record(ModuleRecord {
        name: esm_name,
        owner_class: Some(ClassId::new(0)),
        entry_func: Some(f),
        kind: ModuleRecordKind::Esm(EsModule {
            imports: vec![ImportDecl::Namespace {
                local_name: esm_name,
                module_request: spec,
            }],
            exports: vec![ExportDecl::Star {
                module_request: spec,
            }],
            module_requests: vec![ModuleRequest {
                specifier: spec,
                lazy: false,
            }],
        }),
    });
    assert_eq!(m.classes[0].module_record, Some(esm_id));
    let _cjs_id = m.add_module_record(ModuleRecord {
        name: cjs_name,
        owner_class: None,
        entry_func: Some(f),
        kind: ModuleRecordKind::Cjs { module_id: Some(1) },
    });
    let _metro_id = m.add_module_record(ModuleRecord {
        name: metro_name,
        owner_class: None,
        entry_func: Some(f),
        kind: ModuleRecordKind::Metro { module_id: 2 },
    });
    let ok = verify_module(&m);
    assert!(
        ok.is_ok(),
        "valid module_records must pass: {:?}",
        ok.errors
    );

    // 2. Negative checks: out-of-range `ClassData::module_record`, `owner_class`,
    //    `entry_func`, `Sym` in Esm, and bidirectional ownership mismatches.
    let c1_sym = m.sym.intern("LCarrier1;");
    let mut c1 = ClassData::new(c1_sym, c1_sym);
    c1.module_record = Some(ModuleRecordId::new(777)); // ModuleRecordOutOfRange
    m.classes.push(c1);

    let c2_sym = m.sym.intern("LCarrier2;");
    let mut c2 = ClassData::new(c2_sym, c2_sym);
    c2.module_record = Some(ModuleRecordId::new(1)); // points at CJS record whose owner_class is None!
    m.classes.push(c2);

    // Record claiming ClassId(0) while ClassId(0) still points to `esm_id` (ModuleRecordId(0))!
    m.module_records.push(ModuleRecord {
        name: Sym::new(888),
        owner_class: Some(ClassId::new(0)),
        entry_func: Some(FuncId::new(999)),
        kind: ModuleRecordKind::Esm(EsModule {
            imports: Vec::new(),
            exports: Vec::new(),
            module_requests: vec![ModuleRequest {
                specifier: Sym::new(889),
                lazy: false,
            }],
        }),
    });
    // Record with out-of-range owner_class.
    m.module_records.push(ModuleRecord {
        name: metro_name,
        owner_class: Some(ClassId::new(555)),
        entry_func: None,
        kind: ModuleRecordKind::Metro { module_id: 99 },
    });

    let bad = verify_module(&m);
    expect_error(
        &bad,
        |k| matches!(k, VerifyErrorKind::ModuleRecordOutOfRange(id) if *id == ModuleRecordId::new(777)),
        "ModuleRecordOutOfRange",
    );
    expect_error(
        &bad,
        |k| {
            matches!(
                k,
                VerifyErrorKind::ModuleRecordOwnerMismatch {
                    class,
                    module_record,
                    class_record: Some(cr),
                    record_owner: None,
                } if *class == ClassId::new(2)
                    && *module_record == ModuleRecordId::new(1)
                    && *cr == ModuleRecordId::new(1)
            )
        },
        "ModuleRecordOwnerMismatch(class -> unowned record)",
    );
    expect_error(
        &bad,
        |k| {
            matches!(
                k,
                VerifyErrorKind::ModuleRecordOwnerMismatch {
                    class,
                    module_record,
                    class_record: Some(cr),
                    record_owner: Some(ro),
                } if *class == ClassId::new(0)
                    && *module_record == ModuleRecordId::new(3)
                    && *cr == esm_id
                    && *ro == ClassId::new(0)
            )
        },
        "ModuleRecordOwnerMismatch(duplicate record claiming class 0)",
    );
    expect_error(
        &bad,
        |k| matches!(k, VerifyErrorKind::ClassOutOfRange(id) if *id == ClassId::new(555)),
        "ClassOutOfRange(owner_class)",
    );
    expect_error(
        &bad,
        |k| matches!(k, VerifyErrorKind::FuncOutOfRange(id) if *id == FuncId::new(999)),
        "FuncOutOfRange(entry_func)",
    );
    expect_error(
        &bad,
        |k| matches!(k, VerifyErrorKind::SymOutOfRange(s) if *s == Sym::new(888)),
        "SymOutOfRange(rec.name)",
    );
    expect_error(
        &bad,
        |k| matches!(k, VerifyErrorKind::SymOutOfRange(s) if *s == Sym::new(889)),
        "SymOutOfRange(rec.kind.Esm)",
    );
}

#[test]
fn module_record_entry_class_mismatch_and_frame_abi_invariants_are_verified() {
    use crate::frame::FrameSlots;
    use crate::module::ModuleRecord;

    // 1. ModuleRecordEntryClassMismatch: owner_class != entry_func.class_id.
    let (mut m, f0) = minimal_func_module();
    let carrier_sym = m.sym.intern("LCarrierMod;");
    let carrier_cid = ClassId::new(m.classes.len() as u32);
    m.classes.push(ClassData::new(carrier_sym, carrier_sym));
    let rec_name = m.sym.intern("carrier_mod");
    // `f0` belongs to `ClassId(0)`, while `mrid` is owned by `carrier_cid` (`ClassId(1)`).
    let mrid = m.add_module_record(ModuleRecord {
        name: rec_name,
        owner_class: Some(carrier_cid),
        entry_func: Some(f0),
        kind: ModuleRecordKind::Cjs { module_id: Some(7) },
    });
    let r_mismatch = verify_module(&m);
    expect_error(
        &r_mismatch,
        |k| {
            matches!(
                k,
                VerifyErrorKind::ModuleRecordEntryClassMismatch {
                    module_record,
                    owner_class,
                    entry_func,
                    actual_class,
                } if *module_record == mrid
                    && *owner_class == carrier_cid
                    && *entry_func == f0
                    && *actual_class == ClassId::new(0)
            )
        },
        "ModuleRecordEntryClassMismatch",
    );

    // Moving `entry_func` to a function owned by `carrier_cid` resolves the error.
    let f_carrier_name = m.sym.intern("carrier_init");
    let f_carrier = FuncId::new(m.functions.len() as u32);
    let mut fd_carrier = FunctionData::new(carrier_cid, f_carrier_name, FunctionKind::Function);
    fd_carrier.is_external = true;
    m.functions.push(fd_carrier);
    m.classes[carrier_cid.index()].methods.push(f_carrier);
    m.module_record_mut(mrid).unwrap().entry_func = Some(f_carrier);
    let r_fixed = verify_module(&m);
    assert!(
        r_fixed.is_ok(),
        "matching entry_func.class_id must verify clean: {:?}",
        r_fixed.errors
    );

    // 2. InvalidFrameAbi positive cases:
    //    - DynamicEcma with DYNAMIC_DEFAULT, HERMES_DEFAULT, and from_call_type_bits(0)
    //    - StaticArkTS instance & static methods (even with `params: []`)
    let mut m_abi = mk_module();
    let n_dyn_h = m_abi.sym.intern("dyn_hermes");
    let n_dyn_zero = m_abi.sym.intern("dyn_zero");
    let n_st_inst = m_abi.sym.intern("st_inst");
    let n_st_stat = m_abi.sym.intern("st_stat");

    let mut fd_dyn_h = FunctionData::new(ClassId::new(0), n_dyn_h, FunctionKind::Function);
    fd_dyn_h.is_external = true;
    fd_dyn_h.frame_abi = FrameAbi::HERMES_DEFAULT;

    let mut fd_dyn_zero = FunctionData::new(ClassId::new(0), n_dyn_zero, FunctionKind::Function);
    fd_dyn_zero.is_external = true;
    fd_dyn_zero.frame_abi = FrameAbi::from_call_type_bits(0);

    let mut fd_st_inst = FunctionData::with_dialect_and_modifiers(
        ClassId::new(0),
        n_st_inst,
        FunctionKind::Function,
        Dialect::StaticArkTS,
        Modifiers::PUBLIC,
    );
    fd_st_inst.is_external = true;

    let mut fd_st_stat = FunctionData::with_dialect_and_modifiers(
        ClassId::new(0),
        n_st_stat,
        FunctionKind::Function,
        Dialect::StaticArkTS,
        Modifiers::PUBLIC | Modifiers::STATIC,
    );
    fd_st_stat.is_external = true;

    for fd in [fd_dyn_h, fd_dyn_zero, fd_st_inst, fd_st_stat] {
        let fid = FuncId::new(m_abi.functions.len() as u32);
        m_abi.functions.push(fd);
        m_abi.classes[0].methods.push(fid);
    }
    let r_abi_ok = verify_module(&m_abi);
    assert!(
        r_abi_ok.is_ok(),
        "valid DynamicEcma & StaticArkTS FrameAbis must pass: {:?}",
        r_abi_ok.errors
    );

    // 3. InvalidFrameAbi negative cases:
    //    (a) `!explicit` with non-`DYNAMIC_DEFAULT` layout (`THIS_ONLY` / `NONE`)
    m_abi.functions[0].frame_abi = FrameAbi {
        slots: FrameSlots::THIS_ONLY,
        has_extra_argc: false,
        explicit: false,
    };
    let r_bad_a = verify_func(&m_abi, FuncId::new(0));
    expect_error(
        &r_bad_a,
        |k| {
            matches!(
                k,
                VerifyErrorKind::InvalidFrameAbi {
                    dialect: Dialect::DynamicEcma,
                    ..
                }
            )
        },
        "InvalidFrameAbi(non-explicit THIS_ONLY)",
    );

    //    (b1) `StaticArkTS` method carrying `DYNAMIC_DEFAULT`
    m_abi.functions[2].frame_abi = FrameAbi::DYNAMIC_DEFAULT;
    let r_bad_b1 = verify_func(&m_abi, FuncId::new(2));
    expect_error(
        &r_bad_b1,
        |k| {
            matches!(
                k,
                VerifyErrorKind::InvalidFrameAbi {
                    dialect: Dialect::StaticArkTS,
                    ..
                }
            )
        },
        "InvalidFrameAbi(StaticArkTS with DYNAMIC_DEFAULT)",
    );

    //    (b2) `StaticArkTS` method whose `STATIC` modifier disagrees with `frame_abi`,
    //         then repaired via `FunctionData::set_modifiers`.
    m_abi.functions[3].modifiers = Modifiers::PUBLIC; // still carriesSTATIC_STATIC frame_abi!
    let r_bad_b2 = verify_func(&m_abi, FuncId::new(3));
    expect_error(
        &r_bad_b2,
        |k| {
            matches!(
                k,
                VerifyErrorKind::InvalidFrameAbi {
                    dialect: Dialect::StaticArkTS,
                    ..
                }
            )
        },
        "InvalidFrameAbi(StaticArkTS modifier/frame_abi desync)",
    );
    m_abi.functions[3].set_modifiers(Modifiers::PUBLIC);
    assert!(verify_func(&m_abi, FuncId::new(3)).is_ok());
}
