//! Dynamic import `.ohpm` subpath targets and CJS/Metro `require` module linking.

use super::esm_and_merges::{add_exporting_record, add_importing_record};
use super::*;

#[test]
fn dynamic_import_ohpm_subpath_external_sdk_and_unresolved_star_isolation() {
    let mut m = Module::new();
    let s_grs_init = m.sym.intern("grsInit");
    let s_grs_req = m.sym.intern("@network/grs");
    let s_keep_sealed = m.sym.intern("keepSealed");
    let s_barrel_local = m.sym.intern("barrelLocal");
    let s_hilog = m.sym.intern("@ohos.hilog");
    let add_cls = |m: &mut Module, desc: &str, name: &str, esm: EsModule| {
        let d = m.sym.intern(desc);
        let n = m.sym.intern(name);
        let cid = ClassId::new(m.classes.len() as u32);
        m.classes.push(ClassData::new(d, n));
        set_esm_record(m, cid, esm);
    };
    add_cls(
        &mut m,
        "Lentry/src/main/ets/pages/Index;",
        "entry/src/main/ets/pages/Index",
        EsModule {
            imports: vec![ImportDecl::Regular {
                local_name: s_grs_init,
                import_name: s_grs_init,
                module_request: s_grs_req,
            }],
            exports: vec![ExportDecl::Local {
                local_name: s_keep_sealed,
                export_name: s_keep_sealed,
            }],
            module_requests: vec![ModuleRequest {
                specifier: s_grs_req,
                lazy: false,
            }],
        },
    );
    add_cls(
        &mut m,
        "Lpkg_modules/.ohpm/@network+grs@1.0.2/pkg_modules/@network/grs/src/main/ets/Index;",
        "pkg_modules/.ohpm/@network+grs@1.0.2/pkg_modules/@network/grs/src/main/ets/Index",
        EsModule {
            imports: Vec::new(),
            exports: vec![ExportDecl::Local {
                local_name: s_grs_init,
                export_name: s_grs_init,
            }],
            module_requests: Vec::new(),
        },
    );
    add_cls(
        &mut m,
        "Lentry/src/main/ets/Barrel;",
        "entry/src/main/ets/Barrel",
        EsModule {
            imports: Vec::new(),
            exports: vec![
                ExportDecl::Local {
                    local_name: s_barrel_local,
                    export_name: s_barrel_local,
                },
                ExportDecl::Star {
                    module_request: s_hilog,
                },
            ],
            module_requests: vec![ModuleRequest {
                specifier: s_hilog,
                lazy: false,
            }],
        },
    );

    let (_f_idx, b_idx, _) = push_fn_with_params(
        &mut m,
        ClassId::new(0),
        "func_main_0",
        FunctionKind::Function,
        3,
    );
    let c0 = m.consts.push(Const::Int32(1));
    let (_, v0) = emit_val(&mut m, b_idx, Op::LoadConst(c0));
    emit_void(
        &mut m,
        b_idx,
        Op::StoreModuleVar {
            index: 0,
            value: v0,
        },
    );
    for spec in [
        "@ohos:web.webview",
        "@ohos.multimedia.camera",
        "@network/grs/index",
        "../Barrel",
        "unbundled-third-party-pkg/sub",
    ] {
        let s = m.sym.intern(spec);
        let c = m.consts.push(Const::String(s));
        let (_, v) = emit_val(&mut m, b_idx, Op::LoadConst(c));
        let _ = emit_val(&mut m, b_idx, Op::DynamicImport { specifier: v });
    }
    emit_void(&mut m, b_idx, Op::Return { value: None });

    let (f_grs, b_grs, _) = push_fn_with_params(
        &mut m,
        ClassId::new(1),
        "func_main_0",
        FunctionKind::Function,
        3,
    );
    let (_, v_grs) = emit_val(&mut m, b_grs, Op::LoadConst(c0));
    emit_void(
        &mut m,
        b_grs,
        Op::StoreModuleVar {
            index: 0,
            value: v_grs,
        },
    );
    emit_void(&mut m, b_grs, Op::Return { value: None });

    let (_f_bar, b_bar, _) = push_fn_with_params(
        &mut m,
        ClassId::new(2),
        "func_main_0",
        FunctionKind::Function,
        3,
    );
    let (_, v_bar) = emit_val(&mut m, b_bar, Op::LoadConst(c0));
    emit_void(
        &mut m,
        b_bar,
        Op::StoreModuleVar {
            index: 0,
            value: v_bar,
        },
    );
    emit_void(&mut m, b_bar, Op::Return { value: None });

    let mut links = ModuleLinkTable::build_with_policy(&m, None, OHOS_SPECIFIER_POLICY);
    // Static import from OHPM `@network/grs` resolved cleanly to `ClassId(1)`.
    let ext = links.external_load(ClassId::new(0), 0).expect("resolved");
    assert!(!ext.unresolved_external);
    assert_eq!(
        ext.slots,
        vec![ModuleSlotRef {
            class_id: ClassId::new(1),
            slot: 0,
        }]
    );
    assert_eq!(links.stored_values(ext.slots[0]), &[(f_grs, v_grs)]);
    assert!(links.has_unresolved_star(ClassId::new(2)));

    // OHPM `@network/grs/index` and `../Barrel` mark ONLY `ClassId(1)` and `ClassId(2)`,
    // leaving `ClassId(0)` sealed despite `@ohos:*`, unbundled pkg, and `Barrel`'s `export *`!
    assert!(!links.is_module_slot_dynamically_imported(ModuleSlotRef {
        class_id: ClassId::new(0),
        slot: 0,
    }));
    assert!(links.is_module_slot_dynamically_imported(ModuleSlotRef {
        class_id: ClassId::new(1),
        slot: 0,
    }));
    assert!(links.is_module_slot_dynamically_imported(ModuleSlotRef {
        class_id: ClassId::new(2),
        slot: 0,
    }));

    // Non-constant `DynamicImport(param)` must still conservatively unseal all slots.
    let (_f_dyn, b_dyn, dyn_params) = push_fn_with_params(
        &mut m,
        ClassId::new(0),
        "dynLoader",
        FunctionKind::Function,
        4,
    );
    let _ = emit_val(
        &mut m,
        b_dyn,
        Op::DynamicImport {
            specifier: dyn_params[3],
        },
    );
    emit_void(&mut m, b_dyn, Op::Return { value: None });
    links.extend_appended(&m);
    assert!(links.has_unknown_dynamic_import());
    assert!(links.is_module_slot_dynamically_imported(ModuleSlotRef {
        class_id: ClassId::new(0),
        slot: 0,
    }));
}

#[test]
fn dynamic_import_targets_tracks_resolved_insts_across_build_and_extend_appended() {
    let mut m = Module::new();
    let s_exp = m.sym.intern("Widget");
    let add_cls = |m: &mut Module, desc: &str, name: &str, esm: EsModule| {
        let d = m.sym.intern(desc);
        let n = m.sym.intern(name);
        let cid = ClassId::new(m.classes.len() as u32);
        m.classes.push(ClassData::new(d, n));
        set_esm_record(m, cid, esm);
    };
    add_cls(
        &mut m,
        "Lentry/src/main/ets/Main;",
        "entry/src/main/ets/Main",
        EsModule::default(),
    );
    add_cls(
        &mut m,
        "Lpkg_modules/.ohpm/@hms-paf+ui-widget-base@1.0.0/pkg_modules/@hms-paf/ui-widget-base/src/main/ets/PafUiWidget;",
        "pkg_modules/.ohpm/@hms-paf+ui-widget-base@1.0.0/pkg_modules/@hms-paf/ui-widget-base/src/main/ets/PafUiWidget",
        EsModule {
            imports: Vec::new(),
            exports: vec![ExportDecl::Local {
                local_name: s_exp,
                export_name: s_exp,
            }],
            module_requests: Vec::new(),
        },
    );
    add_cls(
        &mut m,
        "Lentry/src/main/ets/Helper;",
        "entry/src/main/ets/Helper",
        EsModule {
            imports: Vec::new(),
            exports: vec![ExportDecl::Local {
                local_name: s_exp,
                export_name: s_exp,
            }],
            module_requests: Vec::new(),
        },
    );

    let (_f0, b0, _) = push_fn_with_params(
        &mut m,
        ClassId::new(0),
        "func_main_0",
        FunctionKind::Function,
        3,
    );
    let s_paf = m
        .sym
        .intern("@hms-paf/ui-widget-base/src/main/ets/PafUiWidget");
    let c_paf = m.consts.push(Const::String(s_paf));
    let (_, v_paf) = emit_val(&mut m, b0, Op::LoadConst(c_paf));
    let (di_paf, _) = emit_val(&mut m, b0, Op::DynamicImport { specifier: v_paf });

    let s_sdk = m.sym.intern("@ohos.hilog");
    let c_sdk = m.consts.push(Const::String(s_sdk));
    let (_, v_sdk) = emit_val(&mut m, b0, Op::LoadConst(c_sdk));
    let (di_sdk, _) = emit_val(&mut m, b0, Op::DynamicImport { specifier: v_sdk });
    emit_void(&mut m, b0, Op::Return { value: None });

    let mut links = ModuleLinkTable::build_with_policy(&m, None, OHOS_SPECIFIER_POLICY);
    assert!(!links.has_unknown_dynamic_import());
    assert_eq!(
        links.dynamic_import_targets(di_paf),
        Some(&[ClassId::new(1)][..])
    );
    assert_eq!(links.dynamic_import_targets(di_sdk), None);

    let (_f_ext, b_ext, ext_params) = push_fn_with_params(
        &mut m,
        ClassId::new(0),
        "lazyHelper",
        FunctionKind::Function,
        4,
    );
    let s_rel = m.sym.intern("./Helper");
    let c_rel = m.consts.push(Const::String(s_rel));
    let (_, v_rel) = emit_val(&mut m, b_ext, Op::LoadConst(c_rel));
    let (di_rel, _) = emit_val(&mut m, b_ext, Op::DynamicImport { specifier: v_rel });
    let (di_unk, _) = emit_val(
        &mut m,
        b_ext,
        Op::DynamicImport {
            specifier: ext_params[3],
        },
    );
    emit_void(&mut m, b_ext, Op::Return { value: None });

    links.extend_appended(&m);
    assert!(links.has_unknown_dynamic_import());
    assert_eq!(
        links.dynamic_import_targets(di_paf),
        Some(&[ClassId::new(1)][..])
    );
    assert_eq!(
        links.dynamic_import_targets(di_rel),
        Some(&[ClassId::new(2)][..])
    );
    assert_eq!(links.dynamic_import_targets(di_unk), None);
}

#[test]
fn cjs_and_metro_module_records_resolve_require_module_and_merge_cleanly() {
    use erek_analysis::callgraph::CallTargets;

    let mut m_cjs = Module::new();
    let d_glob = m_cjs.sym.intern("L_GLOBAL;");
    let n_glob = m_cjs.sym.intern("_GLOBAL");
    let mut g_cls = ClassData::new(d_glob, n_glob);
    g_cls.role = ClassRole::Global;
    m_cjs.classes.push(g_cls);

    let (f_cjs_math, b_math, _) = push_fn_with_params(
        &mut m_cjs,
        ClassId::new(0),
        "cjs_math",
        FunctionKind::Function,
        3,
    );
    emit_void(&mut m_cjs, b_math, Op::Return { value: None });

    let (f_cjs_entry, b_entry, entry_params) = push_fn_with_params(
        &mut m_cjs,
        ClassId::new(0),
        "cjs_entry",
        FunctionKind::Function,
        4,
    );
    let s_rel_math = m_cjs.sym.intern("./math");
    let c_rel_math = m_cjs.consts.push(Const::String(s_rel_math));
    let (_, v_rel_math) = emit_val(&mut m_cjs, b_entry, Op::LoadConst(c_rel_math));
    let (req_rel_iid, _) = emit_val(
        &mut m_cjs,
        b_entry,
        Op::RequireModule {
            specifier: v_rel_math,
        },
    );
    let c_id_10 = m_cjs.consts.push(Const::Int32(10));
    let (_, v_id_10) = emit_val(&mut m_cjs, b_entry, Op::LoadConst(c_id_10));
    let (req_id10_iid, _) = emit_val(
        &mut m_cjs,
        b_entry,
        Op::RequireModule { specifier: v_id_10 },
    );
    let (req_dyn_iid, _) = emit_val(
        &mut m_cjs,
        b_entry,
        Op::RequireModule {
            specifier: entry_params[3],
        },
    );
    emit_void(&mut m_cjs, b_entry, Op::Return { value: None });

    let n_math_rec = m_cjs.sym.intern("src/math.js");
    m_cjs.add_module_record(ModuleRecord {
        name: n_math_rec,
        owner_class: None,
        entry_func: Some(f_cjs_math),
        kind: ModuleRecordKind::Cjs {
            module_id: Some(10),
        },
    });
    let n_entry_rec = m_cjs.sym.intern("src/index.js");
    m_cjs.add_module_record(ModuleRecord {
        name: n_entry_rec,
        owner_class: None,
        entry_func: Some(f_cjs_entry),
        kind: ModuleRecordKind::Cjs { module_id: None },
    });
    assert!(verify_module(&m_cjs).errors.is_empty());

    let links_cjs = ModuleLinkTable::build(&m_cjs);
    assert_eq!(
        links_cjs.resolve_require_module(&m_cjs, Some(f_cjs_entry), v_rel_math),
        vec![f_cjs_math]
    );
    assert_eq!(
        links_cjs.resolve_require_module(&m_cjs, Some(f_cjs_entry), v_id_10),
        vec![f_cjs_math]
    );
    assert!(
        links_cjs
            .resolve_require_module(&m_cjs, Some(f_cjs_entry), entry_params[3])
            .is_empty()
    );

    let cg_cjs = CallGraph::build(&m_cjs);
    assert_eq!(cg_cjs.callees_of_call_at(req_rel_iid), &[f_cjs_math]);
    assert_eq!(cg_cjs.callees_of_call_at(req_id10_iid), &[f_cjs_math]);
    assert_eq!(
        cg_cjs.edge_at(req_dyn_iid).map(|e| &e.targets),
        Some(&CallTargets::UnknownCallees)
    );

    // Second bundle with a `Metro { module_id: 20 }` segment + owner class.
    let mut m_metro = Module::new();
    let d_seg = m_metro.sym.intern("Lmetro/seg20;");
    let n_seg = m_metro.sym.intern("metro/seg20.js");
    let mut seg_cls = ClassData::new(d_seg, n_seg);
    seg_cls.role = ClassRole::ModuleRecord;
    m_metro.classes.push(seg_cls);

    let (f_metro_20, b_m20, _) = push_fn_with_params(
        &mut m_metro,
        ClassId::new(0),
        "metro_factory_20",
        FunctionKind::Function,
        1,
    );
    let c_id_20 = m_metro.consts.push(Const::Number(20.0_f64.to_bits()));
    let (_, v_id_20) = emit_val(&mut m_metro, b_m20, Op::LoadConst(c_id_20));
    let _ = emit_val(
        &mut m_metro,
        b_m20,
        Op::RequireModule { specifier: v_id_20 },
    );
    emit_void(&mut m_metro, b_m20, Op::Return { value: None });
    m_metro.add_module_record(ModuleRecord {
        name: n_seg,
        owner_class: Some(ClassId::new(0)),
        entry_func: Some(f_metro_20),
        kind: ModuleRecordKind::Metro { module_id: 20 },
    });
    assert!(verify_module(&m_metro).errors.is_empty());

    // Merge `m_cjs` + `m_metro` and verify bidirectional `ClassData::module_record <-> owner_class`
    // and remapped `entry_func` pass `verify_module` with 0 errors!
    let merged = merge_ir_modules(&[("cjs_bundle", &m_cjs), ("metro_seg", &m_metro)]);
    let rep = verify_module(&merged);
    assert!(rep.errors.is_empty(), "verify errors: {:?}", rep.errors);
    assert_eq!(merged.module_records.len(), 3);

    let cg_merged = CallGraph::build(&merged);
    let remapped_metro_fid = FuncId::new(2);
    // Find the `RequireModule(20)` instruction in `remapped_metro_fid`.
    let metro_block = merged.func(remapped_metro_fid).unwrap().blocks[0];
    let metro_req_iid = merged
        .block(metro_block)
        .unwrap()
        .insts
        .iter()
        .copied()
        .find(|&iid| matches!(merged.inst(iid).unwrap().op, Op::RequireModule { .. }))
        .expect("RequireModule in merged metro factory");
    assert_eq!(
        cg_merged.callees_of_call_at(metro_req_iid),
        &[remapped_metro_fid]
    );
}

#[test]
fn require_module_resolves_decimal_string_id_and_esm_entry_func_by_bare_and_record_name() {
    use erek_analysis::callgraph::CallTargets;

    let mut m = Module::new();
    let dg = m.sym.intern("L_GLOBAL;");
    let ng = m.sym.intern("_GLOBAL");
    let mut gcls = ClassData::new(dg, ng);
    gcls.role = ClassRole::Global;
    m.classes.push(gcls);

    // Owner class for an ESM `ModuleRecord` carrying an explicit `entry_func`.
    let d_esm = m.sym.intern("L@bundle:app/entry/ets/feature/Auth;");
    let n_esm = m.sym.intern("@bundle:app/entry/ets/feature/Auth");
    let mut esm_cls = ClassData::new(d_esm, n_esm);
    esm_cls.role = ClassRole::ModuleRecord;
    let cid_esm = ClassId::new(1);
    m.classes.push(esm_cls);

    let (f_metro_42, b_m42, _) = push_fn_with_params(
        &mut m,
        ClassId::new(0),
        "metro_42",
        FunctionKind::Function,
        0,
    );
    emit_void(&mut m, b_m42, Op::Return { value: None });

    let (f_esm_init, b_esm, _) =
        push_fn_with_params(&mut m, cid_esm, "esm_auth_entry", FunctionKind::Function, 0);
    m.func_mut(f_esm_init).unwrap().role = FuncRole::ModuleInit;
    emit_void(&mut m, b_esm, Op::Return { value: None });

    let (f_caller, b_caller, _) = push_fn_with_params(
        &mut m,
        ClassId::new(0),
        "boot_caller",
        FunctionKind::Function,
        0,
    );
    m.func_mut(f_caller).unwrap().role = FuncRole::ModuleInit;

    // 1) `RequireModule("42")` (decimal string ID) -> `f_metro_42`
    let s_42 = m.sym.intern("42");
    let c_42 = m.consts.push(Const::String(s_42));
    let (_, v_str_42) = emit_val(&mut m, b_caller, Op::LoadConst(c_42));
    let (req_str_42_iid, _) = emit_val(
        &mut m,
        b_caller,
        Op::RequireModule {
            specifier: v_str_42,
        },
    );

    // 2) `RequireModule("esm/feature/Auth")` (bare record name on `ModuleRecordKind::Esm`) -> `f_esm_init`
    let rec_esm_sym = m.sym.intern("esm/feature/Auth");
    let c_bare = m.consts.push(Const::String(rec_esm_sym));
    let (_, v_bare) = emit_val(&mut m, b_caller, Op::LoadConst(c_bare));
    let (req_bare_iid, _) = emit_val(&mut m, b_caller, Op::RequireModule { specifier: v_bare });

    // 3) `RequireModule("@bundle:app/entry/ets/feature/Auth")` (owner class name) -> `f_esm_init`
    let c_bundle = m.consts.push(Const::String(n_esm));
    let (_, v_bundle) = emit_val(&mut m, b_caller, Op::LoadConst(c_bundle));
    let (req_bundle_iid, _) = emit_val(
        &mut m,
        b_caller,
        Op::RequireModule {
            specifier: v_bundle,
        },
    );
    emit_void(&mut m, b_caller, Op::Return { value: None });

    let n_m42 = m.sym.intern("metro/chunk42.js");
    m.add_module_record(ModuleRecord {
        name: n_m42,
        owner_class: None,
        entry_func: Some(f_metro_42),
        kind: ModuleRecordKind::Metro { module_id: 42 },
    });
    m.add_module_record(ModuleRecord {
        name: rec_esm_sym,
        owner_class: Some(cid_esm),
        entry_func: Some(f_esm_init),
        kind: ModuleRecordKind::Esm(EsModule::default()),
    });

    assert!(verify_module(&m).is_ok());

    let links = ModuleLinkTable::build_with_policy(&m, None, OHOS_SPECIFIER_POLICY);
    assert_eq!(
        links.resolve_require_module(&m, Some(f_caller), v_str_42),
        vec![f_metro_42]
    );
    assert_eq!(
        links.resolve_require_module(&m, Some(f_caller), v_bare),
        vec![f_esm_init]
    );
    assert_eq!(
        links.resolve_require_module(&m, Some(f_caller), v_bundle),
        vec![f_esm_init]
    );

    let cg = CallGraph::build_with_links(&m, &links);
    assert_eq!(cg.callees_of_call_at(req_str_42_iid), &[f_metro_42]);
    assert_eq!(cg.callees_of_call_at(req_bare_iid), &[f_esm_init]);
    assert_eq!(cg.callees_of_call_at(req_bundle_iid), &[f_esm_init]);
    assert_eq!(
        cg.edge_at(req_bare_iid).map(|e| &e.targets),
        Some(&CallTargets::Resolved(vec![f_esm_init]))
    );
}

#[test]
fn dynamic_import_pkg_modules_flat_nested_non_index_and_ohpm_layouts() {
    let mut m = Module::new();
    let s_default = m.sym.intern("default");
    let s_lodash = m.sym.intern("lodashFn");
    let s_dayjs = m.sym.intern("dayjsFn");
    let s_hypium = m.sym.intern("describe");
    let s_keep = m.sym.intern("keepSealed");

    let add_pkg_record = |m: &mut Module, desc: &str, name: &str, exp_sym: erek_ir::Sym| {
        let d = m.sym.intern(desc);
        let n = m.sym.intern(name);
        let cid = ClassId::new(m.classes.len() as u32);
        m.classes.push(ClassData::new(d, n));
        set_esm_record(
            m,
            cid,
            EsModule {
                imports: Vec::new(),
                exports: vec![ExportDecl::Local {
                    local_name: exp_sym,
                    export_name: s_default,
                }],
                module_requests: Vec::new(),
            },
        );
        cid
    };

    let cid_caller = add_pkg_record(
        &mut m,
        "Lentry/src/main/ets/pages/Index;",
        "entry/src/main/ets/pages/Index",
        s_keep,
    );
    let cid_lodash_flat = add_pkg_record(
        &mut m,
        "Lpkg_modules/lodash/index;",
        "pkg_modules/lodash/index",
        s_lodash,
    );
    let cid_lodash_nested = add_pkg_record(
        &mut m,
        "Lentry/pkg_modules/lodash/index;",
        "entry/pkg_modules/lodash/index",
        s_lodash,
    );
    let cid_dayjs = add_pkg_record(
        &mut m,
        "Lpkg_modules/dayjs/dayjs.min;",
        "pkg_modules/dayjs/dayjs.min",
        s_dayjs,
    );
    let cid_hypium = add_pkg_record(
        &mut m,
        "Lentry/pkg_modules/.ohpm/@ohos+hypium@1.0.6/pkg_modules/@ohos/hypium/index;",
        "entry/pkg_modules/.ohpm/@ohos+hypium@1.0.6/pkg_modules/@ohos/hypium/index",
        s_hypium,
    );

    let (_f0, b0, _) =
        push_fn_with_params(&mut m, cid_caller, "func_main_0", FunctionKind::Function, 3);
    let emit_dyn_import = |m: &mut Module, spec: &str| {
        let sym = m.sym.intern(spec);
        let cid = m.consts.push(Const::String(sym));
        let (_, v_spec) = emit_val(m, b0, Op::LoadConst(cid));
        let (di_iid, _) = emit_val(m, b0, Op::DynamicImport { specifier: v_spec });
        di_iid
    };

    let di_lodash = emit_dyn_import(&mut m, "lodash");
    let di_dayjs = emit_dyn_import(&mut m, "dayjs");
    let di_hypium = emit_dyn_import(&mut m, "@ohos/hypium");
    emit_void(&mut m, b0, Op::Return { value: None });

    let links = ModuleLinkTable::build_with_policy(&m, None, OHOS_SPECIFIER_POLICY);
    assert!(!links.has_unknown_dynamic_import());

    assert_eq!(
        links.dynamic_import_targets(di_lodash),
        Some(&[cid_lodash_flat, cid_lodash_nested][..])
    );
    assert_eq!(
        links.dynamic_import_targets(di_dayjs),
        Some(&[cid_dayjs][..])
    );
    assert_eq!(
        links.dynamic_import_targets(di_hypium),
        Some(&[cid_hypium][..])
    );

    for target_cid in [cid_lodash_flat, cid_lodash_nested, cid_dayjs, cid_hypium] {
        assert!(
            links.is_module_slot_dynamically_imported(ModuleSlotRef {
                class_id: target_cid,
                slot: 0,
            }),
            "expected slot 0 of {target_cid:?} to be marked dynamically imported"
        );
    }
    assert!(!links.is_module_slot_dynamically_imported(ModuleSlotRef {
        class_id: cid_caller,
        slot: 0,
    }));
}
