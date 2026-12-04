//! `@bundle:`, `@package:` (`.ohpm`), `@normalized:` OHMUrl & lossy export symbol linking.

use super::esm_and_merges::{add_exporting_record, add_importing_record};
use super::*;

#[test]
fn bundle_and_infix_har_resolve_to_dot_encoded_records() {
    let mut m = Module::new();
    let c_main_ability = add_exporting_record(
        &mut m,
        "com.huawei.hmos.photos.phone_photos.ets.MainAbility.MainAbility",
        &["MainAbility"],
    );
    let c_drag_ctrl = add_exporting_record(
        &mut m,
        "com.huawei.hmos.photos.phone_photos@browserCommon.ets.default.controller.DragController",
        &["DragController"],
    );
    let (c_importer, _) = add_importing_record(
        &mut m,
        "com.huawei.hmos.photos.phone_photos.ets.pages.Gallery",
        &[
            (
                "@bundle:com.huawei.hmos.photos/phone_photos/ets/MainAbility/MainAbility",
                "MainAbility",
            ),
            (
                "@bundle:com.huawei.hmos.photos/phone_photos@browserCommon/ets/default/controller/DragController",
                "DragController",
            ),
        ],
    );

    assert!(verify_module(&m).errors.is_empty());
    let links = ModuleLinkTable::build_with_policy(&m, None, OHOS_SPECIFIER_POLICY);

    let t0 = links.external_load(c_importer, 0).expect("slot 0");
    assert!(!t0.unresolved_external);
    assert_eq!(
        t0.slots,
        vec![ModuleSlotRef {
            class_id: c_main_ability,
            slot: 0,
        }]
    );
    assert_eq!(links.namespace_target(c_importer, 0), Some(c_main_ability));

    let t1 = links.external_load(c_importer, 1).expect("slot 1");
    assert!(!t1.unresolved_external);
    assert_eq!(
        t1.slots,
        vec![ModuleSlotRef {
            class_id: c_drag_ctrl,
            slot: 0,
        }]
    );
    assert_eq!(links.namespace_target(c_importer, 1), Some(c_drag_ctrl));
}

#[test]
fn package_ohpm_resolves_to_dot_encoded_records_and_index_fallbacks() {
    let mut m = Module::new();
    let c_clip = add_exporting_record(
        &mut m,
        "pkg_modules..ohpm.@hms-core+media@1.3.1.pkg_modules.@hms-core.media.src.main.ets.Clip",
        &["Clip"],
    );
    let c_media_index = add_exporting_record(
        &mut m,
        "pkg_modules..ohpm.@hms-core+media@1.3.1.pkg_modules.@hms-core.media.index",
        &["MediaHub"],
    );
    let c_slash_index = add_exporting_record(
        &mut m,
        "@package:pkg_modules/.ohpm/@ohos+axios@2.2.0/pkg_modules/@ohos/axios/index",
        &["axios"],
    );
    let c_stem_only = add_exporting_record(
        &mut m,
        "pkg_modules..ohpm.@ohos+crypto@1.0.0.pkg_modules.@ohos.crypto.Crypto",
        &["Crypto"],
    );

    let (c_importer, _) = add_importing_record(
        &mut m,
        "com.demo.entry.ets.pages.Index",
        &[
            (
                "@package:pkg_modules/.ohpm/@hms-core+media@1.3.1/pkg_modules/@hms-core/media/src/main/ets/Clip",
                "Clip",
            ),
            (
                "@package:pkg_modules/.ohpm/@hms-core+media@1.3.1/pkg_modules/@hms-core/media",
                "MediaHub",
            ),
            (
                "@package:pkg_modules/.ohpm/@ohos+axios@2.2.0/pkg_modules/@ohos/axios",
                "axios",
            ),
            (
                "@package:pkg_modules/.ohpm/@ohos+crypto@1.0.0/pkg_modules/@ohos/crypto/Crypto/index",
                "Crypto",
            ),
        ],
    );

    assert!(verify_module(&m).errors.is_empty());
    let links = ModuleLinkTable::build_with_policy(&m, None, OHOS_SPECIFIER_POLICY);

    for (slot_idx, expected_cid) in [
        (0u32, c_clip),
        (1u32, c_media_index),
        (2u32, c_slash_index),
        (3u32, c_stem_only),
    ] {
        let t = links.external_load(c_importer, slot_idx).expect("slot");
        assert!(!t.unresolved_external, "slot {slot_idx} should resolve");
        assert_eq!(
            t.slots,
            vec![ModuleSlotRef {
                class_id: expected_cid,
                slot: 0,
            }]
        );
    }
}

#[test]
fn normalized_ohmurl_bare_ampersand_and_sdk_native_filters() {
    assert_eq!(
        parse_normalized_ohmurl("@normalized:N&entry&com.demo&entry/src/main/ets/Helper&1.0.0"),
        Some(("entry", "com.demo", "entry/src/main/ets/Helper"))
    );
    assert_eq!(
        parse_normalized_ohmurl("@normalized:N&har&com.demo/har/src/main/ets/Api&1.0.0"),
        Some(("har", "", "com.demo/har/src/main/ets/Api"))
    );
    assert_eq!(
        parse_normalized_ohmurl("@normalized:N&entry&&entry/src/main/ets/Helper"),
        Some(("entry", "", "entry/src/main/ets/Helper"))
    );
    assert_eq!(
        parse_normalized_ohmurl("@normalized:N&entry&entry/src/main/ets/Helper"),
        Some(("entry", "", "entry/src/main/ets/Helper"))
    );
    assert_eq!(
        parse_normalized_ohmurl("&entry&com.demo&entry/src/main/ets/Foo&1.0.0"),
        Some(("entry", "com.demo", "entry/src/main/ets/Foo"))
    );
    assert_eq!(
        parse_normalized_ohmurl("&har&com.demo/har/src/main/ets/Api&1.0.0"),
        Some(("har", "", "com.demo/har/src/main/ets/Api"))
    );
    assert_eq!(
        parse_normalized_ohmurl("&com.demo/entry/ets/Foo&1.0.0&"),
        Some(("", "", "com.demo/entry/ets/Foo"))
    );
    assert_eq!(
        parse_normalized_ohmurl("&entry/src/main/ets/Foo&"),
        Some(("", "", "entry/src/main/ets/Foo"))
    );

    let mut m = Module::new();
    // Bare `&` 4-field record matched by 5-field `@normalized:N&...` specifier.
    let c_helper = add_exporting_record(
        &mut m,
        "&entry&com.demo&entry/src/main/ets/Helper&1.0.0",
        &["Helper"],
    );
    // Dot-encoded record matched by 4-field `@normalized:N&har&...` specifier.
    let c_api = add_exporting_record(&mut m, "com.demo.har.src.main.ets.Api", &["callApi"]);
    // 5-field `@normalized:N&...` record matched by bare `&...` specifier.
    let c_model = add_exporting_record(
        &mut m,
        "@normalized:N&entry&com.demo&entry/src/main/ets/Model&1.0.0",
        &["Model"],
    );
    // Internal bundled `@app:` record resolves when present, while absent `@app:` marks external.
    let c_app_internal =
        add_exporting_record(&mut m, "@app:com.demo/entry/BundledLib", &["bundled"]);
    // Bare `&<mod>/<path>&<ver>` HAR record matched by 4-segment `@normalized:N&<mod>&<bundle>/<mod>/<path>&<ver>`.
    let c_shared_har = add_exporting_record(
        &mut m,
        "&shared_har/src/main/ets/DeviceStore&1.0.0",
        &["DeviceStore"],
    );

    let (c_importer, req_syms) = add_importing_record(
        &mut m,
        "&entry&com.demo&entry/src/main/ets/Main&1.0.0",
        &[
            (
                "@normalized:N&entry&com.demo&entry/src/main/ets/Helper&1.0.0",
                "Helper",
            ),
            (
                "@normalized:N&har&com.demo/har/src/main/ets/Api&1.0.0",
                "callApi",
            ),
            ("&entry&com.demo&entry/src/main/ets/Model&1.0.0", "Model"),
            ("@app:com.demo/entry/BundledLib", "bundled"),
            (
                "@normalized:N&shared_har&com.demo.app/shared_har/src/main/ets/DeviceStore&1.0.0",
                "DeviceStore",
            ),
            (
                "@normalized:Y&entry&com.demo&libentry.so&1.0.0",
                "nativeCall",
            ),
            ("@hms.core.push.pushService", "pushService"),
            ("@hms:core.account", "account"),
            ("@app:com.demo/entry/MissingNative", "missing"),
        ],
    );

    assert!(verify_module(&m).errors.is_empty());
    let links = ModuleLinkTable::build_with_policy(&m, None, OHOS_SPECIFIER_POLICY);

    for (slot_idx, expected_cid) in [
        (0u32, c_helper),
        (1u32, c_api),
        (2u32, c_model),
        (3u32, c_app_internal),
        (4u32, c_shared_har),
    ] {
        let t = links.external_load(c_importer, slot_idx).expect("slot");
        assert!(!t.unresolved_external, "slot {slot_idx} should resolve");
        assert_eq!(
            t.slots,
            vec![ModuleSlotRef {
                class_id: expected_cid,
                slot: 0,
            }]
        );
    }

    for slot_idx in 5u32..=8u32 {
        let t = links.external_load(c_importer, slot_idx).expect("ext slot");
        assert!(
            t.unresolved_external,
            "slot {slot_idx} must mark unresolved_external"
        );
        assert!(t.slots.is_empty());
        assert_eq!(t.external_imports.len(), 1);
        assert_eq!(t.external_imports[0].0, req_syms[slot_idx as usize]);
    }
}

#[test]
fn dot_encoded_record_relative_imports() {
    let mut m = Module::new();
    let c_sibling = add_exporting_record(&mut m, "com.demo.entry.ets.pages.Sibling", &["Sibling"]);
    let c_util = add_exporting_record(&mut m, "com.demo.entry.ets.common.Util", &["util"]);
    let c_comp_idx = add_exporting_record(&mut m, "com.demo.entry.ets.components.index", &["Comp"]);
    let (c_home, _) = add_importing_record(
        &mut m,
        "com.demo.entry.ets.pages.Home",
        &[
            ("./Sibling", "Sibling"),
            ("../common/Util", "util"),
            ("../components", "Comp"),
        ],
    );

    assert!(verify_module(&m).errors.is_empty());
    let links = ModuleLinkTable::build_with_policy(&m, None, OHOS_SPECIFIER_POLICY);

    for (slot_idx, expected_cid) in [(0u32, c_sibling), (1u32, c_util), (2u32, c_comp_idx)] {
        let t = links.external_load(c_home, slot_idx).expect("slot");
        assert!(!t.unresolved_external, "slot {slot_idx} should resolve");
        assert_eq!(
            t.slots,
            vec![ModuleSlotRef {
                class_id: expected_cid,
                slot: 0,
            }]
        );
    }
}

#[test]
fn cyclic_star_exports_preserve_monotone_unresolved_external() {
    let mut m = Module::new();

    // Leaf `c_leaf` defines local export `shared`.
    let d_leaf = m.sym.intern("Lapp/leaf;");
    let n_leaf = m.sym.intern("app/leaf");
    let s_shared = m.sym.intern("shared");
    let s_only_ext = m.sym.intern("onlyFromExt");
    let c_leaf = ClassId::new(m.classes.len() as u32);
    m.classes.push(ClassData::new(d_leaf, n_leaf));
    set_esm_record(
        &mut m,
        c_leaf,
        EsModule {
            imports: Vec::new(),
            exports: vec![ExportDecl::Local {
                local_name: s_shared,
                export_name: s_shared,
            }],
            module_requests: Vec::new(),
        },
    );
    let (_, b_leaf, _) =
        push_fn_with_params(&mut m, c_leaf, "func_main_0", FunctionKind::Function, 3);
    let u_cid = m.consts.push(Const::Undefined);
    let (_, v_leaf) = emit_val(&mut m, b_leaf, Op::LoadConst(u_cid));
    emit_void(
        &mut m,
        b_leaf,
        Op::StoreModuleVar {
            index: 0,
            value: v_leaf,
        },
    );
    emit_void(&mut m, b_leaf, Op::Return { value: None });

    // `c_a` and `c_b` form an `export *` cycle (`./b` <-> `./a`), where:
    // - `c_a` has `export * from "./b"` followed by `export * from "./leaf"`
    // - `c_b` has `export * from "@ohos.net.http"` (external!) and `export * from "./a"`
    // Previously `StarAfterChild` overwrote `out.unresolved_external = saved_unres`,
    // losing `c_b`'s external star flag when `c_a` also matched `c_leaf`!
    let req_b = m.sym.intern("./b");
    let req_a = m.sym.intern("./a");
    let req_leaf = m.sym.intern("./leaf");
    let req_ext = m.sym.intern("@ohos.net.http");

    let d_a = m.sym.intern("Lapp/a;");
    let n_a = m.sym.intern("app/a");
    let c_a = ClassId::new(m.classes.len() as u32);
    m.classes.push(ClassData::new(d_a, n_a));
    set_esm_record(
        &mut m,
        c_a,
        EsModule {
            imports: Vec::new(),
            exports: vec![
                ExportDecl::Star {
                    module_request: req_b,
                },
                ExportDecl::Star {
                    module_request: req_leaf,
                },
            ],
            module_requests: vec![
                ModuleRequest {
                    specifier: req_b,
                    lazy: false,
                },
                ModuleRequest {
                    specifier: req_leaf,
                    lazy: false,
                },
            ],
        },
    );
    let (_, b_a, _) = push_fn_with_params(&mut m, c_a, "func_main_0", FunctionKind::Function, 3);
    emit_void(&mut m, b_a, Op::Return { value: None });

    let d_b = m.sym.intern("Lapp/b;");
    let n_b = m.sym.intern("app/b");
    let c_b = ClassId::new(m.classes.len() as u32);
    m.classes.push(ClassData::new(d_b, n_b));
    set_esm_record(
        &mut m,
        c_b,
        EsModule {
            imports: Vec::new(),
            exports: vec![
                ExportDecl::Star {
                    module_request: req_ext,
                },
                ExportDecl::Star {
                    module_request: req_a,
                },
            ],
            module_requests: vec![
                ModuleRequest {
                    specifier: req_ext,
                    lazy: false,
                },
                ModuleRequest {
                    specifier: req_a,
                    lazy: false,
                },
            ],
        },
    );
    let (_, b_b, _) = push_fn_with_params(&mut m, c_b, "func_main_0", FunctionKind::Function, 3);
    emit_void(&mut m, b_b, Op::Return { value: None });

    // Importer imports `shared` and `onlyFromExt` from BOTH `./a` and `./b`.
    let d_imp = m.sym.intern("Lapp/importer;");
    let n_imp = m.sym.intern("app/importer");
    let c_imp = ClassId::new(m.classes.len() as u32);
    m.classes.push(ClassData::new(d_imp, n_imp));
    set_esm_record(
        &mut m,
        c_imp,
        EsModule {
            imports: vec![
                ImportDecl::Regular {
                    local_name: s_shared,
                    import_name: s_shared,
                    module_request: req_a,
                },
                ImportDecl::Regular {
                    local_name: s_shared,
                    import_name: s_shared,
                    module_request: req_b,
                },
                ImportDecl::Regular {
                    local_name: s_only_ext,
                    import_name: s_only_ext,
                    module_request: req_a,
                },
            ],
            exports: Vec::new(),
            module_requests: vec![
                ModuleRequest {
                    specifier: req_a,
                    lazy: false,
                },
                ModuleRequest {
                    specifier: req_b,
                    lazy: false,
                },
            ],
        },
    );
    let (_, b_imp, _) =
        push_fn_with_params(&mut m, c_imp, "func_main_0", FunctionKind::Function, 3);
    emit_void(&mut m, b_imp, Op::Return { value: None });

    assert!(verify_module(&m).errors.is_empty());
    let links = ModuleLinkTable::build_with_policy(&m, None, OHOS_SPECIFIER_POLICY);
    assert!(links.has_unresolved_star(c_a));
    assert!(links.has_unresolved_star(c_b));
    assert!(!links.has_unresolved_star(c_leaf));

    for slot_idx in [0u32, 1u32] {
        let t = links.external_load(c_imp, slot_idx).expect("slot");
        assert_eq!(
            t.slots,
            vec![ModuleSlotRef {
                class_id: c_leaf,
                slot: 0,
            }]
        );
        assert!(
            t.unresolved_external,
            "slot {slot_idx}: cyclic `export * from '@ohos.net.http'` must stay monotonically unresolved"
        );
    }
    let t_ext = links.external_load(c_imp, 2).expect("ext-only slot");
    assert!(t_ext.slots.is_empty());
    assert!(t_ext.unresolved_external);
}

#[test]
fn merge_ir_modules_owned_streams_drops_and_matches_structural_eq() {
    use std::sync::Arc;
    use std::sync::atomic::{AtomicUsize, Ordering};

    // 0-element fast path.
    let empty_ref = merge_ir_modules(&[]);
    let empty_owned = merge_ir_modules_owned(Vec::<(&str, Module)>::new());
    erek_ir::modules_structurally_eq(&empty_ref, &empty_owned).unwrap();

    // Build 3 standalone modules.
    let make_mod = |export_str: &str, import_from: Option<&str>| {
        let mut m = Module::new();
        let dg = m.sym.intern("L_GLOBAL;");
        let ng = m.sym.intern("_GLOBAL");
        m.classes.push(ClassData::new(dg, ng));
        let s_exp = m.sym.intern(export_str);
        m.exports.push(ExportDecl::Local {
            local_name: s_exp,
            export_name: s_exp,
        });
        if let Some(req) = import_from {
            let s_req = m.sym.intern(req);
            m.imports.push(ImportDecl::Regular {
                local_name: s_exp,
                import_name: s_exp,
                module_request: s_req,
            });
            m.module_requests.push(ModuleRequest {
                specifier: s_req,
                lazy: false,
            });
        }
        let (_, b, _) = push_fn_with_params(
            &mut m,
            ClassId::new(0),
            "func_main_0",
            FunctionKind::Function,
            3,
        );
        let c_num = m.consts.push(Const::number(7.0));
        let (_, v) = emit_val(&mut m, b, Op::LoadConst(c_num));
        emit_void(&mut m, b, Op::StoreModuleVar { index: 0, value: v });
        emit_void(&mut m, b, Op::Return { value: None });
        m
    };

    let m0 = make_mod("val", None);
    let m1 = make_mod("val", Some("../lib/a"));
    let m2 = make_mod("val", Some("../lib/b"));

    // 1-element standalone fast path.
    let single_ref = merge_ir_modules(&[("lib/a", &m0)]);
    let single_owned = merge_ir_modules_owned([("lib/a", m0.clone())]);
    erek_ir::modules_structurally_eq(&single_ref, &single_owned).unwrap();

    // 1-element `--merge-abc` (`!module_records.is_empty()`) zero-clone fast path.
    let esm_ptr = single_owned.classes.as_ptr();
    let passthrough = merge_ir_modules_owned([("ignored", single_owned)]);
    assert_eq!(
        passthrough.classes.as_ptr(),
        esm_ptr,
        "single-element ESM module must return by value without cloning"
    );

    // Multi-module streaming path: verify each streamed guard drops BEFORE
    // the iterator produces the next item (except `m0` + `m1` peek pair).
    let live_guards = Arc::new(AtomicUsize::new(0));
    let max_live_guards = Arc::new(AtomicUsize::new(0));

    struct GuardedName {
        name: &'static str,
        live: Arc<AtomicUsize>,
    }
    impl AsRef<str> for GuardedName {
        fn as_ref(&self) -> &str {
            self.name
        }
    }
    impl Drop for GuardedName {
        fn drop(&mut self) {
            self.live.fetch_sub(1, Ordering::SeqCst);
        }
    }

    let raw_items = vec![
        ("lib/a", m0.clone()),
        ("lib/b", m1.clone()),
        ("entry/index", m2.clone()),
    ];
    let live_ref = Arc::clone(&live_guards);
    let max_ref = Arc::clone(&max_live_guards);
    let stream = raw_items.into_iter().map(move |(name, module)| {
        let cur = live_ref.fetch_add(1, Ordering::SeqCst) + 1;
        let _ = max_ref.fetch_max(cur, Ordering::SeqCst);
        (
            GuardedName {
                name,
                live: Arc::clone(&live_ref),
            },
            module,
        )
    });

    let multi_owned = merge_ir_modules_owned(stream);
    assert_eq!(live_guards.load(Ordering::SeqCst), 0);
    assert!(
        max_live_guards.load(Ordering::SeqCst) <= 2,
        "streaming merge must drop earlier items before pulling module 2..N"
    );
    let multi_ref = merge_ir_modules(&[("lib/a", &m0), ("lib/b", &m1), ("entry/index", &m2)]);
    erek_ir::modules_structurally_eq(&multi_ref, &multi_owned).unwrap();
}

#[test]
fn lossy_export_syms_extend_appended_and_decoy_harness_check() {
    let mut m = Module::new();
    let d0 = m.sym.intern("L@bundle:app/exp;");
    let n0 = m.sym.intern("@bundle:app/exp");
    m.classes.push(ClassData::new(d0, n0));

    let d1 = m.sym.intern("L@bundle:app/imp;");
    let n1 = m.sym.intern("@bundle:app/imp");
    m.classes.push(ClassData::new(d1, n1));

    // Lone-surrogate export name (`0xD834` in MUTF-8: `ED A0 B4`).
    let s_lossy = m.sym.intern_raw_mutf8(&[0xED, 0xA0, 0xB4]);
    let s_rel = m.sym.intern("./exp");
    set_esm_record(
        &mut m,
        ClassId::new(0),
        EsModule {
            imports: Vec::new(),
            exports: vec![ExportDecl::Local {
                local_name: s_lossy,
                export_name: s_lossy,
            }],
            module_requests: Vec::new(),
        },
    );
    set_esm_record(
        &mut m,
        ClassId::new(1),
        EsModule {
            imports: Vec::new(),
            exports: Vec::new(),
            module_requests: vec![ModuleRequest {
                specifier: s_rel,
                lazy: false,
            }],
        },
    );

    let (f0, b0, _) = push_fn_with_params(
        &mut m,
        ClassId::new(0),
        "func_main_0",
        FunctionKind::Function,
        3,
    );
    emit_void(&mut m, b0, Op::Return { value: None });

    let mut links = ModuleLinkTable::build_with_policy(&m, None, OHOS_SPECIFIER_POLICY);
    assert_eq!(
        links.resolve_namespace_member(ClassId::new(1), 0, s_lossy),
        Some(
            [ModuleSlotRef {
                class_id: ClassId::new(0),
                slot: 0
            }]
            .as_slice()
        )
    );
    assert_eq!(links.func_of_block(b0), Some(f0));
    assert_eq!(links.block_func_slice(), &[Some(f0)]);

    // Append a new function and block after `build`, then `extend_appended`.
    let (f_extra, b_extra, _) = push_fn_with_params(
        &mut m,
        ClassId::new(1),
        erek_model_ohos::OHOS_HARNESS_FUNC,
        FunctionKind::Function,
        3,
    );
    let ret_iid = emit_void(&mut m, b_extra, Op::Return { value: None });
    links.extend_appended(&m);
    assert_eq!(links.func_class(f_extra), Some(ClassId::new(1)));
    assert_eq!(links.func_of_block(b_extra), Some(f_extra));
    assert_eq!(links.inst_func(&m, ret_iid), Some(f_extra));
    assert_eq!(links.block_func_slice(), &[Some(f0), Some(f_extra)]);

    // Append a new block onto EXISTING function `f0` with `StoreModuleVar` and an
    // unresolved `@bundle:` `DynamicImport`, then call `extend_appended`.
    let b_on_existing = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    m.functions[f0.index()].blocks.push(b_on_existing);
    let c_stored = m.consts.push(Const::Int32(99));
    let (_, v_stored) = emit_val(&mut m, b_on_existing, Op::LoadConst(c_stored));
    emit_void(
        &mut m,
        b_on_existing,
        Op::StoreModuleVar {
            index: 0,
            value: v_stored,
        },
    );
    let s_unres_bundle = m.sym.intern("@bundle:ext_hsp/shared/LazyEntry");
    let c_unres = m.consts.push(Const::String(s_unres_bundle));
    let (_, v_unres) = emit_val(&mut m, b_on_existing, Op::LoadConst(c_unres));
    let (_, _) = emit_val(
        &mut m,
        b_on_existing,
        Op::DynamicImport { specifier: v_unres },
    );
    emit_void(&mut m, b_on_existing, Op::Return { value: None });

    assert!(!links.is_module_slot_dynamically_imported(ModuleSlotRef {
        class_id: ClassId::new(0),
        slot: 0,
    }));
    links.extend_appended(&m);
    assert_eq!(links.func_of_block(b_on_existing), Some(f0));
    assert_eq!(
        links.stored_values(ModuleSlotRef {
            class_id: ClassId::new(0),
            slot: 0,
        }),
        &[(f0, v_stored)]
    );
    // Unbundled external `@bundle:ext_hsp/...` does NOT globally unseal internal ESM slots.
    assert!(!links.is_module_slot_dynamically_imported(ModuleSlotRef {
        class_id: ClassId::new(0),
        slot: 0,
    }));

    // Appending a constant `DynamicImport` targeting bundled `./exp` (`ClassId(0)`)
    // marks `ClassId(0)`'s slot dynamically imported via `extend_appended`.
    let b_dyn_int = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    m.functions[f_extra.index()].blocks.push(b_dyn_int);
    let c_int_spec = m.consts.push(Const::String(s_rel));
    let (_, v_int_spec) = emit_val(&mut m, b_dyn_int, Op::LoadConst(c_int_spec));
    let (_, _) = emit_val(
        &mut m,
        b_dyn_int,
        Op::DynamicImport {
            specifier: v_int_spec,
        },
    );
    emit_void(&mut m, b_dyn_int, Op::Return { value: None });
    links.extend_appended(&m);
    assert!(links.is_module_slot_dynamically_imported(ModuleSlotRef {
        class_id: ClassId::new(0),
        slot: 0,
    }));
}
