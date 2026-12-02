//! Whole-app lifecycle harness demand-driven `PackedCtx::NONE` activation and
//! PTA-backed `ClosedDispatchIndex` singleton sealing regression tests.

use super::*;
use crate::lifecycle::{
    EntryPlan, LifecycleArgSpec, LifecycleComponentSpec, LifecycleHarnessConfig, LifecycleHookCall,
    SharedPreambleInit,
};
use crate::module_link::SpecifierPolicy;
use erek_ir::ModuleVarKind;
use erek_ir::function::{Block, FunctionData, Value};
use erek_ir::module::{ClassData, EsModule, ExportDecl, FunctionKind, ImportDecl, ModuleRequest};
use erek_ir::ty::Ty;

fn test_seal_is_external_sdk(raw: &str) -> bool {
    let s = raw
        .strip_prefix('L')
        .and_then(|r| r.strip_suffix(';'))
        .unwrap_or(raw);
    s.starts_with("@ext.sdk:") || s.starts_with("@ext.sdk/")
}

fn test_seal_extract_pkg_subpath(norm: &str) -> Option<&str> {
    if !(norm.starts_with("vendor_modules/.store/") || norm.contains("/vendor_modules/.store/")) {
        return None;
    }
    let (_, after) = norm.rsplit_once("/vendor_modules/")?;
    (!after.is_empty()).then_some(after)
}

fn test_seal_collapse_pkg_subpath(path: &str) -> Option<String> {
    let (prefix, tail) = path.split_once("/src/lib/")?;
    (!prefix.is_empty() && !tail.is_empty()).then(|| format!("{prefix}/{tail}"))
}

const TEST_SEAL_SPEC_POLICY: SpecifierPolicy = SpecifierPolicy {
    is_external_sdk: test_seal_is_external_sdk,
    extract_package_subpath: test_seal_extract_pkg_subpath,
    collapse_package_subpath: test_seal_collapse_pkg_subpath,
    ..SpecifierPolicy::STANDARD
};

fn append_stage_harness(
    mut m: Module,
    cid: ClassId,
    ctor: FuncId,
    on_create_fn: FuncId,
) -> (Module, FuncId) {
    let pre_links = ModuleLinkTable::build_with_policy(&m, None, TEST_SEAL_SPEC_POLICY);
    let init_funcs = pre_links.init_order().to_vec();
    let harness_fid = EntryPlan {
        config: LifecycleHarnessConfig::default(),
        init_funcs,
        shared_preamble: vec![
            SharedPreambleInit::GlobalLoad("__test_input__"),
            SharedPreambleInit::EmptyObject,
        ],
        pre_intern_syms: Vec::new(),
        components: vec![LifecycleComponentSpec {
            class_id: cid,
            ctor,
            ctor_args: Vec::new(),
            context_prop: None,
            creation_calls: vec![LifecycleHookCall {
                func: on_create_fn,
                args: vec![
                    LifecycleArgSpec::SharedPreamble(0),
                    LifecycleArgSpec::SharedPreamble(1),
                ],
            }],
            steady_calls: Vec::new(),
            teardown_calls: Vec::new(),
        }],
        has_classes: true,
    }
    .append(&mut m)
    .func
    .expect("harness");
    (m, harness_fid)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SingletonMutatorScenario {
    /// Unrelated `Object.assign(dst, src)` + external `@ext.sdk:web.webview` & bundled `@network/grs/index`
    /// `DynamicImport`s + dead `deadMerge(a, b)`: `getMgr().run()` MUST certify closed!
    UnrelatedMutatorAndExternalDynImport,
    /// `Object.assign(getMgr(), evil)` directly monkey-patches singleton -> MUST stay open!
    DirectObjectAssignOnSingleton,
    /// `globalThis.leaked = getMgr()` + `Object.assign(hostObj, evil)` -> MUST stay open!
    HostEscapedSingleton,
}

#[test]
fn lifecycle_harness_demand_base_ctx_and_pta_closed_dispatch_singleton_sealing() {
    for scenario in [
        SingletonMutatorScenario::UnrelatedMutatorAndExternalDynImport,
        SingletonMutatorScenario::DirectObjectAssignOnSingleton,
        SingletonMutatorScenario::HostEscapedSingleton,
    ] {
        let mut m = Module::new();
        for (desc, name) in [
            ("Lapp/entry/src/pages/Index;", "app/entry/src/pages/Index"),
            ("Lapp/entry/src/service/Mgr;", "app/entry/src/service/Mgr"),
            (
                "Lvendor_modules/.store/@network+grs@1.0.0/vendor_modules/@network/grs/src/lib/Index;",
                "vendor_modules/.store/@network+grs@1.0.0/vendor_modules/@network/grs/src/lib/Index",
            ),
        ] {
            let d = m.sym.intern(desc);
            let n = m.sym.intern(name);
            m.classes.push(ClassData::new(d, n));
        }
        let cid_index = ClassId::new(0);
        let cid_mgr = ClassId::new(1);
        let cid_grs = ClassId::new(2);

        let get_mgr_sym = m.sym.intern("getMgr");
        let mgr_req_sym = m.sym.intern("app/entry/src/service/Mgr");
        let grs_boot_sym = m.sym.intern("grsBoot");
        set_class_es_module(
            &mut m,
            cid_index,
            EsModule {
                imports: vec![ImportDecl::Regular {
                    local_name: get_mgr_sym,
                    import_name: get_mgr_sym,
                    module_request: mgr_req_sym,
                }],
                exports: Vec::new(),
                module_requests: vec![ModuleRequest {
                    specifier: mgr_req_sym,
                    lazy: false,
                }],
            },
        );
        set_class_es_module(
            &mut m,
            cid_mgr,
            EsModule {
                imports: Vec::new(),
                exports: vec![ExportDecl::Local {
                    local_name: get_mgr_sym,
                    export_name: get_mgr_sym,
                }],
                module_requests: Vec::new(),
            },
        );
        set_class_es_module(
            &mut m,
            cid_grs,
            EsModule {
                imports: Vec::new(),
                exports: vec![ExportDecl::Local {
                    local_name: grs_boot_sym,
                    export_name: grs_boot_sym,
                }],
                module_requests: Vec::new(),
            },
        );

        let add_rec_fn =
            |m: &mut Module, cid: ClassId, name: &str, kind: FunctionKind, formals: usize| {
                let role = match name {
                    "func_main_0" => erek_ir::FuncRole::ModuleInit,
                    "<cctor>" => erek_ir::FuncRole::ClassStaticInit,
                    _ => erek_ir::FuncRole::Normal,
                };
                let sym = m.sym.intern(name);
                let fid = FuncId::new(m.functions.len() as u32);
                let mut fd = FunctionData::new(cid, sym, kind);
                fd.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
                fd.role = role;
                let bb = BlockId::new(m.blocks.len() as u32);
                m.blocks.push(Block::default());
                fd.blocks.push(bb);
                let mut params = Vec::new();
                for i in 0..(3 + formals) {
                    let p = ValueId::new(m.values.len() as u32);
                    m.values.push(Value {
                        def: ValueDef::Param(i as u16),
                        ty: Ty::Any,
                    });
                    fd.params.push(p);
                    params.push(p);
                }
                m.functions.push(fd);
                m.classes[cid.index()].methods.push(fid);
                (fid, bb, params)
            };

        // `Mgr` record: `class Mgr { run() {} }`, `let inst; export function getMgr()`,
        // plus an unused dead helper `deadMerge(a, b) { return Object.assign(a, b); }`.
        let (mgr_ctor, mc_b, mc_p) =
            add_rec_fn(&mut m, cid_mgr, "Mgr", FunctionKind::Constructor, 0);
        emit_void(
            &mut m,
            mc_b,
            Op::Return {
                value: Some(mc_p[2]),
            },
        );
        let (mgr_run, mr_b, _) = add_rec_fn(&mut m, cid_mgr, "run", FunctionKind::Function, 0);
        emit_void(&mut m, mr_b, Op::Return { value: None });

        let (get_mgr_fn, gm_b, _) =
            add_rec_fn(&mut m, cid_mgr, "getMgr", FunctionKind::Function, 0);
        let cached = emit(
            &mut m,
            gm_b,
            Op::GetLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 1,
                kind: erek_ir::LexEnvKind::Plain,
            },
        );
        let c_undef = m.consts.intern(Const::Undefined);
        let undef_gm = emit(&mut m, gm_b, Op::LoadConst(c_undef));
        let cond = emit(
            &mut m,
            gm_b,
            Op::Compare {
                op: erek_ir::CmpOp::StrictEq,
                lhs: cached,
                rhs: undef_gm,
            },
        );
        let gm_init_b = BlockId::new(m.blocks.len() as u32);
        m.blocks.push(Block::default());
        m.functions[get_mgr_fn.index()].blocks.push(gm_init_b);
        let gm_ret_b = BlockId::new(m.blocks.len() as u32);
        m.blocks.push(Block::default());
        m.functions[get_mgr_fn.index()].blocks.push(gm_ret_b);
        emit_void(
            &mut m,
            gm_b,
            Op::CondBranch {
                cond,
                true_dest: gm_init_b,
                false_dest: gm_ret_b,
            },
        );
        let cls_ref = emit(
            &mut m,
            gm_init_b,
            Op::GetLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 0,
                kind: erek_ir::LexEnvKind::Plain,
            },
        );
        let fresh_mgr = emit(
            &mut m,
            gm_init_b,
            Op::Call {
                callee: cls_ref,
                this: None,
                args: Vec::new(),
                kind: CallKind::New,
            },
        );
        emit_void(
            &mut m,
            gm_init_b,
            Op::PutLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 1,
                value: fresh_mgr,
                kind: erek_ir::LexEnvKind::Plain,
            },
        );
        emit_void(&mut m, gm_init_b, Op::Branch { dest: gm_ret_b });
        let ret_mgr = emit(
            &mut m,
            gm_ret_b,
            Op::GetLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 1,
                kind: erek_ir::LexEnvKind::Plain,
            },
        );
        emit_void(
            &mut m,
            gm_ret_b,
            Op::Return {
                value: Some(ret_mgr),
            },
        );

        // Unused dead function with `Object.assign(a, b)` — must NOT be scanned at `NONE`
        // and must NOT defeat PTA sealing!
        let (dead_merge_fn, dm_b, dm_p) =
            add_rec_fn(&mut m, cid_mgr, "deadMerge", FunctionKind::Function, 2);
        let sym_object = m.sym.intern("Object");
        let sym_assign = m.sym.intern("assign");
        let dm_obj_g = emit(
            &mut m,
            dm_b,
            Op::TryGetGlobal {
                name: sym_object,
                default: None,
            },
        );
        let dm_assign = emit(
            &mut m,
            dm_b,
            Op::LoadProp {
                object: dm_obj_g,
                name: sym_assign,
            },
        );
        let dm_res = emit(
            &mut m,
            dm_b,
            Op::Call {
                callee: dm_assign,
                this: Some(dm_obj_g),
                args: vec![dm_p[3], dm_p[4]],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(
            &mut m,
            dm_b,
            Op::Return {
                value: Some(dm_res),
            },
        );

        let (_mgr_main, mm_b, _) =
            add_rec_fn(&mut m, cid_mgr, "func_main_0", FunctionKind::Function, 0);
        let _ = emit(
            &mut m,
            mm_b,
            Op::NewLexEnv {
                parent: erek_ir::EnvBase::Current,
                num_vars: 2,
                kind: erek_ir::LexEnvKind::Plain,
            },
        );
        let s_run = m.sym.intern("run");
        let c_run = m.consts.intern(Const::String(s_run));
        let c_run_m = m.consts.intern(Const::method_ref(mgr_run));
        let c_one = m.consts.intern(Const::number(1.0));
        let mgr_mem = m.consts.push_array(vec![c_run, c_run_m, c_one]);
        let mgr_cls_val = emit(
            &mut m,
            mm_b,
            Op::DefineClass(Box::new(erek_ir::DefineClassData {
                ctor: mgr_ctor,
                heritage: None,
                members: mgr_mem,
                member_attrs: Vec::new(),
                count: 1,
            })),
        );
        emit_void(
            &mut m,
            mm_b,
            Op::PutLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 0,
                value: mgr_cls_val,
                kind: erek_ir::LexEnvKind::Plain,
            },
        );
        let gm_closure = emit(
            &mut m,
            mm_b,
            Op::DefineFunc {
                env: erek_ir::EnvBase::Current,
                body: get_mgr_fn,
                captures: Vec::new(),
                length: 0,
            },
        );
        emit_void(
            &mut m,
            mm_b,
            Op::StoreModuleVar {
                index: 0,
                value: gm_closure,
            },
        );
        emit_void(&mut m, mm_b, Op::Return { value: None });

        // Bundled `@network/grs` record dynamically imported via `"@network/grs/index"`:
        // its exported `grsBoot` function MUST be activated at `PackedCtx::NONE`!
        let (grs_boot_fn, gb_b, _) =
            add_rec_fn(&mut m, cid_grs, "grsBoot", FunctionKind::Function, 0);
        emit_void(&mut m, gb_b, Op::Return { value: None });
        let (_grs_main, gm2_b, _) =
            add_rec_fn(&mut m, cid_grs, "func_main_0", FunctionKind::Function, 0);
        let gb_closure = emit(
            &mut m,
            gm2_b,
            Op::DefineFunc {
                env: erek_ir::EnvBase::Current,
                body: grs_boot_fn,
                captures: Vec::new(),
                length: 0,
            },
        );
        emit_void(
            &mut m,
            gm2_b,
            Op::StoreModuleVar {
                index: 0,
                value: gb_closure,
            },
        );
        emit_void(&mut m, gm2_b, Op::Return { value: None });

        // `Index` record: `EntryStage extends BaseStage` with `onCreate` & uncalled `customAction`.
        let (ab_ctor, ac_b, ac_p) = add_rec_fn(
            &mut m,
            cid_index,
            "EntryStage",
            FunctionKind::Constructor,
            0,
        );
        emit_void(
            &mut m,
            ac_b,
            Op::Return {
                value: Some(ac_p[2]),
            },
        );

        let (on_create_fn, oc_b, oc_p) =
            add_rec_fn(&mut m, cid_index, "onCreate", FunctionKind::Function, 1);
        for spec in ["@ext.sdk:web.webview", "@network/grs/index"] {
            let s = m.sym.intern(spec);
            let c = m.consts.intern(Const::String(s));
            let v = emit(&mut m, oc_b, Op::LoadConst(c));
            let _ = emit(&mut m, oc_b, Op::DynamicImport { specifier: v });
        }
        let gm_imp = emit(
            &mut m,
            oc_b,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::External,
            },
        );
        let undef_oc = emit(&mut m, oc_b, Op::LoadConst(c_undef));
        let mgr_inst = emit(
            &mut m,
            oc_b,
            Op::Call {
                callee: gm_imp,
                this: Some(undef_oc),
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        let oc_run_cal = emit(
            &mut m,
            oc_b,
            Op::LoadProp {
                object: mgr_inst,
                name: s_run,
            },
        );
        let _ = emit(
            &mut m,
            oc_b,
            Op::Call {
                callee: oc_run_cal,
                this: Some(mgr_inst),
                args: Vec::new(),
                kind: CallKind::Dynamic,
            },
        );
        let obj_g = emit(
            &mut m,
            oc_b,
            Op::TryGetGlobal {
                name: sym_object,
                default: None,
            },
        );
        let assign_fn = emit(
            &mut m,
            oc_b,
            Op::LoadProp {
                object: obj_g,
                name: sym_assign,
            },
        );
        let empty_shape = m.consts.intern(Const::ObjectLiteral {
            keys: Vec::new(),
            values: Vec::new(),
        });
        match scenario {
            SingletonMutatorScenario::UnrelatedMutatorAndExternalDynImport => {
                let other_alloc = emit(&mut m, oc_b, Op::AllocObject { shape: empty_shape });
                let other_mov = emit(&mut m, oc_b, Op::Mov { src: other_alloc });
                let _ = emit(
                    &mut m,
                    oc_b,
                    Op::Call {
                        callee: assign_fn,
                        this: Some(obj_g),
                        args: vec![oc_p[3], other_mov],
                        kind: CallKind::Dynamic,
                    },
                );
            }
            SingletonMutatorScenario::DirectObjectAssignOnSingleton => {
                let _ = emit(
                    &mut m,
                    oc_b,
                    Op::Call {
                        callee: assign_fn,
                        this: Some(obj_g),
                        args: vec![mgr_inst, oc_p[3]],
                        kind: CallKind::Dynamic,
                    },
                );
            }
            SingletonMutatorScenario::HostEscapedSingleton => {
                let s_leaked = m.sym.intern("leaked");
                emit_void(
                    &mut m,
                    oc_b,
                    Op::StoreGlobal {
                        name: s_leaked,
                        value: mgr_inst,
                    },
                );
                let _ = emit(
                    &mut m,
                    oc_b,
                    Op::Call {
                        callee: assign_fn,
                        this: Some(obj_g),
                        args: vec![oc_p[3], oc_p[3]],
                        kind: CallKind::Dynamic,
                    },
                );
            }
        }
        emit_void(&mut m, oc_b, Op::Return { value: None });

        // Uncalled method `customAction` calling `getMgr().run()` — resolved via ClosedDispatch!
        let (custom_act_fn, ca_b, _) =
            add_rec_fn(&mut m, cid_index, "customAction", FunctionKind::Function, 0);
        let ca_gm = emit(
            &mut m,
            ca_b,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::External,
            },
        );
        let ca_undef = emit(&mut m, ca_b, Op::LoadConst(c_undef));
        let ca_mgr = emit(
            &mut m,
            ca_b,
            Op::Call {
                callee: ca_gm,
                this: Some(ca_undef),
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        let ca_run_cal = emit(
            &mut m,
            ca_b,
            Op::LoadProp {
                object: ca_mgr,
                name: s_run,
            },
        );
        let run_call_iid = InstId::new(m.insts.len() as u32);
        let _ = emit(
            &mut m,
            ca_b,
            Op::Call {
                callee: ca_run_cal,
                this: Some(ca_mgr),
                args: Vec::new(),
                kind: CallKind::Dynamic,
            },
        );
        emit_void(&mut m, ca_b, Op::Return { value: None });

        let (_idx_main, im_b, _) =
            add_rec_fn(&mut m, cid_index, "func_main_0", FunctionKind::Function, 0);
        let s_stage = m.sym.intern("BaseStage");
        let uiab_g = emit(
            &mut m,
            im_b,
            Op::TryGetGlobal {
                name: s_stage,
                default: None,
            },
        );
        let s_oc = m.sym.intern("onCreate");
        let c_oc = m.consts.intern(Const::String(s_oc));
        let c_oc_m = m.consts.intern(Const::method_ref(on_create_fn));
        let s_ca = m.sym.intern("customAction");
        let c_ca = m.consts.intern(Const::String(s_ca));
        let c_ca_m = m.consts.intern(Const::method_ref(custom_act_fn));
        let c_two = m.consts.intern(Const::number(2.0));
        let ab_mem = m.consts.push_array(vec![c_oc, c_oc_m, c_ca, c_ca_m, c_two]);
        let _ = emit(
            &mut m,
            im_b,
            Op::DefineClass(Box::new(erek_ir::DefineClassData {
                ctor: ab_ctor,
                heritage: Some(uiab_g),
                members: ab_mem,
                member_attrs: Vec::new(),
                count: 2,
            })),
        );
        emit_void(&mut m, im_b, Op::Return { value: None });

        let (aug, harness_fid) = append_stage_harness(m, cid_index, ab_ctor, on_create_fn);
        let links =
            ModuleLinkTable::build_with_policy(&aug, Some(harness_fid), TEST_SEAL_SPEC_POLICY);
        let base = CallGraph::build_with_links(&aug, &links);
        let cfg = PtaConfig {
            harness_func: Some(harness_fid),
            ..PtaConfig::default()
        };
        let (pta_cg, tables, stats) =
            analyze_with_links_and_roots(&aug, &links, &base, &cfg, None).into_parts();
        assert!(!stats.capped);
        let oracle = Rung2AliasOracle::new(&aug, tables, stats);
        let closed = oracle
            .closed_dispatch()
            .expect("whole-module closed dispatch");

        // Dynamically imported bundled `grsBoot` MUST be externally invocable (`NONE` activated),
        // while internal `getMgr` is sealed when not escaped!
        assert!(
            oracle.is_func_externally_invocable(grs_boot_fn),
            "bundled DynamicImport('@network/grs/index') must activate grsBoot at NONE"
        );
        assert!(
            !oracle.is_func_externally_invocable(get_mgr_fn),
            "sealed internal ESM export `getMgr` must not be externally invocable"
        );
        if scenario == SingletonMutatorScenario::UnrelatedMutatorAndExternalDynImport {
            assert!(
                !oracle.is_func_externally_invocable(mgr_run),
                "sealed internal class method `Mgr::run` must not be externally invocable"
            );
            assert!(
                stats.activations <= 10,
                "demand-driven NONE activation should skip unescaped functions, got {}",
                stats.activations
            );
        } else {
            assert!(
                oracle.is_func_externally_invocable(mgr_run),
                "mutated or host-escaped `Mgr` instance must mark `Mgr::run` externally invocable"
            );
            assert!(
                stats.activations <= 11,
                "demand-driven NONE activation should only add `Mgr::run`, got {}",
                stats.activations
            );
        }
        let _ = dead_merge_fn;

        let edge = pta_cg.edge_at(run_call_iid).expect("run call edge");
        match scenario {
            SingletonMutatorScenario::UnrelatedMutatorAndExternalDynImport => {
                assert!(
                    closed.is_call_closed(run_call_iid),
                    "unrelated Object.assign + external/bundled DynamicImport must keep Mgr sealed"
                );
                assert_eq!(edge.targets, CallTargets::Resolved(vec![mgr_run]));
                assert!(edge.resolution_complete);
            }
            SingletonMutatorScenario::DirectObjectAssignOnSingleton
            | SingletonMutatorScenario::HostEscapedSingleton => {
                assert!(
                    !closed.is_call_closed(run_call_iid),
                    "scenario {scenario:?} must unseal Mgr and refuse closed dispatch"
                );
                assert!(!edge.resolution_complete);
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PureBuiltinSingletonScenario {
    /// Unshadowed `Boolean(LockedScreen.instance)` + `Array.isArray` + `Object.is` +
    /// `Number.{isNaN,isFinite,isInteger,isSafeInteger}` + `Date.now()`:
    /// `LockedScreen.instance` must NOT escape and `lockedScreenMgr().onExit()` resolves closed!
    CleanUnshadowedBuiltins,
    /// `globalThis.Boolean = customFn`: `Boolean(LockedScreen.instance)` MUST escape!
    ShadowedGlobalBoolean,
    /// `Array.isArray = customFn`: `Array.isArray(LockedScreen.instance)` MUST escape!
    MonkeyPatchedArrayIsArray,
    /// Global `isNaN(LockedScreen.instance)` (coerces via `ToNumber` -> `valueOf()`): MUST escape!
    GlobalIsNaNCoercesObject,
}

#[test]
fn boolean_and_pure_primitive_builtins_preserve_singleton_sealing_and_respect_shadowing() {
    for scenario in [
        PureBuiltinSingletonScenario::CleanUnshadowedBuiltins,
        PureBuiltinSingletonScenario::ShadowedGlobalBoolean,
        PureBuiltinSingletonScenario::MonkeyPatchedArrayIsArray,
        PureBuiltinSingletonScenario::GlobalIsNaNCoercesObject,
    ] {
        let mut m = Module::new();
        for (desc, name) in [
            ("Lapp/entry/ets/pages/Index;", "app/entry/ets/pages/Index"),
            (
                "Lapp/entry/ets/service/LockedScreen;",
                "app/entry/ets/service/LockedScreen",
            ),
        ] {
            let d = m.sym.intern(desc);
            let n = m.sym.intern(name);
            m.classes.push(ClassData::new(d, n));
        }
        let cid_index = ClassId::new(0);
        let cid_ls = ClassId::new(1);

        let ls_mgr_sym = m.sym.intern("lockedScreenMgr");
        let ls_req_sym = m.sym.intern("app/entry/ets/service/LockedScreen");
        set_class_es_module(
            &mut m,
            cid_index,
            EsModule {
                imports: vec![ImportDecl::Regular {
                    local_name: ls_mgr_sym,
                    import_name: ls_mgr_sym,
                    module_request: ls_req_sym,
                }],
                exports: Vec::new(),
                module_requests: vec![ModuleRequest {
                    specifier: ls_req_sym,
                    lazy: false,
                }],
            },
        );
        set_class_es_module(
            &mut m,
            cid_ls,
            EsModule {
                imports: Vec::new(),
                exports: vec![ExportDecl::Local {
                    local_name: ls_mgr_sym,
                    export_name: ls_mgr_sym,
                }],
                module_requests: Vec::new(),
            },
        );

        let add_rec_fn =
            |m: &mut Module, cid: ClassId, name: &str, kind: FunctionKind, formals: usize| {
                let role = match name {
                    "func_main_0" => erek_ir::FuncRole::ModuleInit,
                    "<cctor>" => erek_ir::FuncRole::ClassStaticInit,
                    _ => erek_ir::FuncRole::Normal,
                };
                let sym = m.sym.intern(name);
                let fid = FuncId::new(m.functions.len() as u32);
                let mut fd = FunctionData::new(cid, sym, kind);
                fd.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
                fd.role = role;
                let bb = BlockId::new(m.blocks.len() as u32);
                m.blocks.push(Block::default());
                fd.blocks.push(bb);
                let mut params = Vec::new();
                for i in 0..(3 + formals) {
                    let p = ValueId::new(m.values.len() as u32);
                    m.values.push(Value {
                        def: ValueDef::Param(i as u16),
                        ty: Ty::Any,
                    });
                    fd.params.push(p);
                    params.push(p);
                }
                m.functions.push(fd);
                m.classes[cid.index()].methods.push(fid);
                (fid, bb, params)
            };

        let (ls_ctor, lsc_b, lsc_p) =
            add_rec_fn(&mut m, cid_ls, "LockedScreen", FunctionKind::Constructor, 0);
        emit_void(
            &mut m,
            lsc_b,
            Op::Return {
                value: Some(lsc_p[2]),
            },
        );
        let (on_exit_fn, oe_b, _) = add_rec_fn(&mut m, cid_ls, "onExit", FunctionKind::Function, 0);
        emit_void(&mut m, oe_b, Op::Return { value: None });

        let s_instance = m.sym.intern("instance");
        let s_boolean = m.sym.intern("Boolean");
        let s_array = m.sym.intern("Array");
        let s_is_array = m.sym.intern("isArray");
        let s_object = m.sym.intern("Object");
        let s_is = m.sym.intern("is");
        let s_assign = m.sym.intern("assign");
        let s_number = m.sym.intern("Number");
        let s_is_nan = m.sym.intern("isNaN");
        let s_is_finite = m.sym.intern("isFinite");
        let s_is_integer = m.sym.intern("isInteger");
        let s_is_safe_int = m.sym.intern("isSafeInteger");
        let s_date = m.sym.intern("Date");
        let s_now = m.sym.intern("now");
        let c_undef = m.consts.intern(Const::Undefined);

        // `export function lockedScreenMgr(): LockedScreen`:
        // `if (!Boolean(LockedScreen.instance)) { LockedScreen.instance = new LockedScreen(); }`
        // plus pure builtin probes (`Array.isArray`, `Object.is`, `Number.*`, `Date.now()`).
        let (mgr_fn, mgr_b, _) =
            add_rec_fn(&mut m, cid_ls, "lockedScreenMgr", FunctionKind::Function, 0);
        let cls_v0 = emit(
            &mut m,
            mgr_b,
            Op::GetLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 0,
                kind: erek_ir::LexEnvKind::Plain,
            },
        );
        let cur_inst = emit(
            &mut m,
            mgr_b,
            Op::LoadProp {
                object: cls_v0,
                name: s_instance,
            },
        );
        let bool_fn = emit(
            &mut m,
            mgr_b,
            Op::TryGetGlobal {
                name: s_boolean,
                default: None,
            },
        );
        let has_inst = emit(
            &mut m,
            mgr_b,
            Op::Call {
                callee: bool_fn,
                this: None,
                args: vec![cur_inst],
                kind: CallKind::Dynamic,
            },
        );
        let mgr_init_b = BlockId::new(m.blocks.len() as u32);
        m.blocks.push(Block::default());
        m.functions[mgr_fn.index()].blocks.push(mgr_init_b);
        let mgr_ret_b = BlockId::new(m.blocks.len() as u32);
        m.blocks.push(Block::default());
        m.functions[mgr_fn.index()].blocks.push(mgr_ret_b);
        emit_void(
            &mut m,
            mgr_b,
            Op::CondBranch {
                cond: has_inst,
                true_dest: mgr_ret_b,
                false_dest: mgr_init_b,
            },
        );

        let cls_v1 = emit(
            &mut m,
            mgr_init_b,
            Op::GetLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 0,
                kind: erek_ir::LexEnvKind::Plain,
            },
        );
        let new_ls_iid = InstId::new(m.insts.len() as u32);
        let fresh_ls = emit(
            &mut m,
            mgr_init_b,
            Op::Call {
                callee: cls_v1,
                this: None,
                args: Vec::new(),
                kind: CallKind::New,
            },
        );
        emit_void(
            &mut m,
            mgr_init_b,
            Op::StoreProp {
                object: cls_v1,
                name: s_instance,
                value: fresh_ls,
            },
        );
        emit_void(&mut m, mgr_init_b, Op::Branch { dest: mgr_ret_b });

        let cls_v2 = emit(
            &mut m,
            mgr_ret_b,
            Op::GetLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 0,
                kind: erek_ir::LexEnvKind::Plain,
            },
        );
        let ret_ls = emit(
            &mut m,
            mgr_ret_b,
            Op::LoadProp {
                object: cls_v2,
                name: s_instance,
            },
        );

        // Exercise `Array.isArray`, `Object.is`, `Number.{isNaN,isFinite,isInteger,isSafeInteger}`, `Date.now()`.
        let arr_g = emit(
            &mut m,
            mgr_ret_b,
            Op::TryGetGlobal {
                name: s_array,
                default: None,
            },
        );
        let is_arr_fn = emit(
            &mut m,
            mgr_ret_b,
            Op::LoadProp {
                object: arr_g,
                name: s_is_array,
            },
        );
        let _ = emit(
            &mut m,
            mgr_ret_b,
            Op::Call {
                callee: is_arr_fn,
                this: Some(arr_g),
                args: vec![ret_ls],
                kind: CallKind::Dynamic,
            },
        );
        let obj_g_ls = emit(
            &mut m,
            mgr_ret_b,
            Op::TryGetGlobal {
                name: s_object,
                default: None,
            },
        );
        let obj_is_fn = emit(
            &mut m,
            mgr_ret_b,
            Op::LoadProp {
                object: obj_g_ls,
                name: s_is,
            },
        );
        let undef_ls = emit(&mut m, mgr_ret_b, Op::LoadConst(c_undef));
        let _ = emit(
            &mut m,
            mgr_ret_b,
            Op::Call {
                callee: obj_is_fn,
                this: Some(obj_g_ls),
                args: vec![ret_ls, undef_ls],
                kind: CallKind::Dynamic,
            },
        );
        let num_g = emit(
            &mut m,
            mgr_ret_b,
            Op::TryGetGlobal {
                name: s_number,
                default: None,
            },
        );
        for num_m in [s_is_nan, s_is_finite, s_is_integer, s_is_safe_int] {
            let nf = emit(
                &mut m,
                mgr_ret_b,
                Op::LoadProp {
                    object: num_g,
                    name: num_m,
                },
            );
            let _ = emit(
                &mut m,
                mgr_ret_b,
                Op::Call {
                    callee: nf,
                    this: Some(num_g),
                    args: vec![ret_ls],
                    kind: CallKind::Dynamic,
                },
            );
        }
        let date_g = emit(
            &mut m,
            mgr_ret_b,
            Op::TryGetGlobal {
                name: s_date,
                default: None,
            },
        );
        let date_now_fn = emit(
            &mut m,
            mgr_ret_b,
            Op::LoadProp {
                object: date_g,
                name: s_now,
            },
        );
        let _ = emit(
            &mut m,
            mgr_ret_b,
            Op::Call {
                callee: date_now_fn,
                this: Some(date_g),
                args: Vec::new(),
                kind: CallKind::Dynamic,
            },
        );
        if scenario == PureBuiltinSingletonScenario::GlobalIsNaNCoercesObject {
            let g_isnan = emit(
                &mut m,
                mgr_ret_b,
                Op::TryGetGlobal {
                    name: s_is_nan,
                    default: None,
                },
            );
            let _ = emit(
                &mut m,
                mgr_ret_b,
                Op::Call {
                    callee: g_isnan,
                    this: None,
                    args: vec![ret_ls],
                    kind: CallKind::Dynamic,
                },
            );
        }
        emit_void(
            &mut m,
            mgr_ret_b,
            Op::Return {
                value: Some(ret_ls),
            },
        );

        let (custom_hook_fn, ch_b, _) =
            add_rec_fn(&mut m, cid_ls, "customHook", FunctionKind::Function, 1);
        let c_true = m.consts.intern(Const::Bool(true));
        let true_v = emit(&mut m, ch_b, Op::LoadConst(c_true));
        emit_void(
            &mut m,
            ch_b,
            Op::Return {
                value: Some(true_v),
            },
        );

        let (_ls_main, lsm_b, _) =
            add_rec_fn(&mut m, cid_ls, "func_main_0", FunctionKind::Function, 0);
        let _ = emit(
            &mut m,
            lsm_b,
            Op::NewLexEnv {
                parent: erek_ir::EnvBase::Current,
                num_vars: 1,
                kind: erek_ir::LexEnvKind::Plain,
            },
        );
        let s_on_exit = m.sym.intern("onExit");
        let c_on_exit = m.consts.intern(Const::String(s_on_exit));
        let c_on_exit_m = m.consts.intern(Const::method_ref(on_exit_fn));
        let c_one = m.consts.intern(Const::number(1.0));
        let ls_mem = m.consts.push_array(vec![c_on_exit, c_on_exit_m, c_one]);
        let ls_cls_val = emit(
            &mut m,
            lsm_b,
            Op::DefineClass(Box::new(erek_ir::DefineClassData {
                ctor: ls_ctor,
                heritage: None,
                members: ls_mem,
                member_attrs: Vec::new(),
                count: 1,
            })),
        );
        emit_void(
            &mut m,
            lsm_b,
            Op::PutLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 0,
                value: ls_cls_val,
                kind: erek_ir::LexEnvKind::Plain,
            },
        );
        match scenario {
            PureBuiltinSingletonScenario::ShadowedGlobalBoolean => {
                let gthis = emit(&mut m, lsm_b, Op::LoadGlobalObject);
                let hook_val = emit(
                    &mut m,
                    lsm_b,
                    Op::DefineFunc {
                        env: erek_ir::EnvBase::Current,
                        body: custom_hook_fn,
                        captures: Vec::new(),
                        length: 1,
                    },
                );
                emit_void(
                    &mut m,
                    lsm_b,
                    Op::StoreProp {
                        object: gthis,
                        name: s_boolean,
                        value: hook_val,
                    },
                );
            }
            PureBuiltinSingletonScenario::MonkeyPatchedArrayIsArray => {
                let arr_ctor = emit(
                    &mut m,
                    lsm_b,
                    Op::TryGetGlobal {
                        name: s_array,
                        default: None,
                    },
                );
                let hook_val = emit(
                    &mut m,
                    lsm_b,
                    Op::DefineFunc {
                        env: erek_ir::EnvBase::Current,
                        body: custom_hook_fn,
                        captures: Vec::new(),
                        length: 1,
                    },
                );
                emit_void(
                    &mut m,
                    lsm_b,
                    Op::StoreProp {
                        object: arr_ctor,
                        name: s_is_array,
                        value: hook_val,
                    },
                );
            }
            PureBuiltinSingletonScenario::CleanUnshadowedBuiltins
            | PureBuiltinSingletonScenario::GlobalIsNaNCoercesObject => {}
        }
        let mgr_closure = emit(
            &mut m,
            lsm_b,
            Op::DefineFunc {
                env: erek_ir::EnvBase::Current,
                body: mgr_fn,
                captures: Vec::new(),
                length: 0,
            },
        );
        emit_void(
            &mut m,
            lsm_b,
            Op::StoreModuleVar {
                index: 0,
                value: mgr_closure,
            },
        );
        emit_void(&mut m, lsm_b, Op::Return { value: None });

        // `EntryStage` in `Index`: `onCreate` calls `lockedScreenMgr().onExit()` + an unrelated `Object.assign`,
        // and uncalled `onBack()` also calls `lockedScreenMgr().onExit()`.
        let (ab_ctor, ac_b, ac_p) = add_rec_fn(
            &mut m,
            cid_index,
            "EntryStage",
            FunctionKind::Constructor,
            0,
        );
        emit_void(
            &mut m,
            ac_b,
            Op::Return {
                value: Some(ac_p[2]),
            },
        );
        let (on_create_fn, oc_b, oc_p) =
            add_rec_fn(&mut m, cid_index, "onCreate", FunctionKind::Function, 1);
        let mgr_imp = emit(
            &mut m,
            oc_b,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::External,
            },
        );
        let undef_oc = emit(&mut m, oc_b, Op::LoadConst(c_undef));
        let ls_inst_oc = emit(
            &mut m,
            oc_b,
            Op::Call {
                callee: mgr_imp,
                this: Some(undef_oc),
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        let oe_cal_oc = emit(
            &mut m,
            oc_b,
            Op::LoadProp {
                object: ls_inst_oc,
                name: s_on_exit,
            },
        );
        let oc_exit_call_iid = InstId::new(m.insts.len() as u32);
        let _ = emit(
            &mut m,
            oc_b,
            Op::Call {
                callee: oe_cal_oc,
                this: Some(ls_inst_oc),
                args: Vec::new(),
                kind: CallKind::Dynamic,
            },
        );
        // Unrelated `Object.assign(param, {})` so `inst_mutator_funcs` is non-empty like `modules.abc`.
        let obj_g_oc = emit(
            &mut m,
            oc_b,
            Op::TryGetGlobal {
                name: s_object,
                default: None,
            },
        );
        let assign_oc = emit(
            &mut m,
            oc_b,
            Op::LoadProp {
                object: obj_g_oc,
                name: s_assign,
            },
        );
        let empty_shape = m.consts.intern(Const::ObjectLiteral {
            keys: Vec::new(),
            values: Vec::new(),
        });
        let fresh_plain = emit(&mut m, oc_b, Op::AllocObject { shape: empty_shape });
        let _ = emit(
            &mut m,
            oc_b,
            Op::Call {
                callee: assign_oc,
                this: Some(obj_g_oc),
                args: vec![oc_p[3], fresh_plain],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(&mut m, oc_b, Op::Return { value: None });

        let (on_back_fn, ob_b, _) =
            add_rec_fn(&mut m, cid_index, "onBack", FunctionKind::Function, 0);
        let mgr_imp_ob = emit(
            &mut m,
            ob_b,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::External,
            },
        );
        let undef_ob = emit(&mut m, ob_b, Op::LoadConst(c_undef));
        let ls_inst_ob = emit(
            &mut m,
            ob_b,
            Op::Call {
                callee: mgr_imp_ob,
                this: Some(undef_ob),
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        let oe_cal_ob = emit(
            &mut m,
            ob_b,
            Op::LoadProp {
                object: ls_inst_ob,
                name: s_on_exit,
            },
        );
        let ob_exit_call_iid = InstId::new(m.insts.len() as u32);
        let _ = emit(
            &mut m,
            ob_b,
            Op::Call {
                callee: oe_cal_ob,
                this: Some(ls_inst_ob),
                args: Vec::new(),
                kind: CallKind::Dynamic,
            },
        );
        emit_void(&mut m, ob_b, Op::Return { value: None });

        let (_idx_main, im_b, _) =
            add_rec_fn(&mut m, cid_index, "func_main_0", FunctionKind::Function, 0);
        let s_stage = m.sym.intern("BaseStage");
        let uiab_g = emit(
            &mut m,
            im_b,
            Op::TryGetGlobal {
                name: s_stage,
                default: None,
            },
        );
        let s_oc = m.sym.intern("onCreate");
        let c_oc = m.consts.intern(Const::String(s_oc));
        let c_oc_m = m.consts.intern(Const::method_ref(on_create_fn));
        let s_ob = m.sym.intern("onBack");
        let c_ob = m.consts.intern(Const::String(s_ob));
        let c_ob_m = m.consts.intern(Const::method_ref(on_back_fn));
        let c_two = m.consts.intern(Const::number(2.0));
        let ab_mem = m.consts.push_array(vec![c_oc, c_oc_m, c_ob, c_ob_m, c_two]);
        let _ = emit(
            &mut m,
            im_b,
            Op::DefineClass(Box::new(erek_ir::DefineClassData {
                ctor: ab_ctor,
                heritage: Some(uiab_g),
                members: ab_mem,
                member_attrs: Vec::new(),
                count: 2,
            })),
        );
        emit_void(&mut m, im_b, Op::Return { value: None });

        let (aug, harness_fid) = append_stage_harness(m, cid_index, ab_ctor, on_create_fn);
        let links = ModuleLinkTable::build_with_harness(&aug, Some(harness_fid));
        let base = CallGraph::build_with_links(&aug, &links);
        let cfg = PtaConfig {
            harness_func: Some(harness_fid),
            ..PtaConfig::default()
        };
        let (pta_cg, tables, stats) =
            analyze_with_links_and_roots(&aug, &links, &base, &cfg, None).into_parts();
        assert!(!stats.capped);
        let oracle = Rung2AliasOracle::new(&aug, tables, stats);
        let closed = oracle
            .closed_dispatch()
            .expect("whole-module closed dispatch");

        let oc_edge = pta_cg.edge_at(oc_exit_call_iid).expect("oc onExit edge");
        let ob_edge = pta_cg.edge_at(ob_exit_call_iid).expect("ob onExit edge");
        match scenario {
            PureBuiltinSingletonScenario::CleanUnshadowedBuiltins => {
                assert_eq!(
                    oracle.rung2_site_may_escape_to_host(new_ls_iid),
                    Some(false),
                    "unshadowed Boolean/Array.isArray/Object.is/Number.*/Date.now must NOT escape LockedScreen.instance"
                );
                assert_eq!(oc_edge.targets, CallTargets::Resolved(vec![on_exit_fn]));
                assert!(oc_edge.resolution_complete);
                assert!(closed.is_call_closed(ob_exit_call_iid));
                assert_eq!(ob_edge.targets, CallTargets::Resolved(vec![on_exit_fn]));
                assert!(ob_edge.resolution_complete);
            }
            PureBuiltinSingletonScenario::ShadowedGlobalBoolean
            | PureBuiltinSingletonScenario::MonkeyPatchedArrayIsArray
            | PureBuiltinSingletonScenario::GlobalIsNaNCoercesObject => {
                assert_eq!(
                    oracle.rung2_site_may_escape_to_host(new_ls_iid),
                    Some(true),
                    "scenario {scenario:?} MUST mark new LockedScreen() host-escaped"
                );
                assert!(
                    !closed.is_call_closed(ob_exit_call_iid),
                    "scenario {scenario:?} MUST unseal LockedScreen"
                );
                assert!(!oc_edge.resolution_complete);
                assert!(!ob_edge.resolution_complete);
            }
        }
    }
}

#[test]
fn lifecycle_harness_dead_mutators_and_apply_assign_seal_unrelated_classes_and_unseal_on_active() {
    let mut m = Module::new();
    let d_idx = m.sym.intern("Lapp/entry/ets/pages/Index;");
    let n_idx = m.sym.intern("app/entry/ets/pages/Index");
    m.classes.push(ClassData::new(d_idx, n_idx));
    let cid = ClassId::new(0);
    set_class_es_module(
        &mut m,
        cid,
        EsModule {
            imports: Vec::new(),
            exports: Vec::new(),
            module_requests: Vec::new(),
        },
    );

    let add_fn = |m: &mut Module, name: &str, kind: FunctionKind, formals: usize| {
        let role = match name {
            "func_main_0" => erek_ir::FuncRole::ModuleInit,
            "<cctor>" => erek_ir::FuncRole::ClassStaticInit,
            _ => erek_ir::FuncRole::Normal,
        };
        let sym = m.sym.intern(name);
        let fid = FuncId::new(m.functions.len() as u32);
        let mut fd = FunctionData::new(cid, sym, kind);
        fd.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
        fd.role = role;
        let bb = BlockId::new(m.blocks.len() as u32);
        m.blocks.push(Block::default());
        fd.blocks.push(bb);
        let mut params = Vec::new();
        for i in 0..(3 + formals) {
            let p = ValueId::new(m.values.len() as u32);
            m.values.push(Value {
                def: ValueDef::Param(i as u16),
                ty: Ty::Any,
            });
            fd.params.push(p);
            params.push(p);
        }
        m.functions.push(fd);
        m.classes[cid.index()].methods.push(fid);
        (fid, bb, params)
    };

    let s_object = m.sym.intern("Object");
    let s_assign = m.sym.intern("assign");
    let s_def_prop = m.sym.intern("defineProperty");
    let s_def_getter = m.sym.intern("__defineGetter__");
    let s_proxy = m.sym.intern("Proxy");
    let s_prop = m.sym.intern("prop");
    let s_ping = m.sym.intern("ping");
    let s_render = m.sym.intern("render");
    let s_render_apply = m.sym.intern("renderApply");
    let c_undef = m.consts.intern(Const::Undefined);

    // 1. Sealed class `SealedSvc { ping() {} }`.
    let (svc_ctor, sc_b, sc_p) = add_fn(&mut m, "SealedSvc", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        sc_b,
        Op::Return {
            value: Some(sc_p[2]),
        },
    );
    let (svc_ping, sp_b, _) = add_fn(&mut m, "ping", FunctionKind::Function, 0);
    emit_void(&mut m, sp_b, Op::Return { value: None });

    // 2. TypeScript `__assign` helper: `Object.assign.apply(this, arguments)` (`CallKind::Apply`).
    let (ts_assign_fn, tsa_b, tsa_p) = add_fn(&mut m, "__assign", FunctionKind::Function, 0);
    let unmapped = emit(&mut m, tsa_b, Op::GetUnmappedArgs);
    let tsa_obj_g = emit(
        &mut m,
        tsa_b,
        Op::TryGetGlobal {
            name: s_object,
            default: None,
        },
    );
    let tsa_assign = emit(
        &mut m,
        tsa_b,
        Op::LoadProp {
            object: tsa_obj_g,
            name: s_assign,
        },
    );
    let tsa_res = emit(
        &mut m,
        tsa_b,
        Op::Call {
            callee: tsa_assign,
            this: Some(tsa_p[2]),
            args: vec![unmapped],
            kind: CallKind::Apply,
        },
    );
    emit_void(
        &mut m,
        tsa_b,
        Op::Return {
            value: Some(tsa_res),
        },
    );

    // 3. Unscanned dead function containing `Object.assign(obj.prop, src)`, empty-arg
    // `Object.defineProperty()`, `this: None` `__defineGetter__`, and `new Proxy(...arr)`.
    let (_dead_mut_fn, dm_b, dm_p) = add_fn(&mut m, "deadSdkMutator", FunctionKind::Function, 2);
    let dm_sub = emit(
        &mut m,
        dm_b,
        Op::LoadProp {
            object: dm_p[3],
            name: s_prop,
        },
    );
    let dm_obj_g = emit(
        &mut m,
        dm_b,
        Op::TryGetGlobal {
            name: s_object,
            default: None,
        },
    );
    let dm_assign = emit(
        &mut m,
        dm_b,
        Op::LoadProp {
            object: dm_obj_g,
            name: s_assign,
        },
    );
    let _ = emit(
        &mut m,
        dm_b,
        Op::Call {
            callee: dm_assign,
            this: Some(dm_obj_g),
            args: vec![dm_sub, dm_p[4]],
            kind: CallKind::Dynamic,
        },
    );
    let dm_def_prop = emit(
        &mut m,
        dm_b,
        Op::LoadProp {
            object: dm_obj_g,
            name: s_def_prop,
        },
    );
    let _ = emit(
        &mut m,
        dm_b,
        Op::Call {
            callee: dm_def_prop,
            this: Some(dm_obj_g),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    let dm_dg = emit(
        &mut m,
        dm_b,
        Op::LoadProp {
            object: dm_p[3],
            name: s_def_getter,
        },
    );
    let _ = emit(
        &mut m,
        dm_b,
        Op::Call {
            callee: dm_dg,
            this: None,
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    let dm_proxy = emit(
        &mut m,
        dm_b,
        Op::TryGetGlobal {
            name: s_proxy,
            default: None,
        },
    );
    let _ = emit(
        &mut m,
        dm_b,
        Op::Call {
            callee: dm_proxy,
            this: None,
            args: vec![dm_p[4]],
            kind: CallKind::NewSpread,
        },
    );
    emit_void(&mut m, dm_b, Op::Return { value: None });

    // 4. Unscanned helper `corruptSelfViaProp(target, src)` called from uncalled `WidgetA.onActive()`:
    // `Object.assign(target.prop, src)` hits `_ =>` in `trace_stack`, so `unseal_caller_cone_classes`
    // must walk backward to `WidgetA.onActive` and unseal `WidgetA` WITHOUT unsealing `SealedSvc`!
    let (corrupt_helper_fn, ch_b, ch_p) =
        add_fn(&mut m, "corruptSelfViaProp", FunctionKind::Function, 2);
    let ch_target = emit(
        &mut m,
        ch_b,
        Op::LoadProp {
            object: ch_p[3],
            name: s_prop,
        },
    );
    let ch_obj_g = emit(
        &mut m,
        ch_b,
        Op::TryGetGlobal {
            name: s_object,
            default: None,
        },
    );
    let ch_assign = emit(
        &mut m,
        ch_b,
        Op::LoadProp {
            object: ch_obj_g,
            name: s_assign,
        },
    );
    let _ = emit(
        &mut m,
        ch_b,
        Op::Call {
            callee: ch_assign,
            this: Some(ch_obj_g),
            args: vec![ch_target, ch_p[4]],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, ch_b, Op::Return { value: None });

    let (wa_ctor, wac_b, wac_p) = add_fn(&mut m, "WidgetA", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        wac_b,
        Op::Return {
            value: Some(wac_p[2]),
        },
    );
    let (wa_render, war_b, _) = add_fn(&mut m, "render", FunctionKind::Function, 0);
    emit_void(&mut m, war_b, Op::Return { value: None });
    let (wa_on_active, wao_b, wao_p) = add_fn(&mut m, "onActive", FunctionKind::Function, 1);
    let ch_fn_val = emit(
        &mut m,
        wao_b,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 3,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    let undef_wao = emit(&mut m, wao_b, Op::LoadConst(c_undef));
    let _ = emit(
        &mut m,
        wao_b,
        Op::Call {
            callee: ch_fn_val,
            this: Some(undef_wao),
            args: vec![wao_p[2], wao_p[3]],
            kind: CallKind::Direct,
        },
    );
    let wao_render_cal = emit(
        &mut m,
        wao_b,
        Op::LoadProp {
            object: wao_p[2],
            name: s_render,
        },
    );
    let wa_on_active_render_call = InstId::new(m.insts.len() as u32);
    let _ = emit(
        &mut m,
        wao_b,
        Op::Call {
            callee: wao_render_cal,
            this: Some(wao_p[2]),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, wao_b, Op::Return { value: None });

    // 5. `WidgetB` whose uncalled `onActiveApply()` mutates `this` via the scanned `__assign` helper!
    let (wb_ctor, wbc_b, wbc_p) = add_fn(&mut m, "WidgetB", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        wbc_b,
        Op::Return {
            value: Some(wbc_p[2]),
        },
    );
    let (wb_render, wbr_b, _) = add_fn(&mut m, "renderApply", FunctionKind::Function, 0);
    emit_void(&mut m, wbr_b, Op::Return { value: None });
    let (wb_on_active, wbo_b, wbo_p) = add_fn(&mut m, "onActiveApply", FunctionKind::Function, 1);
    let tsa_fn_val = emit(
        &mut m,
        wbo_b,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 2,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    let undef_wbo = emit(&mut m, wbo_b, Op::LoadConst(c_undef));
    let _ = emit(
        &mut m,
        wbo_b,
        Op::Call {
            callee: tsa_fn_val,
            this: Some(undef_wbo),
            args: vec![wbo_p[2], wbo_p[3]],
            kind: CallKind::Direct,
        },
    );
    let wbo_render_cal = emit(
        &mut m,
        wbo_b,
        Op::LoadProp {
            object: wbo_p[2],
            name: s_render_apply,
        },
    );
    let wb_on_active_render_call = InstId::new(m.insts.len() as u32);
    let _ = emit(
        &mut m,
        wbo_b,
        Op::Call {
            callee: wbo_render_cal,
            this: Some(wbo_p[2]),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, wbo_b, Op::Return { value: None });

    // 6. `EntryAbility` with `onCreate` (calls `__assign({}, param)` and allocates `new SealedSvc()`)
    // plus uncalled `checkSealedSvc()` calling `(new SealedSvc()).ping()` (via static singleton field).
    let (ab_ctor, ac_b, ac_p) = add_fn(&mut m, "EntryAbility", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        ac_b,
        Op::Return {
            value: Some(ac_p[2]),
        },
    );
    let (on_create_fn, oc_b, oc_p) = add_fn(&mut m, "onCreate", FunctionKind::Function, 1);
    let tsa_oc = emit(
        &mut m,
        oc_b,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 2,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    let empty_shape = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let fresh_dst = emit(&mut m, oc_b, Op::AllocObject { shape: empty_shape });
    let undef_oc = emit(&mut m, oc_b, Op::LoadConst(c_undef));
    let _ = emit(
        &mut m,
        oc_b,
        Op::Call {
            callee: tsa_oc,
            this: Some(undef_oc),
            args: vec![fresh_dst, oc_p[3]],
            kind: CallKind::Direct,
        },
    );
    let svc_cls_oc = emit(
        &mut m,
        oc_b,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    let svc_new = emit(
        &mut m,
        oc_b,
        Op::Call {
            callee: svc_cls_oc,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );
    emit_void(
        &mut m,
        oc_b,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 1,
            value: svc_new,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    emit_void(&mut m, oc_b, Op::Return { value: None });

    let (check_svc_fn, cs_b, _) = add_fn(&mut m, "checkSealedSvc", FunctionKind::Function, 0);
    let cached_svc = emit(
        &mut m,
        cs_b,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 1,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    let ping_cal = emit(
        &mut m,
        cs_b,
        Op::LoadProp {
            object: cached_svc,
            name: s_ping,
        },
    );
    let svc_ping_call = InstId::new(m.insts.len() as u32);
    let _ = emit(
        &mut m,
        cs_b,
        Op::Call {
            callee: ping_cal,
            this: Some(cached_svc),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, cs_b, Op::Return { value: None });

    let (_main_fn, mm_b, _) = add_fn(&mut m, "func_main_0", FunctionKind::Function, 0);
    let _ = emit(
        &mut m,
        mm_b,
        Op::NewLexEnv {
            parent: erek_ir::EnvBase::Current,
            num_vars: 6,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    let c_one = m.consts.intern(Const::number(1.0));
    let c_two = m.consts.intern(Const::number(2.0));

    let c_ping = m.consts.intern(Const::String(s_ping));
    let c_ping_m = m.consts.intern(Const::method_ref(svc_ping));
    let svc_mem = m.consts.push_array(vec![c_ping, c_ping_m, c_one]);
    let svc_cls = emit(
        &mut m,
        mm_b,
        Op::DefineClass(Box::new(erek_ir::DefineClassData {
            ctor: svc_ctor,
            heritage: None,
            members: svc_mem,
            member_attrs: Vec::new(),
            count: 1,
        })),
    );
    emit_void(
        &mut m,
        mm_b,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            value: svc_cls,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );

    let tsa_clos = emit(
        &mut m,
        mm_b,
        Op::DefineFunc {
            env: erek_ir::EnvBase::Current,
            body: ts_assign_fn,
            captures: Vec::new(),
            length: 0,
        },
    );
    emit_void(
        &mut m,
        mm_b,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 2,
            value: tsa_clos,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );

    let ch_clos = emit(
        &mut m,
        mm_b,
        Op::DefineFunc {
            env: erek_ir::EnvBase::Current,
            body: corrupt_helper_fn,
            captures: Vec::new(),
            length: 2,
        },
    );
    emit_void(
        &mut m,
        mm_b,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 3,
            value: ch_clos,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );

    let s_on_active = m.sym.intern("onActive");
    let c_render = m.consts.intern(Const::String(s_render));
    let c_render_m = m.consts.intern(Const::method_ref(wa_render));
    let c_oa = m.consts.intern(Const::String(s_on_active));
    let c_oa_m = m.consts.intern(Const::method_ref(wa_on_active));
    let wa_mem = m
        .consts
        .push_array(vec![c_render, c_render_m, c_oa, c_oa_m, c_two]);
    let _ = emit(
        &mut m,
        mm_b,
        Op::DefineClass(Box::new(erek_ir::DefineClassData {
            ctor: wa_ctor,
            heritage: None,
            members: wa_mem,
            member_attrs: Vec::new(),
            count: 2,
        })),
    );

    let s_on_active_apply = m.sym.intern("onActiveApply");
    let c_ra = m.consts.intern(Const::String(s_render_apply));
    let c_ra_m = m.consts.intern(Const::method_ref(wb_render));
    let c_oaa = m.consts.intern(Const::String(s_on_active_apply));
    let c_oaa_m = m.consts.intern(Const::method_ref(wb_on_active));
    let wb_mem = m
        .consts
        .push_array(vec![c_ra, c_ra_m, c_oaa, c_oaa_m, c_two]);
    let _ = emit(
        &mut m,
        mm_b,
        Op::DefineClass(Box::new(erek_ir::DefineClassData {
            ctor: wb_ctor,
            heritage: None,
            members: wb_mem,
            member_attrs: Vec::new(),
            count: 2,
        })),
    );

    let s_stage = m.sym.intern("BaseStage");
    let uiab_g = emit(
        &mut m,
        mm_b,
        Op::TryGetGlobal {
            name: s_stage,
            default: None,
        },
    );
    let s_oc = m.sym.intern("onCreate");
    let c_oc = m.consts.intern(Const::String(s_oc));
    let c_oc_m = m.consts.intern(Const::method_ref(on_create_fn));
    let s_cs = m.sym.intern("checkSealedSvc");
    let c_cs = m.consts.intern(Const::String(s_cs));
    let c_cs_m = m.consts.intern(Const::method_ref(check_svc_fn));
    let ab_mem = m.consts.push_array(vec![c_oc, c_oc_m, c_cs, c_cs_m, c_two]);
    let _ = emit(
        &mut m,
        mm_b,
        Op::DefineClass(Box::new(erek_ir::DefineClassData {
            ctor: ab_ctor,
            heritage: Some(uiab_g),
            members: ab_mem,
            member_attrs: Vec::new(),
            count: 2,
        })),
    );
    emit_void(&mut m, mm_b, Op::Return { value: None });

    let (aug, harness_fid) = append_stage_harness(m, cid, ab_ctor, on_create_fn);
    let links = ModuleLinkTable::build_with_harness(&aug, Some(harness_fid));
    let base = CallGraph::build_with_links(&aug, &links);
    let cfg = PtaConfig {
        harness_func: Some(harness_fid),
        ..PtaConfig::default()
    };
    let (pta_cg, tables, stats) =
        analyze_with_links_and_roots(&aug, &links, &base, &cfg, None).into_parts();
    assert!(!stats.capped);
    let oracle = Rung2AliasOracle::new(&aug, tables, stats);
    let closed = oracle
        .closed_dispatch()
        .expect("whole-module closed dispatch");

    // `SealedSvc` MUST stay sealed despite dead `Object.assign(obj.prop, src)`,
    // empty-arg `defineProperty()`, `this: None` `__defineGetter__`, `NewSpread` `Proxy`,
    // and `__assign({}, param)`!
    assert!(
        closed.is_call_closed(svc_ping_call),
        "unscanned dead mutators + clean __assign must NOT abort whole-module sealing for SealedSvc"
    );
    let svc_edge = pta_cg.edge_at(svc_ping_call).expect("svc ping edge");
    assert_eq!(svc_edge.targets, CallTargets::Resolved(vec![svc_ping]));
    assert!(svc_edge.resolution_complete);

    // `WidgetA` (uncalled `onActive` mutating `this` via unscanned `corruptSelfViaProp`)
    // and `WidgetB` (uncalled `onActiveApply` mutating `this` via scanned `__assign`)
    // MUST both be unsealed!
    assert!(
        !closed.is_call_closed(wa_on_active_render_call),
        "uncalled WidgetA.onActive mutating `this` via helper must unseal WidgetA"
    );
    assert!(
        !closed.is_call_closed(wb_on_active_render_call),
        "uncalled WidgetB.onActiveApply mutating `this` via __assign must unseal WidgetB"
    );
}
