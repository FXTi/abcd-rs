//! Whole-app OHOS harness demand base-ctx & singleton sealing under unrelated mutators.

use super::*;
use erek_analysis::callgraph::{ClosedDispatchIndex, NoAliasOracle};
use erek_ir::op::{CmpOp, DefineClassData, EnvBase, LexEnvKind, MemberAttrs, ModuleVarKind};
use erek_ir::{
    ClassData, EsModule, ExportDecl, FunctionData, FunctionKind, ImportDecl, ModuleRequest,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SingletonMutatorScenario {
    /// Unrelated `Object.assign(dst, src)` + external `@ohos:web.webview` & OHPM `@network/grs/index`
    /// `DynamicImport`s + dead `deadMerge(a, b)`: `getMgr().run()` MUST certify closed!
    UnrelatedMutatorAndExternalDynImport,
    /// `Object.assign(getMgr(), evil)` directly monkey-patches singleton -> MUST stay open!
    DirectObjectAssignOnSingleton,
    /// `globalThis.leaked = getMgr()` + `Object.assign(hostObj, evil)` -> MUST stay open!
    HostEscapedSingleton,
}

#[test]
fn ohos_harness_demand_base_ctx_and_pta_closed_dispatch_singleton_sealing() {
    for scenario in [
        SingletonMutatorScenario::UnrelatedMutatorAndExternalDynImport,
        SingletonMutatorScenario::DirectObjectAssignOnSingleton,
        SingletonMutatorScenario::HostEscapedSingleton,
    ] {
        let mut m = Module::new();
        for (desc, name) in [
            (
                "L@bundle:app/entry/ets/pages/Index;",
                "@bundle:app/entry/ets/pages/Index",
            ),
            (
                "L@bundle:app/entry/ets/service/Mgr;",
                "@bundle:app/entry/ets/service/Mgr",
            ),
            (
                "Lpkg_modules/.ohpm/@network+grs@1.0.0/pkg_modules/@network/grs/src/main/ets/Index;",
                "pkg_modules/.ohpm/@network+grs@1.0.0/pkg_modules/@network/grs/src/main/ets/Index",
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
        let mgr_req_sym = m.sym.intern("@bundle:app/entry/ets/service/Mgr");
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

        // OHPM `@network/grs` record dynamically imported via `"@network/grs/index"`:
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

        // `Index` record: `EntryAbility extends UIAbility` with `onCreate` & uncalled `customAction`.
        let (ab_ctor, ac_b, ac_p) = add_rec_fn(
            &mut m,
            cid_index,
            "EntryAbility",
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
        for spec in ["@ohos:web.webview", "@network/grs/index"] {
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
        let s_uiab = m.sym.intern("UIAbility");
        let uiab_g = emit(
            &mut m,
            im_b,
            Op::TryGetGlobal {
                name: s_uiab,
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

        let (aug, harness_fid) = synth_cloned(&m, None).expect("harness");
        let links = ohos_links_with_harness(&aug, Some(harness_fid));
        let base = ohos_cg_with_links(&aug, &links);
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

        // Dynamically imported OHPM `grsBoot` MUST be externally invocable (`NONE` activated),
        // while internal `getMgr` is sealed when not escaped!
        assert!(
            oracle.is_func_externally_invocable(grs_boot_fn),
            "OHPM DynamicImport('@network/grs/index') must activate grsBoot at NONE"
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
                    "unrelated Object.assign + external/OHPM DynamicImport must keep Mgr sealed"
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
