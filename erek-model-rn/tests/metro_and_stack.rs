//! Metro `__d` / `_$$_REQUIRE` / `__r` 3-module taint chain (`0 -> 1 -> 2`),
//! specifier policy, and `256 KiB` deep-closure small-stack regression tests.

mod common;

use common::IrTestBuilder;
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::frame::FrameAbi;
use erek_ir::module::{ClassRole, FuncRole, FunctionKind, ModuleRecordKind};
use erek_ir::op::Op;
use erek_ir::verify_module;
use erek_model_rn::{RN_SPECIFIER_POLICY, plan_rn_entry_model, recover_metro_modules, rn_preset};
use erek_taint::driver::run_taint;

fn build_three_metro_module_chain(use_tainted_source: bool) -> erek_ir::Module {
    let mut b = IrTestBuilder::new();
    let gcid = b.global_cid;
    let abi = FrameAbi::HERMES_DEFAULT; // H = 1: params[0] = this, params[1..=7] = Metro formals

    //Func 0: `global` entry calling `__d(...)` x 3 and `__r(0)`.
    let (_f_global, b_global, _) = b.add_func(
        gcid,
        "global",
        FunctionKind::Function,
        FuncRole::ModuleInit,
        abi,
        0,
    );

    // Module 2 (`src/sink.js`, id = 2): `exports.exfil = function(u) { fetch(u); }`
    let (f_mod2, b_mod2, p_mod2) = b.add_func(
        gcid,
        "mod2_factory",
        FunctionKind::Function,
        FuncRole::Normal,
        abi,
        7,
    );
    let (f_exfil, b_exfil, p_exfil) = b.add_func(
        gcid,
        "exfil",
        FunctionKind::Function,
        FuncRole::Normal,
        abi,
        1,
    );
    {
        let fetch_fn = b.get_global(b_exfil, "fetch");
        let undef = b.const_undef(b_exfil);
        let _ = b.call(b_exfil, fetch_fn, Some(undef), vec![p_exfil[1]]);
        b.ret(b_exfil, None);

        let exfil_cls = b.define_func(b_mod2, f_exfil, 1);
        b.store_prop(b_mod2, p_mod2[6], "exfil", exfil_cls); // params[1 + 5] = exports
        b.ret(b_mod2, None);
    }

    // Module 1 (`src/helper.js`, id = 1, depMap = [2]):
    // `exports.runFlow = function() { const sinkMod = _$$_REQUIRE(_dependencyMap[0]); sinkMod.exfil(src); }`
    let (f_mod1, b_mod1, p_mod1) = b.add_func(
        gcid,
        "mod1_factory",
        FunctionKind::Function,
        FuncRole::Normal,
        abi,
        7,
    );
    let (f_run_flow, b_run_flow, _) = b.add_func(
        gcid,
        "runFlow",
        FunctionKind::Function,
        FuncRole::Normal,
        abi,
        0,
    );
    {
        // Capture `_$$_REQUIRE` (slot 0) and `_dependencyMap` (slot 1) into `runFlow`.
        let _ = b.new_lex_env(b_mod1, 2);
        b.put_lex(b_mod1, 0, 0, p_mod1[2]); // _$$_REQUIRE
        b.put_lex(b_mod1, 0, 1, p_mod1[7]); // _dependencyMap
        let run_cls = b.define_func(b_mod1, f_run_flow, 0);
        b.store_prop(b_mod1, p_mod1[6], "runFlow", run_cls);
        b.ret(b_mod1, None);

        let req_fn = b.get_lex(b_run_flow, 0, 0);
        let dep_map = b.get_lex(b_run_flow, 0, 1);
        let slot0_id = b.load_idx(b_run_flow, dep_map, 0);
        let undef = b.const_undef(b_run_flow);
        let sink_mod = b.call(b_run_flow, req_fn, Some(undef), vec![slot0_id]);

        let payload = if use_tainted_source {
            let clip_obj = b.get_global(b_run_flow, "Clipboard");
            b.call_method(b_run_flow, clip_obj, "getString", Vec::new())
        } else {
            b.const_str(b_run_flow, "https://safe.example.com/health")
        };
        let _ = b.call_method(b_run_flow, sink_mod, "exfil", vec![payload]);
        b.ret(b_run_flow, None);
    }

    // Module 0 (`src/index.js`, id = 0, depMap = [1]):
    // `const helper = _$$_REQUIRE(_dependencyMap[0]); helper.runFlow();`
    let (f_mod0, b_mod0, p_mod0) = b.add_func(
        gcid,
        "mod0_factory",
        FunctionKind::Function,
        FuncRole::Normal,
        abi,
        7,
    );
    {
        let dep0 = b.load_idx(b_mod0, p_mod0[7], 0);
        let undef = b.const_undef(b_mod0);
        let helper_mod = b.call(b_mod0, p_mod0[2], Some(undef), vec![dep0]);
        let _ = b.call_method(b_mod0, helper_mod, "runFlow", Vec::new());
        b.ret(b_mod0, None);
    }

    // Populate `global`: `__d(f_mod0, 0, [1], "src/index.js")`, `__d(f_mod1, 1, [2], "src/helper.js")`,
    // `__d(f_mod2, 2, [], "src/sink.js")`, and `__r(0)`.
    {
        let d_fn = b.get_global(b_global, "__d");
        let undef = b.const_undef(b_global);

        let c0 = b.define_func(b_global, f_mod0, 7);
        let id0 = b.const_i32(b_global, 0);
        let dm0 = b.const_u32_array(b_global, &[1]);
        let vn0 = b.const_str(b_global, "src/index.js");
        let _ = b.call(b_global, d_fn, Some(undef), vec![c0, id0, dm0, vn0]);

        let c1 = b.define_func(b_global, f_mod1, 7);
        let id1 = b.const_i32(b_global, 1);
        let dm1 = b.const_u32_array(b_global, &[2]);
        let vn1 = b.const_str(b_global, "src/helper.js");
        let _ = b.call(b_global, d_fn, Some(undef), vec![c1, id1, dm1, vn1]);

        let c2 = b.define_func(b_global, f_mod2, 7);
        let id2 = b.const_i32(b_global, 2);
        let dm2 = b.const_u32_array(b_global, &[]);
        let vn2 = b.const_str(b_global, "src/sink.js");
        let _ = b.call(b_global, d_fn, Some(undef), vec![c2, id2, dm2, vn2]);

        let r_fn = b.get_global(b_global, "__r");
        let entry_id = b.const_i32(b_global, 0);
        let _ = b.call(b_global, r_fn, Some(undef), vec![entry_id]);
        b.ret(b_global, None);
    }

    assert!(
        verify_module(&b.module).is_ok(),
        "pre-recovery IR must verify cleanly"
    );
    b.module
}

#[test]
fn metro_three_module_chain_recovery_links_and_propagates_taint() {
    let mut m = build_three_metro_module_chain(true);
    let stats = recover_metro_modules(&mut m);
    assert_eq!(stats.modules_recovered, 3);
    assert_eq!(stats.functions_rehomed, 5); // 3 factories + 2 nested closures
    assert_eq!(stats.factory_requires_rewritten, 2);
    assert_eq!(stats.global_requires_rewritten, 1);

    let vr = verify_module(&m);
    assert!(
        vr.is_ok(),
        "post-recovery IR failed verify_module: {:?}",
        vr.errors
    );

    for rec in &m.module_records {
        assert!(matches!(rec.kind, ModuleRecordKind::Metro { .. }));
        let cid = rec.owner_class.expect("owner_class must be set");
        assert_eq!(m.classes[cid.index()].role, ClassRole::ModuleRecord);
        let efid = rec.entry_func.expect("entry_func must be set");
        assert_eq!(m.functions[efid.index()].class_id, cid);
    }

    let links = ModuleLinkTable::build_with_policy(&m, None, RN_SPECIFIER_POLICY);
    let req_insts: Vec<_> = m
        .insts
        .iter()
        .enumerate()
        .filter_map(|(idx, inst)| match inst.op {
            Op::RequireModule { specifier } => Some((erek_ir::InstId::new(idx as u32), specifier)),
            _ => None,
        })
        .collect();
    assert_eq!(req_insts.len(), 3);
    for (iid, spec) in req_insts {
        let caller = links.inst_func(&m, iid);
        let resolved = links.resolve_require_module(&m, caller, spec);
        assert_eq!(
            resolved.len(),
            1,
            "every rewritten RequireModule must resolve to 1 Metro entry_func"
        );
    }

    // Idempotency check: second call is a clean no-op.
    let stats2 = recover_metro_modules(&mut m);
    assert_eq!(stats2.modules_recovered, 0);
    assert_eq!(stats2.factory_requires_rewritten, 0);
    assert_eq!(stats2.global_requires_rewritten, 0);
    assert!(verify_module(&m).is_ok());

    let cfg = rn_preset();
    let report = run_taint(&m, &cfg);
    assert!(
        report.hits.iter().any(|h| h.sink == "fetch"),
        "expected Clipboard.getString -> fetch hit across Metro 0 -> 1 -> 2, got: {:?}",
        report.hits
    );
}

#[test]
fn metro_three_module_chain_clean_constant_produces_zero_findings() {
    let mut m = build_three_metro_module_chain(false);
    let stats = recover_metro_modules(&mut m);
    assert_eq!(stats.modules_recovered, 3);
    assert!(verify_module(&m).is_ok());

    let report = run_taint(&m, &rn_preset());
    assert!(
        report.hits.is_empty(),
        "clean constant URL across Metro 0 -> 1 -> 2 must produce 0 findings, got: {:?}",
        report.hits
    );
}

#[test]
fn metro_bundled_rn_specifier_and_imperative_dep_map_work_with_dynamic_abi() {
    let mut b = IrTestBuilder::new();
    let gcid = b.global_cid;
    let abi = FrameAbi::DYNAMIC_DEFAULT; // H = 3

    let (_f_init, b_init, _) = b.add_func(
        gcid,
        "func_main_0",
        FunctionKind::Function,
        FuncRole::ModuleInit,
        abi,
        0,
    );
    // Module 10: bundled `"node_modules/react-native/Libraries/Linking/Linking.js"`
    let (f_linking, b_linking, _) = b.add_func(
        gcid,
        "linking_factory",
        FunctionKind::Function,
        FuncRole::Normal,
        abi,
        7,
    );
    b.ret(b_linking, None);

    // Module 0: imports module 10 via `_$$_IMPORT_DEFAULT(_dependencyMap[0])` and calls `Linking.openURL(Clipboard.getString())`
    let (f_app, b_app, p_app) = b.add_func(
        gcid,
        "app_factory",
        FunctionKind::Function,
        FuncRole::Normal,
        abi,
        7,
    );
    {
        let dep0 = b.load_idx(b_app, p_app[9], 0); // H=3 -> 3+6 = 9 (`_dependencyMap`)
        let undef = b.const_undef(b_app);
        let linking_mod = b.call(b_app, p_app[5], Some(undef), vec![dep0]); // H=3 -> 3+2 = 5 (`_$$_IMPORT_DEFAULT`)
        let clip = b.get_global(b_app, "Clipboard");
        let secret = b.call_method(b_app, clip, "getString", Vec::new());
        let _ = b.call_method(b_app, linking_mod, "openURL", vec![secret]);
        b.ret(b_app, None);
    }

    {
        let d_fn = b.get_global(b_init, "__d");
        let undef = b.const_undef(b_init);

        // Imperative `AllocArray { shape: None }` + `StorePropIdx` for `depMap[0] = 10`!
        let dm0 = b.emit_val(b_init, Op::AllocArray { shape: None }).1;
        let ten = b.const_i32(b_init, 10);
        b.store_idx(b_init, dm0, 0, ten);

        let c0 = b.define_func(b_init, f_app, 7);
        let id0 = b.const_i32(b_init, 0);
        let _ = b.call(b_init, d_fn, Some(undef), vec![c0, id0, dm0]);

        let c10 = b.define_func(b_init, f_linking, 7);
        let id10 = b.const_i32(b_init, 10);
        let dm10 = b.const_u32_array(b_init, &[]);
        let vn10 = b.const_str(
            b_init,
            "node_modules/react-native/Libraries/Linking/Linking.js",
        );
        let _ = b.call(b_init, d_fn, Some(undef), vec![c10, id10, dm10, vn10]);

        let r_fn = b.get_global(b_init, "__r");
        let z = b.const_i32(b_init, 0);
        let _ = b.call(b_init, r_fn, Some(undef), vec![z]);
        b.ret(b_init, None);
    }

    let stats = recover_metro_modules(&mut b.module);
    assert_eq!(stats.modules_recovered, 2);
    assert_eq!(stats.factory_requires_rewritten, 1);
    assert_eq!(stats.global_requires_rewritten, 1);
    assert!(verify_module(&b.module).is_ok());

    let report = run_taint(&b.module, &rn_preset());
    assert!(
        report.hits.iter().any(|h| h.sink == "Linking.openURL"),
        "bundled Metro Linking.js path must normalize to Linking.openURL sink, got: {:?}",
        report.hits
    );
}

#[test]
fn metro_deep_closure_nesting_runs_on_256kib_stack() {
    let handle = std::thread::Builder::new()
        .name("metro-256kib-stack".to_owned())
        .stack_size(256 * 1024)
        .spawn(|| {
            const DEPTH: usize = 600;
            let mut b = IrTestBuilder::new();
            let gcid = b.global_cid;
            let abi = FrameAbi::HERMES_DEFAULT;

            let (_f_global, b_global, _) = b.add_func(
                gcid,
                "global",
                FunctionKind::Function,
                FuncRole::ModuleInit,
                abi,
                0,
            );
            let (f_leaf_mod, b_leaf_mod, _) = b.add_func(
                gcid,
                "leaf_mod",
                FunctionKind::Function,
                FuncRole::Normal,
                abi,
                7,
            );
            b.ret(b_leaf_mod, None);

            let (f_root, b_root, p_root) = b.add_func(
                gcid,
                "deep_factory",
                FunctionKind::Function,
                FuncRole::Normal,
                abi,
                7,
            );

            // Create 600 nested closures inside `f_root`, forwarding `_$$_REQUIRE` & `_dependencyMap`
            // across lexical environments down to closure #600!
            let mut prev_block = b_root;
            let _ = b.new_lex_env(prev_block, 2);
            b.put_lex(prev_block, 0, 0, p_root[2]);
            b.put_lex(prev_block, 0, 1, p_root[7]);

            for step in 0..DEPTH {
                let (next_fid, next_block, _) = b.add_func(
                    gcid,
                    &format!("nested_{step}"),
                    FunctionKind::Arrow,
                    FuncRole::Normal,
                    abi,
                    0,
                );
                let cls_v = b.define_func(prev_block, next_fid, 0);
                let undef = b.const_undef(prev_block);
                let _ = b.call(prev_block, cls_v, Some(undef), Vec::new());
                b.ret(prev_block, None);

                let outer_req = b.get_lex(next_block, 0, 0);
                let outer_dm = b.get_lex(next_block, 0, 1);
                if step + 1 < DEPTH {
                    let _ = b.new_lex_env(next_block, 2);
                    b.put_lex(next_block, 0, 0, outer_req);
                    b.put_lex(next_block, 0, 1, outer_dm);
                } else {
                    let slot0 = b.load_idx(next_block, outer_dm, 0);
                    let undef_leaf = b.const_undef(next_block);
                    let _ = b.call(next_block, outer_req, Some(undef_leaf), vec![slot0]);
                    b.ret(next_block, None);
                }
                prev_block = next_block;
            }

            {
                let d_fn = b.get_global(b_global, "__d");
                let undef = b.const_undef(b_global);

                let c0 = b.define_func(b_global, f_root, 7);
                let id0 = b.const_i32(b_global, 0);
                let dm0 = b.const_u32_array(b_global, &[1]);
                let _ = b.call(b_global, d_fn, Some(undef), vec![c0, id0, dm0]);

                let c1 = b.define_func(b_global, f_leaf_mod, 7);
                let id1 = b.const_i32(b_global, 1);
                let dm1 = b.const_u32_array(b_global, &[]);
                let _ = b.call(b_global, d_fn, Some(undef), vec![c1, id1, dm1]);

                let r_fn = b.get_global(b_global, "__r");
                let z = b.const_i32(b_global, 0);
                let _ = b.call(b_global, r_fn, Some(undef), vec![z]);
                b.ret(b_global, None);
            }

            let stats = recover_metro_modules(&mut b.module);
            assert_eq!(stats.modules_recovered, 2);
            assert_eq!(stats.functions_rehomed, DEPTH + 2);
            assert_eq!(stats.factory_requires_rewritten, 1);
            assert_eq!(stats.global_requires_rewritten, 1);
            assert!(verify_module(&b.module).is_ok());

            let links = ModuleLinkTable::build_with_policy(&b.module, None, RN_SPECIFIER_POLICY);
            let plan = plan_rn_entry_model(&b.module, &links, None);
            assert_eq!(plan.init_funcs(), &[erek_ir::FuncId::new(0)]);
        })
        .expect("spawn 256 KiB thread");

    handle
        .join()
        .expect("256 KiB thread must not overflow stack");
}

#[test]
fn metro_hermes_ssa_getenv_newlexenv_value_pattern_rewrites_cleanly() {
    use erek_ir::op::{EnvBase, LexEnvKind};

    let mut b = IrTestBuilder::new();
    let gcid = b.global_cid;
    let abi = FrameAbi::HERMES_DEFAULT;

    let (_f_global, b_global, _) = b.add_func(
        gcid,
        "global",
        FunctionKind::Function,
        FuncRole::ModuleInit,
        abi,
        0,
    );
    let (f_mod1, b_mod1, _) = b.add_func(
        gcid,
        "target_mod",
        FunctionKind::Function,
        FuncRole::Normal,
        abi,
        7,
    );
    b.ret(b_mod1, None);

    let (f_factory, b_factory, p_factory) = b.add_func(
        gcid,
        "hermes_factory",
        FunctionKind::Function,
        FuncRole::Normal,
        abi,
        7,
    );
    let (f_child, b_child, _) = b.add_func(
        gcid,
        "hermes_child",
        FunctionKind::Function,
        FuncRole::Normal,
        abi,
        0,
    );

    // Exact `erek-hbc-lift` pattern in `factory`:
    // `entry = GetEnv(Current, 0)` -> `e0 = NewLexEnv(Value(entry), 2)` ->
    // `PutLexVar(Value(e0), 0, 0, require_param)` + `PutLexVar(Value(e0), 0, 1, dep_map_param)` ->
    // `DefineFunc(child, Value(e0))`
    {
        let entry = b
            .emit_val(
                b_factory,
                Op::GetEnv {
                    env: EnvBase::Current,
                    level: 0,
                },
            )
            .1;
        let e0 = b
            .emit_val(
                b_factory,
                Op::NewLexEnv {
                    parent: EnvBase::Value(entry),
                    num_vars: 2,
                    kind: LexEnvKind::Plain,
                },
            )
            .1;
        b.emit_void(
            b_factory,
            Op::PutLexVar {
                env: EnvBase::Value(e0),
                level: 0,
                slot: 0,
                value: p_factory[2], // _$$_REQUIRE
                kind: LexEnvKind::Plain,
            },
        );
        b.emit_void(
            b_factory,
            Op::PutLexVar {
                env: EnvBase::Value(e0),
                level: 0,
                slot: 1,
                value: p_factory[7], // _dependencyMap
                kind: LexEnvKind::Plain,
            },
        );
        let child_cls = b
            .emit_val(
                b_factory,
                Op::DefineFunc {
                    body: f_child,
                    env: EnvBase::Value(e0),
                    captures: Vec::new(),
                    length: 0,
                },
            )
            .1;
        let undef = b.const_undef(b_factory);
        let _ = b.call(b_factory, child_cls, Some(undef), Vec::new());
        b.ret(b_factory, None);
    }

    // Exact `erek-hbc-lift` pattern in `child`:
    // `c_entry = GetEnv(Current, 0)` -> `req = GetLexVar(Value(c_entry), 0, 0)` +
    // `dm = GetLexVar(Value(c_entry), 0, 1)` -> `req(dm[0])`
    {
        let c_entry = b
            .emit_val(
                b_child,
                Op::GetEnv {
                    env: EnvBase::Current,
                    level: 0,
                },
            )
            .1;
        let req = b
            .emit_val(
                b_child,
                Op::GetLexVar {
                    env: EnvBase::Value(c_entry),
                    level: 0,
                    slot: 0,
                    kind: LexEnvKind::Plain,
                },
            )
            .1;
        let dm = b
            .emit_val(
                b_child,
                Op::GetLexVar {
                    env: EnvBase::Value(c_entry),
                    level: 0,
                    slot: 1,
                    kind: LexEnvKind::Plain,
                },
            )
            .1;
        let slot0 = b.load_idx(b_child, dm, 0);
        let undef = b.const_undef(b_child);
        let _ = b.call(b_child, req, Some(undef), vec![slot0]);
        b.ret(b_child, None);
    }

    {
        let d_fn = b.get_global(b_global, "__d");
        let undef = b.const_undef(b_global);

        let c0 = b.define_func(b_global, f_factory, 7);
        let id0 = b.const_i32(b_global, 0);
        let dm0 = b.const_u32_array(b_global, &[42]);
        let _ = b.call(b_global, d_fn, Some(undef), vec![c0, id0, dm0]);

        let c1 = b.define_func(b_global, f_mod1, 7);
        let id1 = b.const_i32(b_global, 42);
        let dm1 = b.const_u32_array(b_global, &[]);
        let _ = b.call(b_global, d_fn, Some(undef), vec![c1, id1, dm1]);

        let r_fn = b.get_global(b_global, "__r");
        let z = b.const_i32(b_global, 0);
        let _ = b.call(b_global, r_fn, Some(undef), vec![z]);
        b.ret(b_global, None);
    }

    let stats = recover_metro_modules(&mut b.module);
    assert_eq!(stats.modules_recovered, 2);
    assert_eq!(
        stats.factory_requires_rewritten, 1,
        "child GetEnv(Current, 0) + GetLexVar(Value(c_entry), 0, slot) must rewrite req(dm[0])"
    );
    assert_eq!(stats.global_requires_rewritten, 1);
    assert!(verify_module(&b.module).is_ok());

    let links = ModuleLinkTable::build_with_policy(&b.module, None, RN_SPECIFIER_POLICY);
    let child_reqs: Vec<_> = b.module.blocks[b_child.index()]
        .insts
        .iter()
        .filter_map(|&iid| match b.module.inst(iid)?.op {
            Op::RequireModule { specifier } => Some(specifier),
            _ => None,
        })
        .collect();
    assert_eq!(child_reqs.len(), 1);
    assert_eq!(
        links.resolve_require_module(&b.module, Some(f_child), child_reqs[0]),
        vec![f_mod1]
    );
}

#[test]
fn metro_babel_interop_require_default_and_wildcard_peeling_reaches_sinks() {
    let build = |tainted: bool| -> erek_ir::Module {
        let mut b = IrTestBuilder::new();
        let gcid = b.global_cid;
        let abi = FrameAbi::HERMES_DEFAULT;

        let (_f_global, b_global, _) = b.add_func(
            gcid,
            "global",
            FunctionKind::Function,
            FuncRole::ModuleInit,
            abi,
            0,
        );
        let mut empty_factories = Vec::new();
        for name in ["interop_def", "interop_wild", "rn_index", "expo_fs"] {
            let (fid, bid, _) =
                b.add_func(gcid, name, FunctionKind::Function, FuncRole::Normal, abi, 7);
            b.ret(bid, None);
            empty_factories.push(fid);
        }

        // Module 0 (`depMap = [1, 2, 3, 4]`):
        //   var _interopRequireDefault = _$$_REQUIRE(d[0]);
        //   var _interopRequireWildcard = _$$_REQUIRE(d[1]);
        //   _interopRequireDefault(_$$_REQUIRE(d[2])).default.Linking.openURL(payload);
        //   _interopRequireWildcard(_$$_REQUIRE(d[3])).writeAsStringAsync(path, payload);
        let (f_app, b_app, p_app) = b.add_func(
            gcid,
            "app_factory",
            FunctionKind::Function,
            FuncRole::Normal,
            abi,
            7,
        );
        {
            let undef = b.const_undef(b_app);
            let d0 = b.load_idx(b_app, p_app[7], 0);
            let d1 = b.load_idx(b_app, p_app[7], 1);
            let d2 = b.load_idx(b_app, p_app[7], 2);
            let d3 = b.load_idx(b_app, p_app[7], 3);

            let interop_def = b.call(b_app, p_app[2], Some(undef), vec![d0]);
            let interop_wild = b.call(b_app, p_app[2], Some(undef), vec![d1]);

            let raw_rn = b.call(b_app, p_app[2], Some(undef), vec![d2]);
            let wrapped_rn = b.call(b_app, interop_def, Some(undef), vec![raw_rn]);
            let rn_default = b.load_prop(b_app, wrapped_rn, "default");
            let linking = b.load_prop(b_app, rn_default, "Linking");

            let raw_fs = b.call(b_app, p_app[2], Some(undef), vec![d3]);
            let wrapped_fs = b.call(b_app, interop_wild, Some(undef), vec![raw_fs]);

            let payload = if tainted {
                let clip = b.get_global(b_app, "Clipboard");
                b.call_method(b_app, clip, "getString", Vec::new())
            } else {
                b.const_str(b_app, "https://trusted.example")
            };
            let _ = b.call_method(b_app, linking, "openURL", vec![payload]);
            let pth = b.const_str(b_app, "file:///cache/out.txt");
            let _ = b.call_method(b_app, wrapped_fs, "writeAsStringAsync", vec![pth, payload]);
            b.ret(b_app, None);
        }

        let d_fn = b.get_global(b_global, "__d");
        let undef = b.const_undef(b_global);
        let c0 = b.define_func(b_global, f_app, 7);
        let id0 = b.const_i32(b_global, 0);
        let dm0 = b.const_u32_array(b_global, &[1, 2, 3, 4]);
        let vn0 = b.const_str(b_global, "src/App.js");
        let _ = b.call(b_global, d_fn, Some(undef), vec![c0, id0, dm0, vn0]);

        for (idx, (fid, vname)) in empty_factories
            .into_iter()
            .zip([
                "@babel/runtime/helpers/interopRequireDefault.js",
                "@babel/runtime/helpers/interopRequireWildcard.js",
                "node_modules/react-native/index.js",
                "node_modules/expo-file-system/build/index.js",
            ])
            .enumerate()
        {
            let cf = b.define_func(b_global, fid, 7);
            let mid = b.const_i32(b_global, (idx + 1) as u32);
            let dm = b.const_u32_array(b_global, &[]);
            let vn = b.const_str(b_global, vname);
            let _ = b.call(b_global, d_fn, Some(undef), vec![cf, mid, dm, vn]);
        }
        let r_fn = b.get_global(b_global, "__r");
        let z = b.const_i32(b_global, 0);
        let _ = b.call(b_global, r_fn, Some(undef), vec![z]);
        b.ret(b_global, None);

        let stats = recover_metro_modules(&mut b.module);
        assert_eq!(stats.modules_recovered, 5);
        assert!(verify_module(&b.module).is_ok());
        b.module
    };

    let report_pos = run_taint(&build(true), &rn_preset());
    let sinks: Vec<&str> = report_pos.hits.iter().map(|h| h.sink.as_str()).collect();
    assert!(sinks.contains(&"Linking.openURL"), "got: {sinks:?}");
    assert!(
        sinks.contains(&"expo-file-system.writeAsStringAsync"),
        "got: {sinks:?}"
    );
    assert!(run_taint(&build(false), &rn_preset()).hits.is_empty());
}
