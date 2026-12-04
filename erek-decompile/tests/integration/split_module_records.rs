//! Integration tests for first-class [`erek_ir::ModuleRecord`] /
//! [`erek_ir::ClassRole::ModuleRecord`] support in `--split-modules` and
//! single-slot `this`-receiver frame ABI generator/async decompilation (`#110`, `ADR-26`).

use std::collections::BTreeMap;

use erek_decompile::split::strip_known_ext;
use erek_decompile::{
    EmitOptions, SplitFileKind, SplitPathPolicy, decompile_module, decompile_module_split,
    decompile_module_split_each, decompile_module_to_writer,
};
use erek_ir::consts::Const;
use erek_ir::frame::FrameAbi;
use erek_ir::function::{Block, DebugData, FunctionData, Inst, Value, ValueDef};
use erek_ir::id::{BlockId, ClassId, FuncId, InstId, ValueId};
use erek_ir::module::{
    ClassData, ClassRole, Dialect, EsModule, ExportDecl, FieldData, FuncRole, FunctionKind,
    Modifiers, Module, ModuleRecord, ModuleRecordKind,
};
use erek_ir::op::{BinOp, CallKind, EnvBase, Op};
use erek_ir::ty::Ty;

fn add_class(m: &mut Module, desc: &str, role: ClassRole) -> ClassId {
    let cid = ClassId::new(m.classes.len() as u32);
    let sym = m.sym.intern(desc);
    let mut cls = ClassData::new(sym, sym);
    cls.role = role;
    m.classes.push(cls);
    cid
}

fn add_func_1slot_this(
    m: &mut Module,
    cid: ClassId,
    name: &str,
    kind: FunctionKind,
    role: FuncRole,
    formal_names: &[&str],
) -> (FuncId, ValueId, Vec<ValueId>) {
    let fid = FuncId::new(m.functions.len() as u32);
    let name_sym = m.sym.intern(name);
    let mut fd = FunctionData::with_dialect(cid, name_sym, kind, Dialect::DynamicEcma);
    fd.frame_abi = FrameAbi::HERMES_DEFAULT;
    fd.role = role;

    let bid = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    fd.blocks.push(bid);

    if !formal_names.is_empty() {
        let param_syms = formal_names.iter().map(|s| m.sym.intern(s)).collect();
        fd.debug = Some(DebugData {
            param_names: param_syms,
            ..DebugData::default()
        });
    }

    m.functions.push(fd);
    m.classes[cid.index()].methods.push(fid);

    let this_vid = push_param(m, fid);
    let formals = (0..formal_names.len())
        .map(|_| push_param(m, fid))
        .collect();
    (fid, this_vid, formals)
}

fn push_param(m: &mut Module, fid: FuncId) -> ValueId {
    let idx = m.func(fid).unwrap().params.len() as u16;
    let vid = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::Param(idx),
        ty: Ty::Any,
    });
    m.func_mut(fid).unwrap().params.push(vid);
    vid
}

fn entry_block(m: &Module, fid: FuncId) -> BlockId {
    m.func(fid).unwrap().blocks[0]
}

fn emit_val(m: &mut Module, b: BlockId, op: Op) -> ValueId {
    let iid = InstId::new(m.insts.len() as u32);
    let vid = ValueId::new(m.values.len() as u32);
    m.insts.push(Inst {
        op,
        result: Some(vid),
        block: b,
        loc: None,
    });
    m.values.push(Value {
        def: ValueDef::Inst(iid),
        ty: Ty::Any,
    });
    m.block_mut(b).unwrap().insts.push(iid);
    vid
}

fn emit_void(m: &mut Module, b: BlockId, op: Op) {
    let iid = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op,
        result: None,
        block: b,
        loc: None,
    });
    m.block_mut(b).unwrap().insts.push(iid);
}

fn emit_const_i32(m: &mut Module, b: BlockId, n: u32) -> ValueId {
    let cid = m.consts.push(Const::Int32(n));
    emit_val(m, b, Op::LoadConst(cid))
}

fn emit_const_str(m: &mut Module, b: BlockId, s: &str) -> ValueId {
    let sym = m.sym.intern(s);
    let cid = m.consts.push(Const::String(sym));
    emit_val(m, b, Op::LoadConst(cid))
}

fn emit_bin(m: &mut Module, b: BlockId, op: BinOp, lhs: ValueId, rhs: ValueId) -> ValueId {
    emit_val(m, b, Op::BinaryOp { op, lhs, rhs })
}

fn emit_load_prop(m: &mut Module, b: BlockId, object: ValueId, prop: &str) -> ValueId {
    let name = m.sym.intern(prop);
    emit_val(m, b, Op::LoadProp { object, name })
}

fn emit_store_prop(m: &mut Module, b: BlockId, object: ValueId, prop: &str, value: ValueId) {
    let name = m.sym.intern(prop);
    emit_void(
        m,
        b,
        Op::StoreProp {
            object,
            name,
            value,
        },
    );
}

fn emit_define_func(m: &mut Module, b: BlockId, body: FuncId, length: u16) -> ValueId {
    emit_val(
        m,
        b,
        Op::DefineFunc {
            body,
            env: EnvBase::Current,
            captures: Vec::new(),
            length,
        },
    )
}

fn emit_dyn_call(
    m: &mut Module,
    b: BlockId,
    callee: ValueId,
    this: Option<ValueId>,
    args: Vec<ValueId>,
) -> ValueId {
    emit_val(
        m,
        b,
        Op::Call {
            callee,
            this,
            args,
            kind: CallKind::Dynamic,
        },
    )
}

#[test]
fn bundled_module_records_single_file_vs_split_and_require_rewrite() {
    let mut m = Module::with_dialect(Dialect::DynamicEcma);

    let cid_global = add_class(&mut m, "L_GLOBAL;", ClassRole::Global);
    let cid_app = add_class(&mut m, "Lsrc/App.js;", ClassRole::ModuleRecord);
    let cid_util = add_class(&mut m, "Lsrc/lib/util.js;", ClassRole::ModuleRecord);

    let (f_global, _, _) = add_func_1slot_this(
        &mut m,
        cid_global,
        "bundle_bootstrap",
        FunctionKind::Function,
        FuncRole::ModuleInit,
        &[],
    );
    let (f_app, _, app_params) = add_func_1slot_this(
        &mut m,
        cid_app,
        "appFactory",
        FunctionKind::Function,
        FuncRole::ModuleInit,
        &["global", "require", "module", "exports"],
    );
    let (f_util, _, util_params) = add_func_1slot_this(
        &mut m,
        cid_util,
        "utilFactory",
        FunctionKind::Function,
        FuncRole::ModuleInit,
        &["global", "require", "module", "exports"],
    );
    // Nested helper closure owned by `src/lib/util.js` (NOT a `ModuleRecord` entry).
    let (f_util_helper, _, helper_params) = add_func_1slot_this(
        &mut m,
        cid_util,
        "addTwoHelper",
        FunctionKind::Function,
        FuncRole::Normal,
        &["val"],
    );

    let app_name = m.classes[cid_app.index()].descriptor;
    let _ = m.add_module_record(ModuleRecord {
        name: app_name,
        owner_class: Some(cid_app),
        entry_func: Some(f_app),
        kind: ModuleRecordKind::Metro { module_id: 0 },
    });
    let util_name = m.classes[cid_util.index()].descriptor;
    let _ = m.add_module_record(ModuleRecord {
        name: util_name,
        owner_class: Some(cid_util),
        entry_func: Some(f_util),
        kind: ModuleRecordKind::Metro { module_id: 1 },
    });

    {
        let b = entry_block(&m, f_util_helper);
        let v_two = emit_const_i32(&mut m, b, 2);
        let sum = emit_bin(&mut m, b, BinOp::Add, helper_params[0], v_two);
        emit_void(&mut m, b, Op::Return { value: Some(sum) });
    }
    {
        let b = entry_block(&m, f_util);
        let df_helper = emit_define_func(&mut m, b, f_util_helper, 1);
        let cl_helper = emit_val(&mut m, b, Op::AllocClosure { func: df_helper });
        emit_store_prop(&mut m, b, util_params[3], "compute", cl_helper);
        emit_void(&mut m, b, Op::Return { value: None });
    }
    {
        let b = entry_block(&m, f_app);
        let v_one = emit_const_i32(&mut m, b, 1);
        let util_mod = emit_val(&mut m, b, Op::RequireModule { specifier: v_one });
        let compute_fn = emit_load_prop(&mut m, b, util_mod, "compute");
        let v_forty = emit_const_i32(&mut m, b, 40);
        let computed = emit_dyn_call(&mut m, b, compute_fn, Some(util_mod), vec![v_forty]);
        emit_store_prop(&mut m, b, app_params[3], "answer", computed);

        let v_self = emit_const_i32(&mut m, b, 0);
        let _ = emit_val(&mut m, b, Op::RequireModule { specifier: v_self });
        let v_unknown = emit_const_i32(&mut m, b, 999);
        let _ = emit_val(
            &mut m,
            b,
            Op::RequireModule {
                specifier: v_unknown,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }
    {
        let b = entry_block(&m, f_global);
        let s_reg = m.sym.intern("registerBundleModule");
        let reg_fn_0 = emit_val(
            &mut m,
            b,
            Op::TryGetGlobal {
                name: s_reg,
                default: None,
            },
        );
        let df_app = emit_define_func(&mut m, b, f_app, 4);
        let v_zero = emit_const_i32(&mut m, b, 0);
        let _ = emit_dyn_call(&mut m, b, reg_fn_0, None, vec![df_app, v_zero]);

        let reg_fn_1 = emit_val(
            &mut m,
            b,
            Op::TryGetGlobal {
                name: s_reg,
                default: None,
            },
        );
        let df_util = emit_define_func(&mut m, b, f_util, 4);
        let cl_util = emit_val(&mut m, b, Op::AllocClosure { func: df_util });
        let v_one = emit_const_i32(&mut m, b, 1);
        let _ = emit_dyn_call(&mut m, b, reg_fn_1, None, vec![cl_util, v_one]);

        let v_boot = emit_const_i32(&mut m, b, 0);
        let _ = emit_val(&mut m, b, Op::RequireModule { specifier: v_boot });
        emit_void(&mut m, b, Op::Return { value: None });
    }

    let report = erek_ir::verify_module(&m);
    assert!(report.errors.is_empty(), "{:?}", report.errors);

    // 1. Single-file mode (`decompile_module` / `decompile_module_to_writer`) stays unchanged.
    let single = decompile_module(&m, &EmitOptions::default());
    let mut streamed = Vec::new();
    let streamed_stats =
        decompile_module_to_writer(&m, &EmitOptions::default(), &mut streamed).unwrap();
    assert_eq!(single.text.as_bytes(), streamed.as_slice());
    assert_eq!(single.stats, streamed_stats);
    assert!(single.stats.fallback_comments.is_empty(), "{}", single.text);
    assert!(
        single
            .text
            .contains("(function appFactory(global, require, module, exports)")
            && single
                .text
                .contains("(function utilFactory(global, require, module, exports)")
            && single.text.contains("function addTwoHelper(val)")
            && single.text.contains("require(1.0)"),
        "single-file output must keep inline factory closures unchanged:\n{}",
        single.text
    );

    // 2. `--split-modules` emits `_GLOBAL.js`, `src/App.js`, and `src/lib/util.js`.
    let split = decompile_module_split(&m, &EmitOptions::default());
    let mut streamed_files = Vec::new();
    let each_stats = decompile_module_split_each(&m, &EmitOptions::default(), |sf| {
        streamed_files.push(sf);
        Ok::<(), std::convert::Infallible>(())
    })
    .unwrap();
    assert_eq!(split.files, streamed_files);
    assert_eq!(split.stats, each_stats);
    assert!(
        split.stats.fallback_comments.is_empty(),
        "{:?}",
        split.stats
    );

    let paths: Vec<&str> = split.files.iter().map(|f| f.rel_path.as_str()).collect();
    assert_eq!(paths, vec!["_GLOBAL.js", "src/App.js", "src/lib/util.js"]);

    let global_file = &split.files[0];
    let app_file = &split.files[1];
    let util_file = &split.files[2];
    assert_eq!(global_file.kind, SplitFileKind::Script);
    assert_eq!(app_file.kind, SplitFileKind::Script);
    assert_eq!(util_file.kind, SplitFileKind::Script);

    assert!(
        global_file.text.contains("(undefined, 0.0);")
            && global_file.text.contains("(undefined, 1.0);")
            && global_file.text.contains(r#"require("./src/App.js");"#)
            && !global_file.text.contains("appFactory")
            && !global_file.text.contains("utilFactory")
            && !global_file.text.contains("addTwoHelper")
            && !global_file.text.contains("exports.answer"),
        "unexpected _GLOBAL.js:\n{}",
        global_file.text
    );
    assert!(
        app_file
            .text
            .contains("function appFactory(global, require, module, exports) {")
            && app_file.text.contains(r#"require("./lib/util.js")"#)
            && app_file.text.contains("compute.call(")
            && app_file.text.contains("require(0.0);")
            && app_file.text.contains("require(999.0);"),
        "unexpected src/App.js:\n{}",
        app_file.text
    );
    assert!(
        util_file
            .text
            .contains("function utilFactory(global, require, module, exports) {")
            && util_file
                .text
                .contains("exports.compute = function addTwoHelper(val) {")
            && util_file.text.contains("return val + 2.0;"),
        "unexpected src/lib/util.js:\n{}",
        util_file.text
    );
}

fn custom_bundle_lookup(raw_spec: &str) -> Option<Vec<String>> {
    let rest = raw_spec.strip_prefix("bundle://")?;
    Some(vec![rest.to_string(), strip_known_ext(rest).to_string()])
}

const CUSTOM_BUNDLE_POLICY: SplitPathPolicy = SplitPathPolicy {
    internal_bundle_lookup_keys: custom_bundle_lookup,
    ..SplitPathPolicy::STANDARD
};

#[test]
fn cjs_numeric_and_string_require_rewrites_captures_and_mixed_esm_single_file() {
    let mut m = Module::with_dialect(Dialect::DynamicEcma);

    let cid_global = add_class(&mut m, "L_GLOBAL;", ClassRole::Global);
    let cid_consumer = add_class(&mut m, "Lpkg/sub/consumer.js;", ClassRole::ModuleRecord);
    let cid_math = add_class(&mut m, "Lpkg/shared/math.js;", ClassRole::ModuleRecord);
    let cid_esm = add_class(&mut m, "Lpkg/esm/feature.js;", ClassRole::ModuleRecord);
    let cid_json = add_class(&mut m, "Lpkg/sub/settings;", ClassRole::Normal);

    {
        let jf_name = m.sym.intern("jsonFileContent");
        let jf_val = m.sym.intern(r#"{"feature":true}"#);
        let jf_cid = m.consts.push(Const::String(jf_val));
        m.classes[cid_json.index()].fields.push(FieldData {
            name: jf_name,
            ty: Ty::Any,
            modifiers: Modifiers::NONE,
            initial_value: Some(jf_cid),
            annotations: Vec::new(),
        });
    }

    let (f_global, _, _) = add_func_1slot_this(
        &mut m,
        cid_global,
        "boot",
        FunctionKind::Function,
        FuncRole::ModuleInit,
        &[],
    );
    let (f_consumer, _, consumer_params) = add_func_1slot_this(
        &mut m,
        cid_consumer,
        "consumerInit",
        FunctionKind::Function,
        FuncRole::ModuleInit,
        &["exports", "require", "module"],
    );
    let (f_nested_loader, _, _) = add_func_1slot_this(
        &mut m,
        cid_consumer,
        "lazyMath",
        FunctionKind::Function,
        FuncRole::Normal,
        &[],
    );
    let (f_math, _, math_params) = add_func_1slot_this(
        &mut m,
        cid_math,
        "mathInit",
        FunctionKind::Function,
        FuncRole::ModuleInit,
        &["exports"],
    );
    let (f_esm, _, _) = add_func_1slot_this(
        &mut m,
        cid_esm,
        "esmInit",
        FunctionKind::Function,
        FuncRole::ModuleInit,
        &[],
    );

    let name_consumer = m.classes[cid_consumer.index()].descriptor;
    let _ = m.add_module_record(ModuleRecord {
        name: name_consumer,
        owner_class: Some(cid_consumer),
        entry_func: Some(f_consumer),
        kind: ModuleRecordKind::Cjs {
            module_id: Some(10),
        },
    });
    let name_math = m.classes[cid_math.index()].descriptor;
    let _ = m.add_module_record(ModuleRecord {
        name: name_math,
        owner_class: Some(cid_math),
        entry_func: Some(f_math),
        kind: ModuleRecordKind::Cjs {
            module_id: Some(20),
        },
    });
    let name_esm = m.classes[cid_esm.index()].descriptor;
    let s_ver = m.sym.intern("version");
    let _ = m.add_module_record(ModuleRecord {
        name: name_esm,
        owner_class: Some(cid_esm),
        entry_func: Some(f_esm),
        kind: ModuleRecordKind::Esm(EsModule {
            imports: Vec::new(),
            exports: vec![ExportDecl::Local {
                local_name: s_ver,
                export_name: s_ver,
            }],
            module_requests: Vec::new(),
        }),
    });

    {
        let b = entry_block(&m, f_math);
        let v3 = emit_const_i32(&mut m, b, 3);
        emit_store_prop(&mut m, b, math_params[0], "pi", v3);
        emit_void(&mut m, b, Op::Return { value: None });
    }
    {
        let b = entry_block(&m, f_esm);
        let v1 = emit_const_i32(&mut m, b, 1);
        emit_void(
            &mut m,
            b,
            Op::StoreModuleVar {
                index: 0,
                value: v1,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }
    {
        let b = entry_block(&m, f_nested_loader);
        let c20_u64 = m.consts.push(Const::UInt64(20));
        let v20_u64 = emit_val(&mut m, b, Op::LoadConst(c20_u64));
        let loaded = emit_val(&mut m, b, Op::RequireModule { specifier: v20_u64 });
        emit_void(
            &mut m,
            b,
            Op::Return {
                value: Some(loaded),
            },
        );
    }
    {
        let b = entry_block(&m, f_consumer);
        let c20_i64 = m.consts.push(Const::Int64(20));
        let hoisted_id = emit_val(&mut m, b, Op::LoadConst(c20_i64));
        let v_json_rel = emit_const_str(&mut m, b, "./settings");
        let cfg_obj = emit_val(
            &mut m,
            b,
            Op::RequireModule {
                specifier: v_json_rel,
            },
        );
        let math_a = emit_val(
            &mut m,
            b,
            Op::RequireModule {
                specifier: hoisted_id,
            },
        );
        let v_bundle = emit_const_str(&mut m, b, "bundle://pkg/shared/math");
        let math_b = emit_val(
            &mut m,
            b,
            Op::RequireModule {
                specifier: v_bundle,
            },
        );
        let df_nested = emit_define_func(&mut m, b, f_nested_loader, 0);
        let sum1 = emit_bin(&mut m, b, BinOp::Add, cfg_obj, math_a);
        let sum2 = emit_bin(&mut m, b, BinOp::Add, sum1, math_b);
        emit_store_prop(&mut m, b, consumer_params[0], "lazy", df_nested);
        emit_void(&mut m, b, Op::Return { value: Some(sum2) });
    }
    {
        let b = entry_block(&m, f_global);
        let s_reg = m.sym.intern("regWithTag");
        let reg_fn = emit_val(
            &mut m,
            b,
            Op::TryGetGlobal {
                name: s_reg,
                default: None,
            },
        );
        let v_prefix = emit_const_str(&mut m, b, "prefix");
        let s_cap = m.sym.intern("capSlot");
        let v_cap = emit_const_i32(&mut m, b, 7);
        let df_consumer = emit_val(
            &mut m,
            b,
            Op::DefineFunc {
                body: f_consumer,
                env: EnvBase::Current,
                captures: vec![(s_cap, v_cap)],
                length: 3,
            },
        );
        let v_ten = emit_const_i32(&mut m, b, 10);
        let _ = emit_dyn_call(&mut m, b, reg_fn, None, vec![v_prefix, df_consumer, v_ten]);
        emit_void(&mut m, b, Op::Return { value: None });
    }

    let report = erek_ir::verify_module(&m);
    assert!(report.errors.is_empty(), "{:?}", report.errors);

    // Mixed ESM + CJS bundle in single-file mode still keeps inline `Expr::Closure`.
    let single = decompile_module(&m, &EmitOptions::default());
    assert!(single.stats.fallback_comments.is_empty(), "{}", single.text);
    assert!(
        single
            .text
            .contains(r#"("prefix", function consumerInit(exports, require, module)"#),
        "single-file mode with mixed ESM + CJS records must still inline closure:\n{}",
        single.text
    );

    let opts = EmitOptions {
        split_policy: Some(CUSTOM_BUNDLE_POLICY),
        ..EmitOptions::default()
    };
    let split = decompile_module_split(&m, &opts);
    assert!(
        split.stats.fallback_comments.is_empty(),
        "{:?}",
        split.stats
    );

    let by_path: BTreeMap<&str, &str> = split
        .files
        .iter()
        .map(|f| (f.rel_path.as_str(), f.text.as_str()))
        .collect();
    assert_eq!(
        by_path.keys().copied().collect::<Vec<_>>(),
        vec![
            "_GLOBAL.js",
            "pkg/esm/feature.js",
            "pkg/shared/math.js",
            "pkg/sub/consumer.js",
            "pkg/sub/settings.json",
        ]
    );

    let global_js = by_path["_GLOBAL.js"];
    assert!(
        global_js.contains(r#"("prefix", undefined, 10.0);"#)
            && !global_js.contains("consumerInit"),
        "non-empty captures on foreign ModuleRecord DefineFunc must balance stack cleanly:\n{global_js}"
    );

    let consumer_js = by_path["pkg/sub/consumer.js"];
    assert!(
        consumer_js.contains(r#"require("./settings.json")"#)
            && consumer_js.contains(r#"require("../shared/math.js")"#)
            && consumer_js.contains(r#"require("../shared/math")"#)
            && consumer_js.contains("function lazyMath()")
            && !consumer_js.contains("= 20;"),
        "expected numeric Int64/UInt64, JSON, and policy require rewrites + dead-const sweep:\n{consumer_js}"
    );
}

#[test]
fn single_slot_this_abi_generator_and_async_decompile_cleanly() {
    let mut m = Module::with_dialect(Dialect::DynamicEcma);
    let cid = add_class(&mut m, "Lsrc/async_gen_suite.js;", ClassRole::ModuleRecord);

    let (f_entry, _, entry_params) = add_func_1slot_this(
        &mut m,
        cid,
        "suiteEntry",
        FunctionKind::Function,
        FuncRole::ModuleInit,
        &["exports"],
    );
    let (f_plain, plain_this, plain_params) = add_func_1slot_this(
        &mut m,
        cid,
        "scalePair",
        FunctionKind::Function,
        FuncRole::Normal,
        &["alpha", "beta"],
    );
    let (f_gen, gen_this, gen_params) = add_func_1slot_this(
        &mut m,
        cid,
        "stepSequence",
        FunctionKind::Generator,
        FuncRole::Normal,
        &["start", "step"],
    );
    let (f_async, async_this, async_params) = add_func_1slot_this(
        &mut m,
        cid,
        "fetchPayload",
        FunctionKind::Async,
        FuncRole::Normal,
        &["request"],
    );

    let rec_name = m.classes[cid.index()].descriptor;
    let _ = m.add_module_record(ModuleRecord {
        name: rec_name,
        owner_class: Some(cid),
        entry_func: Some(f_entry),
        kind: ModuleRecordKind::Cjs { module_id: Some(0) },
    });

    {
        let b = entry_block(&m, f_plain);
        let factor = emit_load_prop(&mut m, b, plain_this, "factor");
        let sum = emit_bin(&mut m, b, BinOp::Add, plain_params[0], plain_params[1]);
        let prod = emit_bin(&mut m, b, BinOp::Mul, factor, sum);
        emit_void(&mut m, b, Op::Return { value: Some(prod) });
    }
    {
        let b = entry_block(&m, f_gen);
        let c_undef = m.consts.push(Const::Undefined);
        let gen_handle = emit_val(&mut m, b, Op::LoadConst(c_undef));
        let first = emit_val(
            &mut m,
            b,
            Op::SuspendGenerator {
                genobj: gen_handle,
                value: gen_params[0],
            },
        );
        let next_val = emit_bin(&mut m, b, BinOp::Add, first, gen_params[1]);
        let second = emit_val(
            &mut m,
            b,
            Op::SuspendGenerator {
                genobj: gen_handle,
                value: next_val,
            },
        );
        let bias = emit_load_prop(&mut m, b, gen_this, "bias");
        let total = emit_bin(&mut m, b, BinOp::Add, second, bias);
        emit_void(&mut m, b, Op::Return { value: Some(total) });
    }
    {
        let b = entry_block(&m, f_async);
        let resp = emit_val(
            &mut m,
            b,
            Op::Await {
                value: async_params[0],
            },
        );
        let decode_fn = emit_load_prop(&mut m, b, resp, "decode");
        let decoded_p = emit_dyn_call(&mut m, b, decode_fn, Some(resp), Vec::new());
        let decoded = emit_val(&mut m, b, Op::Await { value: decoded_p });
        let tag = emit_load_prop(&mut m, b, async_this, "tag");
        let res = emit_bin(&mut m, b, BinOp::Add, decoded, tag);
        emit_void(&mut m, b, Op::Return { value: Some(res) });
    }
    {
        let b = entry_block(&m, f_entry);
        for (prop, target, len) in [
            ("scalePair", f_plain, 2u16),
            ("stepSequence", f_gen, 2u16),
            ("fetchPayload", f_async, 1u16),
        ] {
            let df = emit_define_func(&mut m, b, target, len);
            emit_store_prop(&mut m, b, entry_params[0], prop, df);
        }
        emit_void(&mut m, b, Op::Return { value: None });
    }

    let report = erek_ir::verify_module(&m);
    assert!(report.errors.is_empty(), "{:?}", report.errors);

    let single = decompile_module(&m, &EmitOptions::default());
    assert!(single.stats.fallback_comments.is_empty(), "{}", single.text);
    assert_eq!(single.stats.functions_with_fallbacks, 0, "{}", single.text);

    let split = decompile_module_split(&m, &EmitOptions::default());
    assert_eq!(split.files.len(), 1);
    assert_eq!(split.files[0].rel_path, "src/async_gen_suite.js");
    assert!(
        split.stats.fallback_comments.is_empty(),
        "{}",
        split.files[0].text
    );
    assert_eq!(
        split.stats.functions_with_fallbacks, 0,
        "{}",
        split.files[0].text
    );

    let body_only: String = split.files[0]
        .text
        .lines()
        .filter(|l| !l.starts_with("//"))
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        body_only.contains("function suiteEntry(exports) {")
            && body_only.contains("function scalePair(alpha, beta) {")
            && body_only.contains("function* stepSequence(start, step) {")
            && body_only.contains("async function fetchPayload(request) {")
            && body_only.contains("this.factor")
            && body_only.contains("yield start")
            && body_only.contains("await request")
            && !body_only.contains("/* fallback")
            && !body_only.contains("/*fallback"),
        "expected clean parameter lists, yield/await, and zero fallbacks:\n{body_only}"
    );
}
