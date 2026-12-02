//! Regression tests for Wave 17a `ConstStringAnalysis` `await import(...)`
//! namespace tracking (`CoroutineIndex` synthetic rethrow verification),
//! `GetModuleNamespace` carrier propagation, and `ThrowUndefinedIfHole*`
//! static-method calls (`#97`).

use super::*;
use crate::callgraph::ArkUiPropertyIndex;
use crate::dataflow::pta::analyze_with_links_and_roots;
use crate::module_link::ModuleLinkTable;
use erek_ir::DefineClassData;
use erek_ir::function::{FunctionData, Value};
use erek_ir::module::{ClassData, EsModule, ExportDecl, FunctionKind, ModuleRequest};
use erek_ir::op::{CmpOp, LexEnvKind, OwnStoreKind};
use erek_ir::ty::Ty;

fn add_esm_record(m: &mut Module, desc: &str, name: &str, esm: EsModule) -> ClassId {
    let cid = ClassId::new(m.classes.len() as u32);
    let d = m.sym.intern(desc);
    let n = m.sym.intern(name);
    m.classes.push(ClassData::new(d, n));
    set_class_es_module(m, cid, esm);
    cid
}

fn add_cls_fn(
    m: &mut Module,
    cid: ClassId,
    name: &str,
    kind: FunctionKind,
    formals: u16,
) -> (FuncId, BlockId, Vec<ValueId>) {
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
    let bid = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(erek_ir::function::Block::default());
    fd.blocks.push(bid);
    let mut params = Vec::new();
    for i in 0..(3 + formals) {
        let vid = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::Param(i),
            ty: Ty::Any,
        });
        fd.params.push(vid);
        params.push(vid);
    }
    m.functions.push(fd);
    m.classes[cid.index()].methods.push(fid);
    (fid, bid, params)
}

fn emit_raw_result(m: &mut Module, b: BlockId, op: Op) -> ValueId {
    let inst = push_inst(m, b, op);
    let val = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::Inst(inst),
        ty: Ty::Any,
    });
    m.inst_mut(inst).unwrap().result = Some(val);
    val
}

#[test]
fn await_import_paf_ui_widget_and_hole_checked_static_calls_preserve_const_string_prop() {
    let mut m = Module::new();
    let s_paf_cls = m.sym.intern("PafUiWidget");
    let s_exp_const = m.sym.intern("PAF_BUNDLE_TAG");
    let s_ws_prop = m.sym.intern("windowStagePropName");
    let s_ctx_prop = m.sym.intern("pafContext");
    let s_lang_prop = m.sym.intern("curLanguage");
    let s_cfg_upd = m.sym.intern("configurationUpdate");
    let s_get_ws = m.sym.intern("getWindowStage");
    let s_chk_hlp = m.sym.intern("checkHelper");
    let s_ws_val = m.sym.intern("paf_windowStage");
    let s_other_key = m.sym.intern("unrelated_storage_key");
    let s_tag_val = m.sym.intern("paf_v1");
    let s_app_storage = m.sym.intern("AppStorage");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_empty = m.sym.intern("");
    let s_paf_spec = m
        .sym
        .intern("@hms-paf/ui-widget-base/src/main/ets/PafUiWidget");

    let paf_cid = add_esm_record(
        &mut m,
        "Lpkg_modules/.ohpm/@hms-paf+ui-widget-base@1.0.0/pkg_modules/@hms-paf/ui-widget-base/src/main/ets/PafUiWidget;",
        "pkg_modules/.ohpm/@hms-paf+ui-widget-base@1.0.0/pkg_modules/@hms-paf/ui-widget-base/src/main/ets/PafUiWidget",
        EsModule {
            imports: Vec::new(),
            exports: vec![
                ExportDecl::Local {
                    local_name: s_paf_cls,
                    export_name: s_paf_cls,
                },
                ExportDecl::Local {
                    local_name: s_exp_const,
                    export_name: s_exp_const,
                },
            ],
            module_requests: Vec::new(),
        },
    );
    let launcher_cid = add_esm_record(
        &mut m,
        "Lentry/src/main/ets/pages/Launcher;",
        "entry/src/main/ets/pages/Launcher",
        EsModule {
            imports: Vec::new(),
            exports: Vec::new(),
            module_requests: vec![ModuleRequest {
                specifier: s_paf_spec,
                lazy: false,
            }],
        },
    );

    let c_ws_val = m.consts.intern(Const::String(s_ws_val));
    let c_other_key = m.consts.intern(Const::String(s_other_key));
    let c_tag_val = m.consts.intern(Const::String(s_tag_val));
    let c_paf_spec = m.consts.intern(Const::String(s_paf_spec));
    let c_null = m.consts.intern(Const::Null);

    // 1. `PafUiWidget` constructor, `#static_initializer`, `getWindowStage`, `configurationUpdate`.
    let (paf_ctor, b_ctor, _) =
        add_cls_fn(&mut m, paf_cid, "PafUiWidget", FunctionKind::Constructor, 0);
    emit_void(&mut m, b_ctor, Op::Return { value: None });

    let (static_init_fn, b_si, si_params) = add_cls_fn(
        &mut m,
        paf_cid,
        "#static_initializer",
        FunctionKind::Function,
        0,
    );
    let si_this = si_params[2];
    let v_ws_init = emit(&mut m, b_si, Op::LoadConst(c_ws_val));
    let v_ctx_init = emit(&mut m, b_si, Op::LoadConst(c_null));
    let v_lang_init = emit(&mut m, b_si, Op::LoadConst(c_tag_val));
    for (prop, val) in [
        (s_ws_prop, v_ws_init),
        (s_ctx_prop, v_ctx_init),
        (s_lang_prop, v_lang_init),
    ] {
        emit_void(
            &mut m,
            b_si,
            Op::StoreOwnPropName {
                object: si_this,
                name: prop,
                value: val,
                kind: OwnStoreKind::OwnProp,
            },
        );
    }
    emit_void(&mut m, b_si, Op::Return { value: None });

    // `static checkHelper()`: no-op static helper invoked through defensive result-bearing
    // `ThrowUndefinedIfHoleWithName` guards in `configurationUpdate`.
    let (chk_hlp_fn, b_chk, _) =
        add_cls_fn(&mut m, paf_cid, "checkHelper", FunctionKind::Function, 0);
    emit_void(&mut m, b_chk, Op::Return { value: None });

    // `static getWindowStage()`: reads `PafUiWidget.windowStagePropName` via lexical slot `(0, 0)`
    // + void `ThrowUndefinedIfHoleWithName` + `Mov` (plus defensive result-bearing guard)
    // and stores `stage_obj` into `AppStorage.setOrCreate(key, stage_obj)`.
    let (get_ws_fn, b_gws, _) =
        add_cls_fn(&mut m, paf_cid, "getWindowStage", FunctionKind::Function, 0);
    let gws_lex = emit(
        &mut m,
        b_gws,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
    );
    emit_void(
        &mut m,
        b_gws,
        Op::ThrowUndefinedIfHoleWithName {
            value: gws_lex,
            name: s_paf_cls,
        },
    );
    let gws_cls = emit(&mut m, b_gws, Op::Mov { src: gws_lex });
    let ws_prop_in_method = emit(
        &mut m,
        b_gws,
        Op::LoadProp {
            object: gws_cls,
            name: s_ws_prop,
        },
    );
    let gws_cls_guarded = emit_raw_result(
        &mut m,
        b_gws,
        Op::ThrowUndefinedIfHoleWithName {
            value: gws_lex,
            name: s_paf_cls,
        },
    );
    let ws_prop_guarded = emit(
        &mut m,
        b_gws,
        Op::LoadProp {
            object: gws_cls_guarded,
            name: s_ws_prop,
        },
    );
    let stage_obj = alloc_object(&mut m, b_gws);
    let stage_alloc_iid = match m.value(stage_obj).unwrap().def {
        ValueDef::Inst(i) => i,
        _ => unreachable!(),
    };
    let app_st = emit(
        &mut m,
        b_gws,
        Op::TryGetGlobal {
            name: s_app_storage,
            default: None,
        },
    );
    let set_fn = emit(
        &mut m,
        b_gws,
        Op::LoadProp {
            object: app_st,
            name: s_set_or_create,
        },
    );
    let _ = emit(
        &mut m,
        b_gws,
        Op::Call {
            callee: set_fn,
            this: Some(app_st),
            args: vec![ws_prop_in_method, stage_obj],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        b_gws,
        Op::Return {
            value: Some(stage_obj),
        },
    );

    // `static configurationUpdate(cfg)`: mutates `this.pafContext` and `PafUiWidget.curLanguage`,
    // calls `PafUiWidget.getWindowStage()` using TWO SEPARATE `GetLexVar(0, 0)` + void
    // `ThrowUndefinedIfHoleWithName` + `Mov` loads for callee base vs `this`, AND calls
    // `PafUiWidget.checkHelper()` using defensive result-bearing `ThrowUndefinedIfHoleWithName`!
    let (cfg_upd_fn, b_cu, cu_params) = add_cls_fn(
        &mut m,
        paf_cid,
        "configurationUpdate",
        FunctionKind::Function,
        1,
    );
    let cu_this = cu_params[2];
    let cu_cfg = cu_params[3];
    emit_void(
        &mut m,
        b_cu,
        Op::StoreProp {
            object: cu_this,
            name: s_ctx_prop,
            value: cu_cfg,
        },
    );
    let cu_lex_mut = emit(
        &mut m,
        b_cu,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
    );
    emit_void(
        &mut m,
        b_cu,
        Op::StoreProp {
            object: cu_lex_mut,
            name: s_lang_prop,
            value: cu_cfg,
        },
    );
    let cu_lex_cal_base = emit(
        &mut m,
        b_cu,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
    );
    emit_void(
        &mut m,
        b_cu,
        Op::ThrowUndefinedIfHoleWithName {
            value: cu_lex_cal_base,
            name: s_paf_cls,
        },
    );
    let cu_mov_cal_base = emit(
        &mut m,
        b_cu,
        Op::Mov {
            src: cu_lex_cal_base,
        },
    );
    let cu_raw_cal = emit(
        &mut m,
        b_cu,
        Op::LoadProp {
            object: cu_mov_cal_base,
            name: s_get_ws,
        },
    );
    emit_void(
        &mut m,
        b_cu,
        Op::ThrowUndefinedIfHoleWithName {
            value: cu_raw_cal,
            name: s_get_ws,
        },
    );
    let cu_mov_cal = emit(&mut m, b_cu, Op::Mov { src: cu_raw_cal });
    let cu_lex_this = emit(
        &mut m,
        b_cu,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
    );
    emit_void(
        &mut m,
        b_cu,
        Op::ThrowUndefinedIfHoleWithName {
            value: cu_lex_this,
            name: s_paf_cls,
        },
    );
    let cu_mov_this = emit(&mut m, b_cu, Op::Mov { src: cu_lex_this });
    let _ = emit(
        &mut m,
        b_cu,
        Op::Call {
            callee: cu_mov_cal,
            this: Some(cu_mov_this),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    // Also exercise defensive result-bearing `ThrowUndefinedIfHoleWithName` on callee + base + `this`.
    let cu_lex_chk_base = emit(
        &mut m,
        b_cu,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
    );
    let cu_guarded_chk_base = emit_raw_result(
        &mut m,
        b_cu,
        Op::ThrowUndefinedIfHoleWithName {
            value: cu_lex_chk_base,
            name: s_paf_cls,
        },
    );
    let cu_raw_chk_cal = emit(
        &mut m,
        b_cu,
        Op::LoadProp {
            object: cu_guarded_chk_base,
            name: s_chk_hlp,
        },
    );
    let cu_guarded_chk_cal = emit_raw_result(
        &mut m,
        b_cu,
        Op::ThrowUndefinedIfHoleWithName {
            value: cu_raw_chk_cal,
            name: s_chk_hlp,
        },
    );
    let cu_lex_chk_this = emit(
        &mut m,
        b_cu,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
    );
    let cu_guarded_chk_this = emit_raw_result(
        &mut m,
        b_cu,
        Op::ThrowUndefinedIfHoleWithName {
            value: cu_lex_chk_this,
            name: s_paf_cls,
        },
    );
    let _ = emit(
        &mut m,
        b_cu,
        Op::Call {
            callee: cu_guarded_chk_cal,
            this: Some(cu_guarded_chk_this),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, b_cu, Op::Return { value: None });

    // `PafUiWidget` module `func_main_0`: `NewLexEnv`, `DefineClass`, `#static_initializer()`,
    // `PutLexVar(0, 0)`, and `StoreModuleVar(0)` + `StoreModuleVar(1)`.
    let c_cu_name = m.consts.intern(Const::String(s_cfg_upd));
    let c_cu_ref = m.consts.intern(Const::method_ref(cfg_upd_fn));
    let c_gws_name = m.consts.intern(Const::String(s_get_ws));
    let c_gws_ref = m.consts.intern(Const::method_ref(get_ws_fn));
    let c_chk_name = m.consts.intern(Const::String(s_chk_hlp));
    let c_chk_ref = m.consts.intern(Const::method_ref(chk_hlp_fn));
    let c_zero = m.consts.intern(Const::Int32(0));
    let c_members = m.consts.intern(Const::ArrayLiteral(vec![
        c_cu_name, c_cu_ref, c_gws_name, c_gws_ref, c_chk_name, c_chk_ref, c_zero,
    ]));

    let (_, b_paf_main, _) = add_cls_fn(&mut m, paf_cid, "func_main_0", FunctionKind::Function, 0);
    let _ = emit(
        &mut m,
        b_paf_main,
        Op::NewLexEnv {
            parent: erek_ir::EnvBase::Current,
            num_vars: 1,
            kind: LexEnvKind::Plain,
        },
    );
    let r_paf_cls = emit(
        &mut m,
        b_paf_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: paf_ctor,
            heritage: None,
            members: c_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    let r_si_def = emit(
        &mut m,
        b_paf_main,
        Op::DefineFunc {
            env: erek_ir::EnvBase::Current,
            body: static_init_fn,
            captures: Vec::new(),
            length: 0,
        },
    );
    let r_si_clos = emit(&mut m, b_paf_main, Op::AllocClosure { func: r_si_def });
    let r_si_meth = emit(
        &mut m,
        b_paf_main,
        Op::DefineMethod {
            object: r_paf_cls,
            name: s_empty,
            func: r_si_clos,
            length: 0,
        },
    );
    let _ = emit(
        &mut m,
        b_paf_main,
        Op::Call {
            callee: r_si_meth,
            this: Some(r_paf_cls),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        b_paf_main,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            value: r_paf_cls,
            kind: LexEnvKind::Plain,
        },
    );
    emit_void(
        &mut m,
        b_paf_main,
        Op::StoreModuleVar {
            index: 0,
            value: r_paf_cls,
        },
    );
    let v_tag = emit(&mut m, b_paf_main, Op::LoadConst(c_tag_val));
    emit_void(
        &mut m,
        b_paf_main,
        Op::StoreModuleVar {
            index: 1,
            value: v_tag,
        },
    );
    emit_void(&mut m, b_paf_main, Op::Return { value: None });

    // 2. `Launcher::lazyInit`: `const m = await import('.../PafUiWidget')` with polarity-verified
    //    `GetResumeMode === 1` synthetic rethrow + `m.PafUiWidget.configurationUpdate(cfg)`.
    let (lazy_fn, b_lazy_entry, _) =
        add_cls_fn(&mut m, launcher_cid, "lazyInit", FunctionKind::Async, 0);
    let b_synth_throw = add_block(&mut m, lazy_fn);
    let b_cont = add_block(&mut m, lazy_fn);
    let b_use = add_block(&mut m, lazy_fn);
    let b_done = add_block(&mut m, lazy_fn);

    let genobj = emit(&mut m, b_lazy_entry, Op::AsyncFunctionEnter);
    let v_spec = emit(&mut m, b_lazy_entry, Op::LoadConst(c_paf_spec));
    let di_res = emit(
        &mut m,
        b_lazy_entry,
        Op::DynamicImport { specifier: v_spec },
    );
    let di_mov = emit(&mut m, b_lazy_entry, Op::Mov { src: di_res });
    let aw = emit(
        &mut m,
        b_lazy_entry,
        Op::AwaitUncaught {
            funcobj: genobj,
            value: di_mov,
        },
    );
    let _ = emit(
        &mut m,
        b_lazy_entry,
        Op::SuspendGenerator { genobj, value: aw },
    );
    let v_ns = emit(&mut m, b_lazy_entry, Op::ResumeGenerator { genobj });
    let rmode = emit(&mut m, b_lazy_entry, Op::GetResumeMode { genobj });
    let one = load_number(&mut m, b_lazy_entry, 1.0);
    let cmp_throw = emit(
        &mut m,
        b_lazy_entry,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: rmode,
            rhs: one,
        },
    );
    emit_void(
        &mut m,
        b_lazy_entry,
        Op::CondBranch {
            cond: cmp_throw,
            true_dest: b_synth_throw,
            false_dest: b_cont,
        },
    );
    link(&mut m, b_lazy_entry, b_synth_throw);
    link(&mut m, b_lazy_entry, b_cont);

    emit_void(&mut m, b_synth_throw, Op::Throw { value: v_ns });
    emit_void(&mut m, b_synth_throw, Op::Unreachable);

    let v_null = emit(&mut m, b_cont, Op::LoadConst(c_null));
    let cmp_nonnull = emit(
        &mut m,
        b_cont,
        Op::Compare {
            op: CmpOp::StrictNotEq,
            lhs: v_ns,
            rhs: v_null,
        },
    );
    emit_void(
        &mut m,
        b_cont,
        Op::CondBranch {
            cond: cmp_nonnull,
            true_dest: b_use,
            false_dest: b_done,
        },
    );
    link(&mut m, b_cont, b_use);
    link(&mut m, b_cont, b_done);

    let ns_mov = emit(&mut m, b_use, Op::Mov { src: v_ns });
    // Separate `m.PafUiWidget` loads `w1` (callee base) and `w2` (`this`).
    let w1 = emit(
        &mut m,
        b_use,
        Op::LoadProp {
            object: ns_mov,
            name: s_paf_cls,
        },
    );
    let w2 = emit(
        &mut m,
        b_use,
        Op::LoadProp {
            object: ns_mov,
            name: s_paf_cls,
        },
    );
    let cu_callee = emit(
        &mut m,
        b_use,
        Op::LoadProp {
            object: w1,
            name: s_cfg_upd,
        },
    );
    let cfg_obj = alloc_object(&mut m, b_use);
    let _ = emit(
        &mut m,
        b_use,
        Op::Call {
            callee: cu_callee,
            this: Some(w2),
            args: vec![cfg_obj],
            kind: CallKind::Dynamic,
        },
    );
    let dyn_ws_read = emit(
        &mut m,
        b_use,
        Op::LoadProp {
            object: w1,
            name: s_ws_prop,
        },
    );
    let dyn_ctx_read = emit(
        &mut m,
        b_use,
        Op::LoadProp {
            object: w1,
            name: s_ctx_prop,
        },
    );
    let dyn_lang_read = emit(
        &mut m,
        b_use,
        Op::LoadProp {
            object: w1,
            name: s_lang_prop,
        },
    );
    let dyn_tag_read = emit(
        &mut m,
        b_use,
        Op::LoadProp {
            object: ns_mov,
            name: s_exp_const,
        },
    );
    emit_void(&mut m, b_use, Op::Branch { dest: b_done });
    link(&mut m, b_use, b_done);

    let done_undef = emit(&mut m, b_done, Op::LoadConst(c_null));
    let resolved_prom = emit(
        &mut m,
        b_done,
        Op::AsyncResolve {
            funcobj: genobj,
            value: done_undef,
        },
    );
    emit_void(
        &mut m,
        b_done,
        Op::Return {
            value: Some(resolved_prom),
        },
    );

    // `Launcher::func_main_0`: invokes `lazyInit()`, reads via `GetModuleNamespace`,
    // writes an unrelated `AppStorage` key, and reads `AppStorage.get('paf_windowStage')`.
    let (_launcher_main, b_lm, _) = add_cls_fn(
        &mut m,
        launcher_cid,
        "func_main_0",
        FunctionKind::Function,
        0,
    );
    let r_lazy_def = emit(
        &mut m,
        b_lm,
        Op::DefineFunc {
            env: erek_ir::EnvBase::Current,
            body: lazy_fn,
            captures: Vec::new(),
            length: 0,
        },
    );
    let r_lazy_clos = emit(&mut m, b_lm, Op::AllocClosure { func: r_lazy_def });
    let _ = emit(
        &mut m,
        b_lm,
        Op::Call {
            callee: r_lazy_clos,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
    );
    let static_ns = emit(&mut m, b_lm, Op::GetModuleNamespace { index: 0 });
    let static_ns_w = emit(
        &mut m,
        b_lm,
        Op::LoadProp {
            object: static_ns,
            name: s_paf_cls,
        },
    );
    let static_ns_ws_read = emit(
        &mut m,
        b_lm,
        Op::LoadProp {
            object: static_ns_w,
            name: s_ws_prop,
        },
    );
    let static_cu_cal = emit(
        &mut m,
        b_lm,
        Op::LoadProp {
            object: static_ns_w,
            name: s_cfg_upd,
        },
    );
    let init_cfg_arg = alloc_object(&mut m, b_lm);
    let _ = emit(
        &mut m,
        b_lm,
        Op::Call {
            callee: static_cu_cal,
            this: Some(static_ns_w),
            args: vec![init_cfg_arg],
            kind: CallKind::Dynamic,
        },
    );

    let other_obj = alloc_object(&mut m, b_lm);
    let other_alloc_iid = match m.value(other_obj).unwrap().def {
        ValueDef::Inst(i) => i,
        _ => unreachable!(),
    };
    let v_other_key = emit(&mut m, b_lm, Op::LoadConst(c_other_key));
    let app_st2 = emit(
        &mut m,
        b_lm,
        Op::TryGetGlobal {
            name: s_app_storage,
            default: None,
        },
    );
    let set_fn2 = emit(
        &mut m,
        b_lm,
        Op::LoadProp {
            object: app_st2,
            name: s_set_or_create,
        },
    );
    let _ = emit(
        &mut m,
        b_lm,
        Op::Call {
            callee: set_fn2,
            this: Some(app_st2),
            args: vec![v_other_key, other_obj],
            kind: CallKind::Dynamic,
        },
    );
    let get_fn = emit(
        &mut m,
        b_lm,
        Op::LoadProp {
            object: app_st2,
            name: s_get,
        },
    );
    let v_ws_lit = emit(&mut m, b_lm, Op::LoadConst(c_ws_val));
    let got_stage = emit(
        &mut m,
        b_lm,
        Op::Call {
            callee: get_fn,
            this: Some(app_st2),
            args: vec![v_ws_lit],
            kind: CallKind::Dynamic,
        },
    );
    let got_other = emit(
        &mut m,
        b_lm,
        Op::Call {
            callee: get_fn,
            this: Some(app_st2),
            args: vec![v_other_key],
            kind: CallKind::Dynamic,
        },
    );
    let ret_lm = emit_void(
        &mut m,
        b_lm,
        Op::Return {
            value: Some(got_stage),
        },
    );

    let links = ModuleLinkTable::build(&m);
    let arkui = ArkUiPropertyIndex::build(&m, &links);

    assert_eq!(
        arkui.resolve_const_string_sym(&m, ws_prop_in_method),
        Some(s_ws_val)
    );
    assert_eq!(
        arkui.resolve_const_string_sym(&m, ws_prop_guarded),
        Some(s_ws_val)
    );
    assert_eq!(
        arkui.resolve_const_string_sym(&m, dyn_ws_read),
        Some(s_ws_val)
    );
    assert_eq!(
        arkui.resolve_const_string_sym(&m, static_ns_ws_read),
        Some(s_ws_val)
    );
    assert_eq!(
        arkui.resolve_const_string_sym(&m, dyn_tag_read),
        Some(s_tag_val)
    );
    // Mutated static properties on the same `PafUiWidget` class MUST stay `None`.
    assert_eq!(arkui.resolve_const_string_sym(&m, dyn_ctx_read), None);
    assert_eq!(arkui.resolve_const_string_sym(&m, dyn_lang_read), None);
    // Zero dynamic-key `AppStorage` writes because `PafUiWidget.windowStagePropName` resolved!
    assert_eq!(
        arkui.dyn_storage_write_site_count(crate::callgraph::arkui_state::StorageChannel::App),
        0
    );

    // End-to-end Rung-2 PTA: `PafUiWidget.windowStagePropName` resolves to exact
    // `'paf_windowStage'` (no `APP_STORAGE_ANY_SYM` wildcard collapse), so
    // `AppStorage.get('paf_windowStage')` and `AppStorage.get('unrelated_storage_key')`
    // stay completely isolated from each other!
    let base_cg = CallGraph::build(&m);
    let (_, tables, stats) =
        analyze_with_links_and_roots(&m, &links, &base_cg, &PtaConfig::default(), None)
            .into_parts();
    let oracle = Rung2AliasOracle::new(&m, tables, stats);
    assert_eq!(
        oracle.site_info_at(got_stage, ret_lm).sites,
        AllocSiteSet::one(stage_alloc_iid)
    );
    assert_eq!(
        oracle.site_info_at(got_other, ret_lm).sites,
        AllocSiteSet::one(other_alloc_iid)
    );
}

#[test]
fn untracked_dynamic_import_escape_or_user_throw_or_ns_mutation_disqualifies_carrier() {
    #[derive(Clone, Copy)]
    enum Hazard {
        PromiseEscapes,
        UserBranchThrow,
        NamespaceMutated,
    }

    for hazard in [
        Hazard::PromiseEscapes,
        Hazard::UserBranchThrow,
        Hazard::NamespaceMutated,
    ] {
        let mut m = Module::new();
        let s_target = m.sym.intern("Target");
        let s_key = m.sym.intern("KEY");
        let s_val = m.sym.intern("const_val");
        let s_spec = m.sym.intern("./Target");
        let s_leak_fn = m.sym.intern("externalSink");

        let target_cid = add_esm_record(
            &mut m,
            "Lentry/src/main/ets/Target;",
            "entry/src/main/ets/Target",
            EsModule {
                imports: Vec::new(),
                exports: vec![ExportDecl::Local {
                    local_name: s_target,
                    export_name: s_target,
                }],
                module_requests: Vec::new(),
            },
        );
        let caller_cid = add_esm_record(
            &mut m,
            "Lentry/src/main/ets/Caller;",
            "entry/src/main/ets/Caller",
            EsModule::default(),
        );

        let c_empty = m.consts.intern(Const::ArrayLiteral(Vec::new()));
        let c_val = m.consts.intern(Const::String(s_val));
        let c_spec = m.consts.intern(Const::String(s_spec));

        let (t_ctor, b_tc, _) =
            add_cls_fn(&mut m, target_cid, "Target", FunctionKind::Constructor, 0);
        emit_void(&mut m, b_tc, Op::Return { value: None });

        let (_, b_tm, _) = add_cls_fn(&mut m, target_cid, "func_main_0", FunctionKind::Function, 0);
        let r_cls = emit(
            &mut m,
            b_tm,
            Op::DefineClass(Box::new(DefineClassData {
                ctor: t_ctor,
                heritage: None,
                members: c_empty,
                member_attrs: Vec::new(),
                count: 0,
            })),
        );
        let v_val = emit(&mut m, b_tm, Op::LoadConst(c_val));
        emit_void(
            &mut m,
            b_tm,
            Op::StoreOwnPropName {
                object: r_cls,
                name: s_key,
                value: v_val,
                kind: OwnStoreKind::OwnProp,
            },
        );
        emit_void(
            &mut m,
            b_tm,
            Op::StoreModuleVar {
                index: 0,
                value: r_cls,
            },
        );
        let read_in_target = emit(
            &mut m,
            b_tm,
            Op::LoadProp {
                object: r_cls,
                name: s_key,
            },
        );
        emit_void(&mut m, b_tm, Op::Return { value: None });

        let (c_fn, b_ce, _) = add_cls_fn(&mut m, caller_cid, "func_main_0", FunctionKind::Async, 0);
        let v_spec = emit(&mut m, b_ce, Op::LoadConst(c_spec));
        let di_res = emit(&mut m, b_ce, Op::DynamicImport { specifier: v_spec });

        match hazard {
            Hazard::PromiseEscapes => {
                let leak = emit(
                    &mut m,
                    b_ce,
                    Op::TryGetGlobal {
                        name: s_leak_fn,
                        default: None,
                    },
                );
                let _ = emit(
                    &mut m,
                    b_ce,
                    Op::Call {
                        callee: leak,
                        this: None,
                        args: vec![di_res],
                        kind: CallKind::Direct,
                    },
                );
                emit_void(&mut m, b_ce, Op::Return { value: None });
            }
            Hazard::UserBranchThrow | Hazard::NamespaceMutated => {
                let b_synth = add_block(&mut m, c_fn);
                let b_cont = add_block(&mut m, c_fn);
                let genobj = emit(&mut m, b_ce, Op::AsyncFunctionEnter);
                let aw = emit(
                    &mut m,
                    b_ce,
                    Op::AwaitUncaught {
                        funcobj: genobj,
                        value: di_res,
                    },
                );
                let _ = emit(&mut m, b_ce, Op::SuspendGenerator { genobj, value: aw });
                let v_ns = emit(&mut m, b_ce, Op::ResumeGenerator { genobj });
                let mode = emit(&mut m, b_ce, Op::GetResumeMode { genobj });
                let one = load_number(&mut m, b_ce, 1.0);
                let cmp = emit(
                    &mut m,
                    b_ce,
                    Op::Compare {
                        op: CmpOp::StrictEq,
                        lhs: mode,
                        rhs: one,
                    },
                );
                emit_void(
                    &mut m,
                    b_ce,
                    Op::CondBranch {
                        cond: cmp,
                        true_dest: b_synth,
                        false_dest: b_cont,
                    },
                );
                link(&mut m, b_ce, b_synth);
                link(&mut m, b_ce, b_cont);
                emit_void(&mut m, b_synth, Op::Throw { value: v_ns });
                emit_void(&mut m, b_synth, Op::Unreachable);

                match hazard {
                    Hazard::UserBranchThrow => {
                        // User `throw m` on normal `mode != 1` branch!
                        emit_void(&mut m, b_cont, Op::Throw { value: v_ns });
                        emit_void(&mut m, b_cont, Op::Unreachable);
                    }
                    Hazard::NamespaceMutated => {
                        let repl = alloc_object(&mut m, b_cont);
                        emit_void(
                            &mut m,
                            b_cont,
                            Op::StoreProp {
                                object: v_ns,
                                name: s_target,
                                value: repl,
                            },
                        );
                        emit_void(&mut m, b_cont, Op::Return { value: None });
                    }
                    Hazard::PromiseEscapes => unreachable!(),
                }
            }
        }

        let links = ModuleLinkTable::build(&m);
        let arkui = ArkUiPropertyIndex::build(&m, &links);
        assert_eq!(
            arkui.resolve_const_string_sym(&m, read_in_target),
            None,
            "untracked dynamic import hazard must soundly disqualify Target.KEY"
        );
    }
}
