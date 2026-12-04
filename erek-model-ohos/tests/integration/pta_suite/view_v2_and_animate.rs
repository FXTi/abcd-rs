//! Unit tests for ArkUI `LazyForEach.create`, `ViewV2.create` (`@ComponentV2`),
//! and `Context.animateTo` / `Context.animateToImmediately` modeling (`#98`).

use super::*;
use erek_ir::function::{Block, FunctionData, Value};
use erek_ir::module::{ClassData, EsModule, FunctionKind};
use erek_ir::ty::Ty;

#[test]
fn view_v2_create_and_context_animate_to_invoke_callbacks_without_escaping_component_or_lex_env() {
    let mut m = Module::new();
    let d = m.sym.intern("L@bundle:app/entry/ets/pages/CompV2Page;");
    let n = m.sym.intern("@bundle:app/entry/ets/pages/CompV2Page");
    m.classes.push(ClassData::new(d, n));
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

    let s_view_v2 = m.sym.intern("ViewV2");
    let s_create = m.sym.intern("create");
    let s_context = m.sym.intern("Context");
    let s_animate_to = m.sym.intern("animateTo");
    let s_on_finish = m.sym.intern("onFinish");
    let s_duration = m.sym.intern("duration");
    let s_state_box = m.sym.intern("stateBox");
    let s_step = m.sym.intern("step");
    let c_200 = m.consts.intern(Const::Int32(200));

    // `class StateBox { step() {} }`
    let (sb_ctor, sbc_b, sbc_p) = add_fn(&mut m, "StateBox", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        sbc_b,
        Op::Return {
            value: Some(sbc_p[2]),
        },
    );
    let (sb_step_fn, sbs_b, _) = add_fn(&mut m, "step", FunctionKind::Function, 0);
    emit_void(&mut m, sbs_b, Op::Return { value: None });

    // `cb1 = () => { capturedThis.stateBox.step(); }`
    let (anim_cb1_fn, cb1_b, _) = add_fn(&mut m, "animCb1", FunctionKind::Arrow, 0);
    let cap_this_1 = emit(
        &mut m,
        cb1_b,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    let sb_1 = emit(
        &mut m,
        cb1_b,
        Op::LoadProp {
            object: cap_this_1,
            name: s_state_box,
        },
    );
    let step_cal_1 = emit(
        &mut m,
        cb1_b,
        Op::LoadProp {
            object: sb_1,
            name: s_step,
        },
    );
    let step_call_1 = InstId::new(m.insts.len() as u32);
    let _ = emit(
        &mut m,
        cb1_b,
        Op::Call {
            callee: step_cal_1,
            this: Some(sb_1),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, cb1_b, Op::Return { value: None });

    // `cb2 = () => { capturedThis.stateBox.step(); }` (`onFinish`)
    let (anim_cb2_fn, cb2_b, _) = add_fn(&mut m, "animOnFinish", FunctionKind::Arrow, 0);
    let cap_this_2 = emit(
        &mut m,
        cb2_b,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    let sb_2 = emit(
        &mut m,
        cb2_b,
        Op::LoadProp {
            object: cap_this_2,
            name: s_state_box,
        },
    );
    let step_cal_2 = emit(
        &mut m,
        cb2_b,
        Op::LoadProp {
            object: sb_2,
            name: s_step,
        },
    );
    let step_call_2 = InstId::new(m.insts.len() as u32);
    let _ = emit(
        &mut m,
        cb2_b,
        Op::Call {
            callee: step_cal_2,
            this: Some(sb_2),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, cb2_b, Op::Return { value: None });

    // `class CompV2 extends ViewV2` (`ctor`, `initialRender`)
    let (cv2_ctor, cvc_b, cvc_p) = add_fn(&mut m, "CompV2", FunctionKind::Constructor, 2);
    let sb_cls_ref = emit(
        &mut m,
        cvc_b,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    let sb_new_iid = InstId::new(m.insts.len() as u32);
    let sb_inst = emit(
        &mut m,
        cvc_b,
        Op::Call {
            callee: sb_cls_ref,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );
    emit_void(
        &mut m,
        cvc_b,
        Op::StoreProp {
            object: cvc_p[2],
            name: s_state_box,
            value: sb_inst,
        },
    );
    emit_void(
        &mut m,
        cvc_b,
        Op::Return {
            value: Some(cvc_p[2]),
        },
    );

    let (cv2_ir_fn, cir_b, cir_p) = add_fn(&mut m, "initialRender", FunctionKind::Function, 0);
    let _ = emit(
        &mut m,
        cir_b,
        Op::NewLexEnv {
            parent: erek_ir::EnvBase::Current,
            num_vars: 1,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    emit_void(
        &mut m,
        cir_b,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            value: cir_p[2],
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    // `ViewV2.create(new CompV2())`
    let cv2_cls_ref = emit(
        &mut m,
        cir_b,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 1,
            slot: 1,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    let child_cv2_new = InstId::new(m.insts.len() as u32);
    let child_cv2 = emit(
        &mut m,
        cir_b,
        Op::Call {
            callee: cv2_cls_ref,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );
    let vv2_g = emit(
        &mut m,
        cir_b,
        Op::TryGetGlobal {
            name: s_view_v2,
            default: None,
        },
    );
    let vv2_create = emit(
        &mut m,
        cir_b,
        Op::LoadProp {
            object: vv2_g,
            name: s_create,
        },
    );
    let _ = emit(
        &mut m,
        cir_b,
        Op::Call {
            callee: vv2_create,
            this: Some(vv2_g),
            args: vec![child_cv2],
            kind: CallKind::Dynamic,
        },
    );

    // `Context.animateTo({ duration: 200, onFinish: cb2 }, cb1)`
    let ctx_g = emit(
        &mut m,
        cir_b,
        Op::TryGetGlobal {
            name: s_context,
            default: None,
        },
    );
    let anim_fn = emit(
        &mut m,
        cir_b,
        Op::LoadProp {
            object: ctx_g,
            name: s_animate_to,
        },
    );
    let empty_shape = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let param_obj = emit(&mut m, cir_b, Op::AllocObject { shape: empty_shape });
    let dur_val = emit(&mut m, cir_b, Op::LoadConst(c_200));
    emit_void(
        &mut m,
        cir_b,
        Op::StoreProp {
            object: param_obj,
            name: s_duration,
            value: dur_val,
        },
    );
    let cb2_def = emit(
        &mut m,
        cir_b,
        Op::DefineFunc {
            env: erek_ir::EnvBase::Current,
            body: anim_cb2_fn,
            captures: Vec::new(),
            length: 0,
        },
    );
    let cb2_clos = emit(&mut m, cir_b, Op::AllocClosure { func: cb2_def });
    emit_void(
        &mut m,
        cir_b,
        Op::StoreProp {
            object: param_obj,
            name: s_on_finish,
            value: cb2_clos,
        },
    );
    let cb1_def = emit(
        &mut m,
        cir_b,
        Op::DefineFunc {
            env: erek_ir::EnvBase::Current,
            body: anim_cb1_fn,
            captures: Vec::new(),
            length: 0,
        },
    );
    let cb1_clos = emit(&mut m, cir_b, Op::AllocClosure { func: cb1_def });
    let anim_call_iid = InstId::new(m.insts.len() as u32);
    let _ = emit(
        &mut m,
        cir_b,
        Op::Call {
            callee: anim_fn,
            this: Some(ctx_g),
            args: vec![param_obj, cb1_clos],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, cir_b, Op::Return { value: None });

    let (_main_fn, mm_b, _) = add_fn(&mut m, "func_main_0", FunctionKind::Function, 0);
    let _ = emit(
        &mut m,
        mm_b,
        Op::NewLexEnv {
            parent: erek_ir::EnvBase::Current,
            num_vars: 2,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    let c_one = m.consts.intern(Const::number(1.0));
    let c_step = m.consts.intern(Const::String(s_step));
    let c_step_m = m.consts.intern(Const::method_ref(sb_step_fn));
    let sb_mem = m.consts.push_array(vec![c_step, c_step_m, c_one]);
    let sb_cls = emit(
        &mut m,
        mm_b,
        Op::DefineClass(Box::new(erek_ir::DefineClassData {
            ctor: sb_ctor,
            heritage: None,
            members: sb_mem,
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
            value: sb_cls,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );

    let vv2_base = emit(
        &mut m,
        mm_b,
        Op::TryGetGlobal {
            name: s_view_v2,
            default: None,
        },
    );
    let s_ir = m.sym.intern("initialRender");
    let c_ir = m.consts.intern(Const::String(s_ir));
    let c_ir_m = m.consts.intern(Const::method_ref(cv2_ir_fn));
    let cv2_mem = m.consts.push_array(vec![c_ir, c_ir_m, c_one]);
    let cv2_cls = emit(
        &mut m,
        mm_b,
        Op::DefineClass(Box::new(erek_ir::DefineClassData {
            ctor: cv2_ctor,
            heritage: Some(vv2_base),
            members: cv2_mem,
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
            slot: 1,
            value: cv2_cls,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    emit_void(&mut m, mm_b, Op::Return { value: None });

    let (aug, harness_fid) = synth_cloned(&m, None).expect("ViewV2 harness");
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

    // `ViewV2.create(new CompV2())` keeps `child_cv2` and `StateBox` non-escaped!
    assert_eq!(
        oracle.site_may_escape_to_host(child_cv2_new),
        Some(false),
        "CompV2 passed to ViewV2.create must NOT escape to host"
    );
    assert_eq!(
        oracle.site_may_escape_to_host(sb_new_iid),
        Some(false),
        "StateBox captured via NewLexEnv inside animateTo closures must NOT escape to host"
    );

    // `Context.animateTo({ duration: 200, onFinish: cb2 }, cb1)` records both `cb1` and `cb2`
    // in `callees_of_call_at` with `resolution_complete == true` and resolves `this.stateBox.step()`!
    let anim_callees = pta_cg.callees_of_call_at(anim_call_iid);
    assert!(anim_callees.contains(&anim_cb1_fn));
    assert!(anim_callees.contains(&anim_cb2_fn));
    assert!(
        pta_cg
            .edge_at(anim_call_iid)
            .is_some_and(|e| e.resolution_complete)
    );
    assert!(!oracle.is_func_externally_invocable(anim_cb1_fn));
    assert!(!oracle.is_func_externally_invocable(anim_cb2_fn));

    for step_iid in [step_call_1, step_call_2] {
        let edge = pta_cg.edge_at(step_iid).expect("step call edge");
        assert_eq!(edge.targets, CallTargets::Resolved(vec![sb_step_fn]));
        assert!(edge.resolution_complete);
    }
}
