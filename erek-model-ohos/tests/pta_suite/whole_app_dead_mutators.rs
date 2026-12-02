//! Whole-app OHOS harness dead mutators & `__assign` sealing vs active unsealing.

use super::*;
use erek_analysis::callgraph::{ClosedDispatchIndex, NoAliasOracle};
use erek_ir::op::{CmpOp, DefineClassData, EnvBase, LexEnvKind, MemberAttrs, ModuleVarKind};
use erek_ir::{
    ClassData, EsModule, ExportDecl, FunctionData, FunctionKind, ImportDecl, ModuleRequest,
};

#[test]
fn ohos_harness_dead_mutators_and_apply_assign_seal_unrelated_classes_and_unseal_on_active() {
    let mut m = Module::new();
    let d_idx = m.sym.intern("L@bundle:app/entry/ets/pages/Index;");
    let n_idx = m.sym.intern("@bundle:app/entry/ets/pages/Index");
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

    let s_uiab = m.sym.intern("UIAbility");
    let uiab_g = emit(
        &mut m,
        mm_b,
        Op::TryGetGlobal {
            name: s_uiab,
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
