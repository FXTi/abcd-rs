//! Corpus X-rays: branching `func_main_0` constant strings and root-sliced storage key activation.

use super::*;
use erek_ir::op::{CmpOp, DefineClassData, EnvBase, LexEnvKind, MemberAttrs, ModuleVarKind};
use erek_ir::{
    ClassData, EsModule, ExportDecl, FunctionData, FunctionKind, ImportDecl, ModuleRequest,
};

fn make_multi_record_esm(records: &[(&str, &str)]) -> (Module, Vec<ClassId>) {
    let mut m = Module::new();
    let mut cids = Vec::with_capacity(records.len());
    for &(desc, name) in records {
        let d = m.sym.intern(desc);
        let n = m.sym.intern(name);
        let cid = ClassId::new(m.classes.len() as u32);
        m.classes.push(ClassData::new(d, n));
        set_class_es_module(
            &mut m,
            cid,
            EsModule {
                imports: Vec::new(),
                exports: Vec::new(),
                module_requests: Vec::new(),
            },
        );
        cids.push(cid);
    }
    (m, cids)
}

fn add_cls_method(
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
    let bb = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    fd.blocks.push(bb);
    let mut params = Vec::new();
    for i in 0..(3 + formals) {
        let p = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::Param(i),
            ty: Ty::Any,
        });
        fd.params.push(p);
        params.push(p);
    }
    m.functions.push(fd);
    m.classes[cid.index()].methods.push(fid);
    (fid, bb, params)
}

#[test]
fn branching_func_main_0_constants_and_static_helper_dyn_read_do_not_taint_escape() {
    let (mut m, cids) = make_multi_record_esm(&[
        (
            "L@bundle:app/entry/ets/common/Constants;",
            "@bundle:app/entry/ets/common/Constants",
        ),
        (
            "L@bundle:app/entry/ets/common/Helper;",
            "@bundle:app/entry/ets/common/Helper",
        ),
    ]);
    let (const_cid, helper_cid) = (cids[0], cids[1]);

    let s_constants = m.sym.intern("Constants");
    let s_spec_const = m.sym.intern("@bundle:app/entry/ets/common/Constants");
    m.class_es_module_mut(const_cid)
        .unwrap()
        .exports
        .push(ExportDecl::Local {
            local_name: s_constants,
            export_name: s_constants,
        });
    m.class_es_module_mut(helper_cid)
        .unwrap()
        .module_requests
        .push(ModuleRequest {
            specifier: s_spec_const,
            lazy: false,
        });
    m.class_es_module_mut(helper_cid)
        .unwrap()
        .imports
        .push(ImportDecl::Regular {
            local_name: s_constants,
            import_name: s_constants,
            module_request: s_spec_const,
        });

    let s_num = m.sym.intern("NUM");
    let s_select_params = m.sym.intern("SELECT_PARAMS");
    let s_select_key = m.sym.intern("selectParams");
    let s_app_storage = m.sym.intern("AppStorage");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_get_prop = m.sym.intern("getProperty");
    let s_boolean = m.sym.intern("Boolean");

    let c_hole = m.consts.intern(Const::Hole);
    let c_zero = m.consts.intern(Const::Int32(0));
    let c_one = m.consts.intern(Const::Int32(1));
    let c_two = m.consts.intern(Const::Int32(2));
    let c_undef = m.consts.intern(Const::Undefined);
    let c_sel_str = m.consts.intern(Const::String(s_select_key));
    let empty_mem = m.consts.push_array(vec![c_zero]);

    // Record 0 (`Constants.ets`): `isPhone()` helper + branching `func_main_0`.
    let (is_phone_fn, ip_b, _) =
        add_cls_method(&mut m, const_cid, "isPhone", FunctionKind::Function, 0);
    let c_true = m.consts.intern(Const::Bool(true));
    let ip_res = emit(&mut m, ip_b, Op::LoadConst(c_true));
    emit_void(
        &mut m,
        ip_b,
        Op::Return {
            value: Some(ip_res),
        },
    );

    let (const_ctor, cc_b, cc_p) =
        add_cls_method(&mut m, const_cid, "Constants", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        cc_b,
        Op::Return {
            value: Some(cc_p[2]),
        },
    );

    let (c_main, cm_entry, _) =
        add_cls_method(&mut m, const_cid, "func_main_0", FunctionKind::Function, 0);
    let cm_then = add_block(&mut m, c_main);
    let cm_else = add_block(&mut m, c_main);
    let cm_merge = add_block(&mut m, c_main);

    let _ = emit(
        &mut m,
        cm_entry,
        Op::NewLexEnv {
            parent: erek_ir::EnvBase::Current,
            num_vars: 2,
            kind: LexEnvKind::Plain,
        },
    );
    let hole_v = emit(&mut m, cm_entry, Op::LoadConst(c_hole));
    let const_cls_def = emit(
        &mut m,
        cm_entry,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: const_ctor,
            heritage: Some(hole_v),
            members: empty_mem,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    emit_void(
        &mut m,
        cm_entry,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            value: const_cls_def,
            kind: LexEnvKind::Plain,
        },
    );
    let ip_closure = closure_of(&mut m, cm_entry, is_phone_fn);
    let cond = emit(
        &mut m,
        cm_entry,
        Op::Call {
            callee: ip_closure,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
    );
    emit_void(
        &mut m,
        cm_entry,
        Op::CondBranch {
            cond,
            true_dest: cm_then,
            false_dest: cm_else,
        },
    );
    link(&mut m, cm_entry, cm_then);
    link(&mut m, cm_entry, cm_else);

    let c_then_cls = emit(
        &mut m,
        cm_then,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
    );
    let v_one = emit(&mut m, cm_then, Op::LoadConst(c_one));
    emit_void(
        &mut m,
        cm_then,
        Op::StoreProp {
            object: c_then_cls,
            name: s_num,
            value: v_one,
        },
    );
    emit_void(&mut m, cm_then, Op::Branch { dest: cm_merge });
    link(&mut m, cm_then, cm_merge);

    let c_else_cls = emit(
        &mut m,
        cm_else,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
    );
    let v_two = emit(&mut m, cm_else, Op::LoadConst(c_two));
    emit_void(
        &mut m,
        cm_else,
        Op::StoreProp {
            object: c_else_cls,
            name: s_num,
            value: v_two,
        },
    );
    emit_void(&mut m, cm_else, Op::Branch { dest: cm_merge });
    link(&mut m, cm_else, cm_merge);

    // Post-dominating `cm_merge`: initialize `Constants.SELECT_PARAMS = 'selectParams'`
    // and export `Constants` via `StoreModuleVar`!
    let c_merge_cls = emit(
        &mut m,
        cm_merge,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
    );
    let v_sel_str = emit(&mut m, cm_merge, Op::LoadConst(c_sel_str));
    emit_void(
        &mut m,
        cm_merge,
        Op::StoreProp {
            object: c_merge_cls,
            name: s_select_params,
            value: v_sel_str,
        },
    );
    emit_void(
        &mut m,
        cm_merge,
        Op::StoreModuleVar {
            index: 0,
            value: c_merge_cls,
        },
    );
    emit_void(&mut m, cm_merge, Op::Return { value: None });

    // Record 1 (`Helper.ets`): `class AppStorageHelper { static getProperty(k) { return AppStorage.get(k); } }`
    // called at 3 sites with non-mutating scalar checks, plus `AppStorage.setOrCreate(Constants.SELECT_PARAMS, param1)`.
    let (ash_ctor, ash_cb, ash_cp) = add_cls_method(
        &mut m,
        helper_cid,
        "AppStorageHelper",
        FunctionKind::Constructor,
        0,
    );
    emit_void(
        &mut m,
        ash_cb,
        Op::Return {
            value: Some(ash_cp[2]),
        },
    );

    let (get_prop_fn, gp_b, gp_p) =
        add_cls_method(&mut m, helper_cid, "getProperty", FunctionKind::Function, 1);
    let gp_as = emit(
        &mut m,
        gp_b,
        Op::TryGetGlobal {
            name: s_app_storage,
            default: None,
        },
    );
    let gp_get = emit(
        &mut m,
        gp_b,
        Op::LoadProp {
            object: gp_as,
            name: s_get,
        },
    );
    let gp_val = emit(
        &mut m,
        gp_b,
        Op::Call {
            callee: gp_get,
            this: Some(gp_as),
            args: vec![gp_p[3]],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        gp_b,
        Op::Return {
            value: Some(gp_val),
        },
    );

    let (check_fn, chk_b, chk_p) =
        add_cls_method(&mut m, helper_cid, "checkFlag", FunctionKind::Function, 1);
    let chk_helper = emit(
        &mut m,
        chk_b,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
    );
    let mut last_bool = None;
    for _ in 0..3 {
        let gp_cal = emit(
            &mut m,
            chk_b,
            Op::LoadProp {
                object: chk_helper,
                name: s_get_prop,
            },
        );
        let dyn_v = emit(
            &mut m,
            chk_b,
            Op::Call {
                callee: gp_cal,
                this: Some(chk_helper),
                args: vec![chk_p[3]],
                kind: CallKind::Dynamic,
            },
        );
        let undef_v = emit(&mut m, chk_b, Op::LoadConst(c_undef));
        let _ = emit(
            &mut m,
            chk_b,
            Op::Compare {
                op: CmpOp::StrictEq,
                lhs: dyn_v,
                rhs: undef_v,
            },
        );
        let bool_g = emit(
            &mut m,
            chk_b,
            Op::TryGetGlobal {
                name: s_boolean,
                default: None,
            },
        );
        let b_res = emit(
            &mut m,
            chk_b,
            Op::Call {
                callee: bool_g,
                this: None,
                args: vec![dyn_v],
                kind: CallKind::Direct,
            },
        );
        last_bool = Some(b_res);
    }
    emit_void(&mut m, chk_b, Op::Return { value: last_bool });

    let (_h_main, hm_b, _) =
        add_cls_method(&mut m, helper_cid, "func_main_0", FunctionKind::Function, 0);
    let _ = emit(
        &mut m,
        hm_b,
        Op::NewLexEnv {
            parent: erek_ir::EnvBase::Current,
            num_vars: 2,
            kind: LexEnvKind::Plain,
        },
    );
    let hole_ash = emit(&mut m, hm_b, Op::LoadConst(c_hole));
    let c_gp_s = m.consts.intern(Const::String(s_get_prop));
    let c_gp_m = m.consts.intern(Const::method_ref(get_prop_fn));
    let ash_mem = m.consts.push_array(vec![c_gp_s, c_gp_m, c_zero]);
    let ash_cls = emit(
        &mut m,
        hm_b,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: ash_ctor,
            heritage: Some(hole_ash),
            members: ash_mem,
            member_attrs: vec![MemberAttrs {
                is_static: true,
                kind: FunctionKind::Function,
            }],
            count: 0,
        })),
    );
    emit_void(
        &mut m,
        hm_b,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            value: ash_cls,
            kind: LexEnvKind::Plain,
        },
    );

    let chk_closure = closure_of(&mut m, hm_b, check_fn);
    let dyn_k = emit(&mut m, hm_b, Op::LoadConst(c_sel_str));
    let _ = emit(
        &mut m,
        hm_b,
        Op::Call {
            callee: chk_closure,
            this: None,
            args: vec![dyn_k],
            kind: CallKind::Direct,
        },
    );

    // Import `Constants` (even WITHOUT `ThrowUndefinedIfHole`, exercising `init_mod_slots`!)
    // and write `AppStorage.setOrCreate(Constants.SELECT_PARAMS, param1)`.
    let imp_const = emit(
        &mut m,
        hm_b,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
    );
    let sel_key = emit(
        &mut m,
        hm_b,
        Op::LoadProp {
            object: imp_const,
            name: s_select_params,
        },
    );
    let param1_site = InstId::new(m.insts.len() as u32);
    let c_empty = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let param1 = emit(&mut m, hm_b, Op::AllocObject { shape: c_empty });

    let hm_as = emit(
        &mut m,
        hm_b,
        Op::TryGetGlobal {
            name: s_app_storage,
            default: None,
        },
    );
    let hm_set = emit(
        &mut m,
        hm_b,
        Op::LoadProp {
            object: hm_as,
            name: s_set_or_create,
        },
    );
    let _ = emit(
        &mut m,
        hm_b,
        Op::Call {
            callee: hm_set,
            this: Some(hm_as),
            args: vec![sel_key, param1],
            kind: CallKind::Dynamic,
        },
    );

    let hm_get = emit(
        &mut m,
        hm_b,
        Op::LoadProp {
            object: hm_as,
            name: s_get,
        },
    );
    let lit_sel_key = emit(&mut m, hm_b, Op::LoadConst(c_sel_str));
    let read_param_iid = InstId::new(m.insts.len() as u32);
    let read_param = emit(
        &mut m,
        hm_b,
        Op::Call {
            callee: hm_get,
            this: Some(hm_as),
            args: vec![lit_sel_key],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, hm_b, Op::Return { value: None });

    let links = ohos_links(&m);
    let arkui = build_ohos_reactive_index(&m, &links);
    assert!(
        arkui.has_any_dyn_channel_read(ChannelDomain::DOMAIN_0),
        "AppStorageHelper.getProperty(key) registers a dynamic-key read on ChannelDomain::DOMAIN_0"
    );
    assert!(
        !arkui.has_any_dyn_channel_read(ChannelDomain::DOMAIN_1),
        "AppStorageHelper.getProperty(key) must NOT pollute ChannelDomain::DOMAIN_1"
    );

    let base = ohos_cg_with_links(&m, &links);
    let (_cg, tables, stats) =
        analyze_with_links_and_roots(&m, &links, &base, &PtaConfig::default(), None).into_parts();
    assert!(!stats.capped);

    let oracle = Rung2AliasOracle::new(&m, tables, stats);
    let read_ans = oracle.query(read_param, read_param_iid);
    assert!(!read_ans.has_unknown);
    assert_eq!(read_ans.sites.iter().collect::<Vec<_>>(), vec![param1_site]);
    assert_eq!(
        oracle.site_may_escape_to_host(param1_site),
        Some(false),
        "param1 stored into AppStorage.setOrCreate(Constants.SELECT_PARAMS, param1) must NOT host-escape"
    );
}

#[test]
fn root_sliced_pta_activates_only_matching_key_and_dyn_storage_writers() {
    let mut m = mk_module();
    let s_app_storage = m.sym.intern("AppStorage");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_set_and_link = m.sym.intern("setAndLink");
    let s_get = m.sym.intern("get");
    let s_key_a = m.sym.intern("keyA");
    let s_key_b = m.sym.intern("keyB");
    let s_key_c = m.sym.intern("keyC");

    let c_key_a = m.consts.intern(Const::String(s_key_a));
    let c_key_b = m.consts.intern(Const::String(s_key_b));
    let c_key_c = m.consts.intern(Const::String(s_key_c));
    let c_empty = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    // `writerKeyA`: writes `objA` under `"keyA"`.
    let (writer_a, wa_p) = add_static_func(&mut m, "writerKeyA", 0);
    let _ = wa_p;
    let wa_b = entry_of(&m, writer_a);
    let obj_a_site = InstId::new(m.insts.len() as u32);
    let obj_a = emit(&mut m, wa_b, Op::AllocObject { shape: c_empty });
    let wa_as = emit(
        &mut m,
        wa_b,
        Op::TryGetGlobal {
            name: s_app_storage,
            default: None,
        },
    );
    let wa_set = emit(
        &mut m,
        wa_b,
        Op::LoadProp {
            object: wa_as,
            name: s_set_or_create,
        },
    );
    let ka_v = emit(&mut m, wa_b, Op::LoadConst(c_key_a));
    let _ = emit(
        &mut m,
        wa_b,
        Op::Call {
            callee: wa_set,
            this: Some(wa_as),
            args: vec![ka_v, obj_a],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, wa_b, Op::Return { value: None });

    // `writerKeyB`: writes `objB` under `"keyB"` (must NOT be activated by reading `"keyA"`!).
    let (writer_b, _) = add_static_func(&mut m, "writerKeyB", 0);
    let wb_b = entry_of(&m, writer_b);
    let obj_b = emit(&mut m, wb_b, Op::AllocObject { shape: c_empty });
    let wb_as = emit(
        &mut m,
        wb_b,
        Op::TryGetGlobal {
            name: s_app_storage,
            default: None,
        },
    );
    let wb_set = emit(
        &mut m,
        wb_b,
        Op::LoadProp {
            object: wb_as,
            name: s_set_or_create,
        },
    );
    let kb_v = emit(&mut m, wb_b, Op::LoadConst(c_key_b));
    let _ = emit(
        &mut m,
        wb_b,
        Op::Call {
            callee: wb_set,
            this: Some(wb_as),
            args: vec![kb_v, obj_b],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, wb_b, Op::Return { value: None });

    // `writerKeyC`: calls `AppStorage.setAndLink("keyC", objC)` (must NOT be activated either!).
    let (writer_c, _) = add_static_func(&mut m, "writerKeyC", 0);
    let wc_b = entry_of(&m, writer_c);
    let obj_c = emit(&mut m, wc_b, Op::AllocObject { shape: c_empty });
    let wc_as = emit(
        &mut m,
        wc_b,
        Op::TryGetGlobal {
            name: s_app_storage,
            default: None,
        },
    );
    let wc_link = emit(
        &mut m,
        wc_b,
        Op::LoadProp {
            object: wc_as,
            name: s_set_and_link,
        },
    );
    let kc_v = emit(&mut m, wc_b, Op::LoadConst(c_key_c));
    let _ = emit(
        &mut m,
        wc_b,
        Op::Call {
            callee: wc_link,
            this: Some(wc_as),
            args: vec![kc_v, obj_c],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, wc_b, Op::Return { value: None });

    // `readerKeyA`: reads `AppStorage.get("keyA")`.
    let (reader_a, _) = add_static_func(&mut m, "readerKeyA", 0);
    let ra_b = entry_of(&m, reader_a);
    let ra_as = emit(
        &mut m,
        ra_b,
        Op::TryGetGlobal {
            name: s_app_storage,
            default: None,
        },
    );
    let ra_get = emit(
        &mut m,
        ra_b,
        Op::LoadProp {
            object: ra_as,
            name: s_get,
        },
    );
    let rka_v = emit(&mut m, ra_b, Op::LoadConst(c_key_a));
    let got_a = emit(
        &mut m,
        ra_b,
        Op::Call {
            callee: ra_get,
            this: Some(ra_as),
            args: vec![rka_v],
            kind: CallKind::Dynamic,
        },
    );
    let ra_ret_iid = emit_void(&mut m, ra_b, Op::Return { value: Some(got_a) });

    let links = ohos_links(&m);
    let base = ohos_cg_with_links(&m, &links);
    let (_cg, tables, stats) =
        analyze_with_links_and_roots(&m, &links, &base, &PtaConfig::default(), Some(&[reader_a]))
            .into_parts();
    assert!(!stats.capped);
    assert_eq!(
        stats.activations, 2,
        "root-sliced PTA reading \"keyA\" must activate ONLY readerKeyA + writerKeyA (not writerKeyB or writerKeyC)"
    );

    let oracle = Rung2AliasOracle::new(&m, tables, stats);
    let got_ans = oracle.query(got_a, ra_ret_iid);
    assert!(
        !got_ans.has_unknown,
        "unscanned unrelated key writers must NOT poison \"keyA\" with Obj::Unknown"
    );
    assert_eq!(got_ans.sites.iter().collect::<Vec<_>>(), vec![obj_a_site]);
}
