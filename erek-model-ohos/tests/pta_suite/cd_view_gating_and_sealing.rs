//! External base partial overrides, non-view method gating, and `ViewPU.create` sealing.

use super::cd_album_page_fixture::*;
use super::*;
use erek_analysis::callgraph::{ClosedDispatchIndex, NoAliasOracle};
use erek_ir::op::{CmpOp, LexEnvKind, MemberAttrs};
use erek_ir::{DefineClassData, FunctionData, FunctionKind};

#[test]
fn external_base_partial_override_and_ability_want_param_stay_open() {
    // Part 1 (`S8`): `BaseView extends ViewPU` (no `hook()`), `SubView extends BaseView` (`hook()`).
    // Inside `BaseView.initialRender`, `this.hook()` (`ClassInstSubtree(BaseView)`) MUST stay open!
    let mut m = mk_module();
    let viewpu_sym = m.sym.intern("ViewPU");
    let (base_ctor, bc_bb, bc_p) = add_fn(&mut m, "BaseView", FunctionKind::Constructor, 2);
    let b_self = emit(&mut m, bc_bb, Op::LoadFunction);
    let (_, b_this) = emit_call(
        &mut m,
        bc_bb,
        b_self,
        None,
        vec![bc_p[3], bc_p[4]],
        CallKind::Super,
    );
    emit_void(
        &mut m,
        bc_bb,
        Op::Return {
            value: Some(b_this),
        },
    );

    let (base_ir, bir_bb, bir_p) = add_fn(&mut m, "initialRender", FunctionKind::Function, 0);
    let hook_cal = load_prop(&mut m, bir_bb, bir_p[2], "hook");
    let (hook_call, _) = emit_call(
        &mut m,
        bir_bb,
        hook_cal,
        Some(bir_p[2]),
        vec![],
        CallKind::Dynamic,
    );
    emit_void(&mut m, bir_bb, Op::Return { value: None });

    let (sub_ctor, sc_bb, sc_p) = add_fn(&mut m, "SubView", FunctionKind::Constructor, 2);
    let s_self = emit(&mut m, sc_bb, Op::LoadFunction);
    let (_, s_this) = emit_call(
        &mut m,
        sc_bb,
        s_self,
        None,
        vec![sc_p[3], sc_p[4]],
        CallKind::Super,
    );
    emit_void(
        &mut m,
        sc_bb,
        Op::Return {
            value: Some(s_this),
        },
    );
    let (sub_hook, sh_bb, _) = add_fn(&mut m, "hook", FunctionKind::Function, 0);
    emit_void(&mut m, sh_bb, Op::Return { value: None });

    // Part 2 (`S7`): `EntryAbility extends UIAbility` with `onCreate(want)`:
    // `want` from `OhosHarness` is an external host `Want`, NOT an empty sealed literal!
    let uiab_sym = m.sym.intern("UIAbility");
    let (ab_ctor, ac_bb, ac_p) = add_fn(&mut m, "EntryAbility", FunctionKind::Constructor, 0);
    let a_self = emit(&mut m, ac_bb, Op::LoadFunction);
    let (_, a_this) = emit_call(&mut m, ac_bb, a_self, None, vec![], CallKind::Super);
    let _ = ac_p;
    emit_void(
        &mut m,
        ac_bb,
        Op::Return {
            value: Some(a_this),
        },
    );

    let (on_create, oc_bb, oc_p) = add_fn(&mut m, "onCreate", FunctionKind::Function, 2);
    let want_cb = load_prop(&mut m, oc_bb, oc_p[3], "cb");
    let (want_call, _) = emit_call(
        &mut m,
        oc_bb,
        want_cb,
        Some(oc_p[3]),
        vec![],
        CallKind::Dynamic,
    );
    emit_void(&mut m, oc_bb, Op::Return { value: None });

    let (_, main_bb, _) = add_fn(&mut m, "func_main_0", FunctionKind::Function, 0);
    let vp_global = emit(
        &mut m,
        main_bb,
        Op::TryGetGlobal {
            name: viewpu_sym,
            default: None,
        },
    );
    let base_cls = define_class(
        &mut m,
        main_bb,
        base_ctor,
        Some(vp_global),
        &[("initialRender", base_ir, FunctionKind::Function, false)],
    );
    let sub_cls = define_class(
        &mut m,
        main_bb,
        sub_ctor,
        Some(base_cls),
        &[("hook", sub_hook, FunctionKind::Function, false)],
    );
    let _ = emit_call(&mut m, main_bb, sub_cls, None, vec![], CallKind::New);

    let ua_global = emit(
        &mut m,
        main_bb,
        Op::TryGetGlobal {
            name: uiab_sym,
            default: None,
        },
    );
    let _ = define_class(
        &mut m,
        main_bb,
        ab_ctor,
        Some(ua_global),
        &[("onCreate", on_create, FunctionKind::Function, false)],
    );
    emit_void(&mut m, main_bb, Op::Return { value: None });

    let entry = EntryModelCompat::build(&m, None);
    let em = entry.active_module(&m);
    let links = ohos_links_with_harness(em, entry.harness_func);
    let base_cg = ohos_cg_with_links(em, &links);
    let closed =
        ohos_closed_dispatch_default(em, &links, &base_cg, &NoAliasOracle, entry.harness_func);

    assert!(
        !closed.is_call_closed(hook_call),
        "`this.hook()` on BaseView extending external ViewPU must remain open when BaseView lacks `hook`"
    );
    assert!(
        !closed.is_call_closed(want_call),
        "`want.cb()` in UIAbility.onCreate must not treat harness `want` placeholder as a sealed empty literal"
    );
}

#[test]
fn arkui_non_view_method_gating_subclass_custom_getter_and_consume_write_sync() {
    // Covers `S10` (non-View `initializeConsume` / `setAndLink` NOT hijacked),
    // `S10.5` (`@Consume` write propagates back to `@Provide` reader), and
    // `S11` (subclass custom getter overrides superclass `@State` reactive bridge).
    let mut m = mk_module();
    let viewpu_sym = m.sym.intern("ViewPU");
    let obs_sym = m.sym.intern("ObservedPropertyObjectPU");

    let (fn_init, fi_bb, _) = add_fn(&mut m, "fnInit", FunctionKind::Function, 0);
    emit_void(&mut m, fi_bb, Op::Return { value: None });
    let (fn_cons_write, fc_bb, _) = add_fn(&mut m, "fnConsWrite", FunctionKind::Function, 0);
    emit_void(&mut m, fc_bb, Op::Return { value: None });
    let (fn_sub_custom, fs_bb, _) = add_fn(&mut m, "fnSubCustom", FunctionKind::Function, 0);
    emit_void(&mut m, fs_bb, Op::Return { value: None });

    // 1. Non-View user class with methods named `initializeConsume` and `setAndLink` (`S10`).
    let (plain_ctor, pc_bb, pc_p) = add_fn(&mut m, "PlainStore", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        pc_bb,
        Op::Return {
            value: Some(pc_p[2]),
        },
    );
    let (plain_ic, pic_bb, _) = add_fn(&mut m, "initializeConsume", FunctionKind::Function, 1);
    emit_void(&mut m, pic_bb, Op::Return { value: None });
    let (plain_sal, psal_bb, _) = add_fn(&mut m, "setAndLink", FunctionKind::Function, 2);
    emit_void(&mut m, psal_bb, Op::Return { value: None });

    // 2. `ParentView extends ViewPU`: `@State action` (`__action` bridge) + `@Provide("shared")`.
    let (p_ctor, pvc_bb, pvc_p) = add_fn(&mut m, "ParentView", FunctionKind::Constructor, 2);
    let pv_self = emit(&mut m, pvc_bb, Op::LoadFunction);
    let (_, pv_this) = emit_call(
        &mut m,
        pvc_bb,
        pv_self,
        None,
        vec![pvc_p[3], pvc_p[4]],
        CallKind::Super,
    );
    let obs_ctor = emit(
        &mut m,
        pvc_bb,
        Op::TryGetGlobal {
            name: obs_sym,
            default: None,
        },
    );
    let fn_init_ref = load_method_ref(&mut m, pvc_bb, fn_init);
    let act_str = load_string(&mut m, pvc_bb, "action");
    let (_, w_act) = emit_call(
        &mut m,
        pvc_bb,
        obs_ctor,
        None,
        vec![fn_init_ref, pv_this, act_str],
        CallKind::New,
    );
    store_prop(&mut m, pvc_bb, pv_this, "__action", w_act);
    let sh_str = load_string(&mut m, pvc_bb, "shared");
    let (_, w_sh) = emit_call(
        &mut m,
        pvc_bb,
        obs_ctor,
        None,
        vec![fn_init_ref, pv_this, sh_str],
        CallKind::New,
    );
    store_prop(&mut m, pvc_bb, pv_this, "__shared", w_sh);
    let add_prov_cal = load_prop(&mut m, pvc_bb, pv_this, "addProvidedVar");
    let _ = emit_call(
        &mut m,
        pvc_bb,
        add_prov_cal,
        Some(pv_this),
        vec![sh_str, w_sh],
        CallKind::Dynamic,
    );
    emit_void(
        &mut m,
        pvc_bb,
        Op::Return {
            value: Some(pv_this),
        },
    );

    // `ParentView` reactive bridges `get action()` & `get shared()`, `set shared(v)`.
    let (p_get_act, pga_bb, pga_p) = add_fn(&mut m, "get_action", FunctionKind::Getter, 0);
    let b_act = load_prop(&mut m, pga_bb, pga_p[2], "__action");
    let b_act_get = load_prop(&mut m, pga_bb, b_act, "get");
    let (_, b_act_val) = emit_call(
        &mut m,
        pga_bb,
        b_act_get,
        Some(b_act),
        vec![],
        CallKind::Dynamic,
    );
    emit_void(
        &mut m,
        pga_bb,
        Op::Return {
            value: Some(b_act_val),
        },
    );

    let (p_get_sh, pgs_bb, pgs_p) = add_fn(&mut m, "get_shared", FunctionKind::Getter, 0);
    let b_sh = load_prop(&mut m, pgs_bb, pgs_p[2], "__shared");
    let b_sh_get = load_prop(&mut m, pgs_bb, b_sh, "get");
    let (_, b_sh_val) = emit_call(
        &mut m,
        pgs_bb,
        b_sh_get,
        Some(b_sh),
        vec![],
        CallKind::Dynamic,
    );
    emit_void(
        &mut m,
        pgs_bb,
        Op::Return {
            value: Some(b_sh_val),
        },
    );

    let (p_ir, pir_bb, pir_p) = add_fn(&mut m, "initialRender", FunctionKind::Function, 0);
    let sh_read = load_prop(&mut m, pir_bb, pir_p[2], "shared");
    let (parent_shared_call, _) =
        emit_call(&mut m, pir_bb, sh_read, None, vec![], CallKind::Dynamic);
    emit_void(&mut m, pir_bb, Op::Return { value: None });

    // 3. `SubView extends ParentView`: overrides `get action()` with a custom non-bridge getter (`S11`),
    //    and `@Consume("shared")` writes `fn_cons_write` via `.set(fn_cons_write)` (`S10.5`).
    let (s_ctor, svc_bb, svc_p) = add_fn(&mut m, "SubView", FunctionKind::Constructor, 2);
    let sv_self = emit(&mut m, svc_bb, Op::LoadFunction);
    let (_, sv_this) = emit_call(
        &mut m,
        svc_bb,
        sv_self,
        None,
        vec![svc_p[3], svc_p[4]],
        CallKind::Super,
    );
    let ic_cal = load_prop(&mut m, svc_bb, sv_this, "initializeConsume");
    let sh_str_s = load_string(&mut m, svc_bb, "shared");
    let (_, cw_sh) = emit_call(
        &mut m,
        svc_bb,
        ic_cal,
        Some(sv_this),
        vec![sh_str_s, sh_str_s],
        CallKind::Dynamic,
    );
    store_prop(&mut m, svc_bb, sv_this, "__cons_sh", cw_sh);
    emit_void(
        &mut m,
        svc_bb,
        Op::Return {
            value: Some(sv_this),
        },
    );

    let (s_get_act, sga_bb, _) = add_fn(&mut m, "sub_get_action", FunctionKind::Getter, 0);
    let custom_ref = load_method_ref(&mut m, sga_bb, fn_sub_custom);
    emit_void(
        &mut m,
        sga_bb,
        Op::Return {
            value: Some(custom_ref),
        },
    );

    let (s_ir, sir_bb, sir_p) = add_fn(&mut m, "subRender", FunctionKind::Function, 0);
    let cw_loaded = load_prop(&mut m, sir_bb, sir_p[2], "__cons_sh");
    let cw_set = load_prop(&mut m, sir_bb, cw_loaded, "set");
    let write_ref = load_method_ref(&mut m, sir_bb, fn_cons_write);
    let _ = emit_call(
        &mut m,
        sir_bb,
        cw_set,
        Some(cw_loaded),
        vec![write_ref],
        CallKind::Dynamic,
    );
    let sub_act_val = load_prop(&mut m, sir_bb, sir_p[2], "action");
    let (sub_act_call, _) = emit_call(&mut m, sir_bb, sub_act_val, None, vec![], CallKind::Dynamic);
    emit_void(&mut m, sir_bb, Op::Return { value: None });

    let (_, main_bb, _) = add_fn(&mut m, "func_main_0", FunctionKind::Function, 0);
    let plain_cls = define_class(
        &mut m,
        main_bb,
        plain_ctor,
        None,
        &[
            ("initializeConsume", plain_ic, FunctionKind::Function, false),
            ("setAndLink", plain_sal, FunctionKind::Function, false),
        ],
    );
    let (_, plain_inst) = emit_call(&mut m, main_bb, plain_cls, None, vec![], CallKind::New);
    let k_s = load_string(&mut m, main_bb, "k");
    let pic_cal = load_prop(&mut m, main_bb, plain_inst, "initializeConsume");
    let (plain_ic_call, _) = emit_call(
        &mut m,
        main_bb,
        pic_cal,
        Some(plain_inst),
        vec![k_s],
        CallKind::Dynamic,
    );
    let psal_cal = load_prop(&mut m, main_bb, plain_inst, "setAndLink");
    let (plain_sal_call, _) = emit_call(
        &mut m,
        main_bb,
        psal_cal,
        Some(plain_inst),
        vec![k_s, k_s],
        CallKind::Dynamic,
    );

    let vp_global = emit(
        &mut m,
        main_bb,
        Op::TryGetGlobal {
            name: viewpu_sym,
            default: None,
        },
    );
    let parent_cls = define_class(
        &mut m,
        main_bb,
        p_ctor,
        Some(vp_global),
        &[
            ("action", p_get_act, FunctionKind::Getter, false),
            ("shared", p_get_sh, FunctionKind::Getter, false),
            ("initialRender", p_ir, FunctionKind::Function, false),
        ],
    );
    let sub_cls = define_class(
        &mut m,
        main_bb,
        s_ctor,
        Some(parent_cls),
        &[
            ("action", s_get_act, FunctionKind::Getter, false),
            ("initialRender", s_ir, FunctionKind::Function, false),
        ],
    );
    let undef_cid = m.consts.intern(Const::Undefined);
    let undef_v = emit(&mut m, main_bb, Op::LoadConst(undef_cid));
    let empty_o = alloc_object(&mut m, main_bb);
    let (_, p_inst) = emit_call(
        &mut m,
        main_bb,
        parent_cls,
        None,
        vec![undef_v, empty_o],
        CallKind::New,
    );
    let pir_cal = load_prop(&mut m, main_bb, p_inst, "initialRender");
    let _ = emit_call(
        &mut m,
        main_bb,
        pir_cal,
        Some(p_inst),
        vec![],
        CallKind::Dynamic,
    );
    let empty_o2 = alloc_object(&mut m, main_bb);
    let (_, s_inst) = emit_call(
        &mut m,
        main_bb,
        sub_cls,
        None,
        vec![p_inst, empty_o2],
        CallKind::New,
    );
    let sir_cal = load_prop(&mut m, main_bb, s_inst, "initialRender");
    let _ = emit_call(
        &mut m,
        main_bb,
        sir_cal,
        Some(s_inst),
        vec![],
        CallKind::Dynamic,
    );
    emit_void(&mut m, main_bb, Op::Return { value: None });

    let links = ohos_links(&m);
    let base_cg = ohos_cg_with_links(&m, &links);
    let (pta_cg, _, _) =
        analyze_with_links_and_roots(&m, &links, &base_cg, &PtaConfig::default(), None)
            .into_parts();
    let closed = ohos_closed_dispatch_default(&m, &links, &base_cg, &NoAliasOracle, None);

    // `S10`: Non-View `PlainStore` methods resolve normally in both PTA and ClosedDispatch!
    assert_eq!(pta_cg.callees_of_call_at(plain_ic_call), &[plain_ic]);
    assert_eq!(pta_cg.callees_of_call_at(plain_sal_call), &[plain_sal]);
    assert_eq!(
        closed.resolved_callees(plain_ic_call),
        Some([plain_ic].as_slice())
    );
    assert_eq!(
        closed.resolved_callees(plain_sal_call),
        Some([plain_sal].as_slice())
    );

    // `S11`: `SubView` custom getter `get action()` shadows `ParentView`'s `@State` bridge!
    assert_eq!(pta_cg.callees_of_call_at(sub_act_call), &[fn_sub_custom]);
    assert_eq!(
        closed.resolved_callees(sub_act_call),
        Some([fn_sub_custom].as_slice())
    );

    // `S10.5`: `@Consume("shared")` write `fn_cons_write` flows back to `ParentView`'s `@Provide("shared")`!
    let mut expected_shared = vec![fn_init, fn_cons_write];
    expected_shared.sort();
    assert_eq!(
        pta_cg.callees_of_call_at(parent_shared_call),
        expected_shared.as_slice()
    );
    assert_eq!(
        closed.resolved_callees(parent_shared_call),
        Some(expected_shared.as_slice())
    );
}

#[test]
fn viewpu_create_member_registration_keeps_page_sealed_under_mutator_presence() {
    let mut m = mk_module();

    let (my_ctor, my_cbb, my_cp) = add_fn(&mut m, "MyPage", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        my_cbb,
        Op::Return {
            value: Some(my_cp[2]),
        },
    );
    let (my_helper, my_hbb, _) = add_fn(&mut m, "cleanHelper", FunctionKind::Function, 0);
    emit_void(&mut m, my_hbb, Op::Return { value: None });

    // Uninstantiated `OtherPage` with same method name so `base_cg` has >1 candidate.
    let (other_ctor, other_cbb, other_cp) =
        add_fn(&mut m, "OtherPage", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        other_cbb,
        Op::Return {
            value: Some(other_cp[2]),
        },
    );
    let (other_helper, other_hbb, _) = add_fn(&mut m, "cleanHelper", FunctionKind::Function, 0);
    emit_void(&mut m, other_hbb, Op::Return { value: None });

    let (_, main_bb, _) = add_fn(&mut m, "func_main_0", FunctionKind::Function, 0);
    let viewpu_base = try_global(&mut m, main_bb, "ViewPU");
    let my_page_cls = define_class(
        &mut m,
        main_bb,
        my_ctor,
        Some(viewpu_base),
        &[("cleanHelper", my_helper, FunctionKind::Function, false)],
    );
    let _other_cls = define_class(
        &mut m,
        main_bb,
        other_ctor,
        None,
        &[("cleanHelper", other_helper, FunctionKind::Function, false)],
    );

    let undef_v = load_undef(&mut m, main_bb);
    let params_obj = alloc_object(&mut m, main_bb);
    let (_, page) = emit_call(
        &mut m,
        main_bb,
        my_page_cls,
        None,
        vec![undef_v, params_obj],
        CallKind::New,
    );

    // Ensure `inst_mutator_funcs` is active AND `arr[dynIdx] = page` is present in `func_main_0`.
    let ext_obj = try_global(&mut m, main_bb, "extMutTarget");
    let dyn_idx = try_global(&mut m, main_bb, "dynIdx");
    let clos_fn = make_closure(&mut m, main_bb, other_helper, 0);
    emit_void(
        &mut m,
        main_bb,
        Op::StorePropDyn {
            object: ext_obj,
            key: dyn_idx,
            value: clos_fn,
        },
    );
    let empty_arr_cid = m.consts.push_array(vec![]);
    let local_arr = emit(
        &mut m,
        main_bb,
        Op::AllocArray {
            shape: Some(empty_arr_cid),
        },
    );
    emit_void(
        &mut m,
        main_bb,
        Op::StorePropDyn {
            object: local_arr,
            key: dyn_idx,
            value: page,
        },
    );

    // `ViewPU.create(page)` must be recognized as a root registration call!
    let create_fn = load_prop(&mut m, main_bb, viewpu_base, "create");
    let (create_call, _) = emit_call(
        &mut m,
        main_bb,
        create_fn,
        Some(viewpu_base),
        vec![page],
        CallKind::Dynamic,
    );

    let helper_cal = load_prop(&mut m, main_bb, page, "cleanHelper");
    let (helper_call, _) = emit_call(
        &mut m,
        main_bb,
        helper_cal,
        Some(page),
        vec![],
        CallKind::Dynamic,
    );
    emit_void(&mut m, main_bb, Op::Return { value: None });

    let links = ohos_links(&m);
    let arkui = build_ohos_reactive_index(&m, &links);
    assert!(arkui.is_root_registration_call(create_call));

    let base_cg = ohos_cg_with_links(&m, &links);
    assert!(!base_cg.edge_at(helper_call).unwrap().resolution_complete);

    let closed = ohos_closed_dispatch_default(&m, &links, &base_cg, &NoAliasOracle, None);
    assert!(closed.is_call_closed(helper_call));
    assert_eq!(
        closed.resolved_callees(helper_call),
        Some([my_helper].as_slice())
    );
    let ref_cg = CallGraph::refine_with_closed_dispatch(&m, &links, &base_cg, &closed);
    assert!(ref_cg.edge_at(helper_call).unwrap().resolution_complete);
    assert_eq!(ref_cg.callees_of_call_at(helper_call), &[my_helper]);
}
