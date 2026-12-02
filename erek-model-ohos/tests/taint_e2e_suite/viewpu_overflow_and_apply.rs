//! `ViewPU` overflow prototype accessor & static `apply` closed-dispatch taint test.

use crate::i94_helpers::*;
use crate::i94_helpers::{emit_print, std_config_at};
use crate::taint_common::*;
use crate::taint_common::*;
use erek_ir::consts::Const;
use erek_ir::module::FunctionKind;
use erek_ir::op::{DefineClassData, MemberAttrs};
use erek_ir::{CallKind, Edge, EdgeKind, LitMethodKind, Modifiers, Op};
use erek_taint::driver::{run_taint, run_taint_full};
use erek_taint::fact::{Fact, TaintBase};
use erek_taint::summary::{Endpoint, Summary};
use erek_taint::{SinkSpec, SourceSpec, TaintConfig};

#[test]
fn arkui_viewpu_overflow_proto_accessor_and_static_apply_closed_dispatch() {
    let mut m = mk_module();
    let proto_sym = intern(&mut m, "prototype");
    let clean_sym = intern(&mut m, "cleanHelper");
    let leak_sym = intern(&mut m, "leakHelper");
    let create_sym = intern(&mut m, "create");
    let join_sym = intern(&mut m, "join");
    let info_sym = intern(&mut m, "info");

    // Unrelated dynamic mutator so `inst_mutator_funcs` is non-empty in the module.
    let fn_unrelated_mut = add_func_named(&mut m, "unrelatedMutator");
    m.func_mut(fn_unrelated_mut).unwrap().modifiers = Modifiers::STATIC;
    {
        let b = entry_of(&m, fn_unrelated_mut);
        add_param(&mut m, fn_unrelated_mut, 0);
        add_param(&mut m, fn_unrelated_mut, 1);
        add_param(&mut m, fn_unrelated_mut, 2);
        let obj = add_param(&mut m, fn_unrelated_mut, 3);
        let dyn_k = add_param(&mut m, fn_unrelated_mut, 4);
        let dyn_fn = add_param(&mut m, fn_unrelated_mut, 5);
        emit_void(
            &mut m,
            b,
            Op::StorePropDyn {
                object: obj,
                key: dyn_k,
                value: dyn_fn,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }

    // `Page` derived constructor: `return super(...)`.
    let page_ctor = add_func_named(&mut m, "Page");
    m.func_mut(page_ctor).unwrap().kind = FunctionKind::Constructor;
    m.func_mut(page_ctor).unwrap().modifiers = Modifiers::STATIC;
    {
        let b = entry_of(&m, page_ctor);
        let f_obj = add_param(&mut m, page_ctor, 0);
        add_param(&mut m, page_ctor, 1);
        let this_v = add_param(&mut m, page_ctor, 2);
        let sup_res = emit(
            &mut m,
            b,
            Op::Call {
                callee: f_obj,
                this: Some(this_v),
                args: vec![],
                kind: CallKind::Super,
            },
        );
        emit_void(
            &mut m,
            b,
            Op::Return {
                value: Some(sup_res),
            },
        );
    }

    // Overflow prototype method 1 (`cleanHelper(x)` -> returns `"ok"`, ignoring `x`).
    let page_clean = add_func_named(&mut m, "Page_cleanHelper");
    m.func_mut(page_clean).unwrap().modifiers = Modifiers::STATIC;
    {
        let b = entry_of(&m, page_clean);
        add_param(&mut m, page_clean, 0);
        add_param(&mut m, page_clean, 1);
        add_param(&mut m, page_clean, 2);
        add_param(&mut m, page_clean, 3);
        let ok = load_string(&mut m, b, "ok");
        emit_void(&mut m, b, Op::Return { value: Some(ok) });
    }

    // Overflow prototype method 2 (`leakHelper(x)` -> returns `x`).
    let page_leak = add_func_named(&mut m, "Page_leakHelper");
    m.func_mut(page_leak).unwrap().modifiers = Modifiers::STATIC;
    {
        let b = entry_of(&m, page_leak);
        add_param(&mut m, page_leak, 0);
        add_param(&mut m, page_leak, 1);
        add_param(&mut m, page_leak, 2);
        let arg = add_param(&mut m, page_leak, 3);
        emit_void(&mut m, b, Op::Return { value: Some(arg) });
    }

    // `@State` getter/setter attached via `DefineGetterSetterByValue`.
    let page_get_state = add_func_named(&mut m, "Page_getState");
    m.func_mut(page_get_state).unwrap().modifiers = Modifiers::STATIC;
    {
        let b = entry_of(&m, page_get_state);
        add_param(&mut m, page_get_state, 0);
        add_param(&mut m, page_get_state, 1);
        add_param(&mut m, page_get_state, 2);
        let z = load_number(&mut m, b, 0.0);
        emit_void(&mut m, b, Op::Return { value: Some(z) });
    }
    let page_set_state = add_func_named(&mut m, "Page_setState");
    m.func_mut(page_set_state).unwrap().modifiers = Modifiers::STATIC;
    {
        let b = entry_of(&m, page_set_state);
        add_param(&mut m, page_set_state, 0);
        add_param(&mut m, page_set_state, 1);
        add_param(&mut m, page_set_state, 2);
        add_param(&mut m, page_set_state, 3);
        emit_void(&mut m, b, Op::Return { value: None });
    }

    // Static `Log` class: `static join() { return "tag"; }` and
    // `static info(x) { return this.join(...[x]); }` (`CallKind::Apply`).
    let log_ctor = add_func_named(&mut m, "Log");
    m.func_mut(log_ctor).unwrap().kind = FunctionKind::Constructor;
    m.func_mut(log_ctor).unwrap().modifiers = Modifiers::STATIC;
    {
        let b = entry_of(&m, log_ctor);
        add_param(&mut m, log_ctor, 0);
        add_param(&mut m, log_ctor, 1);
        let tv = add_param(&mut m, log_ctor, 2);
        emit_void(&mut m, b, Op::Return { value: Some(tv) });
    }
    let log_join = add_func_named(&mut m, "Log_join");
    m.func_mut(log_join).unwrap().modifiers = Modifiers::STATIC;
    {
        let b = entry_of(&m, log_join);
        add_param(&mut m, log_join, 0);
        add_param(&mut m, log_join, 1);
        add_param(&mut m, log_join, 2);
        add_param(&mut m, log_join, 3);
        let tag = load_string(&mut m, b, "tag");
        emit_void(&mut m, b, Op::Return { value: Some(tag) });
    }
    let log_info = add_func_named(&mut m, "Log_info");
    m.func_mut(log_info).unwrap().modifiers = Modifiers::STATIC;
    {
        let b = entry_of(&m, log_info);
        add_param(&mut m, log_info, 0);
        add_param(&mut m, log_info, 1);
        let cls_this = add_param(&mut m, log_info, 2);
        let msg = add_param(&mut m, log_info, 3);
        let jf = emit(
            &mut m,
            b,
            Op::LoadProp {
                object: cls_this,
                name: join_sym,
            },
        );
        let spread_buf = emit(&mut m, b, Op::AllocArray { shape: None });
        let idx0 = load_number(&mut m, b, 0.0);
        emit_void(
            &mut m,
            b,
            Op::StoreOwnPropIdx {
                object: spread_buf,
                index: idx0,
                value: msg,
                kind: erek_ir::OwnStoreKind::OwnProp,
            },
        );
        let joined = emit(
            &mut m,
            b,
            Op::Call {
                callee: jf,
                this: Some(cls_this),
                args: vec![spread_buf],
                kind: CallKind::Apply,
            },
        );
        emit_void(
            &mut m,
            b,
            Op::Return {
                value: Some(joined),
            },
        );
    }

    let empty_members = {
        let n_inst = push_const(&mut m, Const::Int32(0));
        push_const(&mut m, Const::ArrayLiteral(vec![n_inst]))
    };
    let log_members = {
        let n_inst = push_const(&mut m, Const::Int32(0));
        let k_join = push_const(&mut m, Const::String(join_sym));
        let v_join = push_const(
            &mut m,
            Const::MethodRef {
                func: log_join,
                kind: LitMethodKind::Method,
            },
        );
        let k_info = push_const(&mut m, Const::String(info_sym));
        let v_info = push_const(
            &mut m,
            Const::MethodRef {
                func: log_info,
                kind: LitMethodKind::Method,
            },
        );
        let n_stat = push_const(&mut m, Const::Int32(2));
        push_const(
            &mut m,
            Const::ArrayLiteral(vec![n_inst, k_join, v_join, k_info, v_info, n_stat]),
        )
    };

    let main_fn = add_func_named(&mut m, "func_main_0");
    let entry = entry_of(&m, main_fn);
    add_param(&mut m, main_fn, 0);
    let secret = add_param(&mut m, main_fn, 1);
    let dyn_idx = add_param(&mut m, main_fn, 2);

    let viewpu_base = try_get_global(&mut m, entry, "ViewPU");
    let page_cls = emit(
        &mut m,
        entry,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: page_ctor,
            heritage: Some(viewpu_base),
            members: empty_members,
            member_attrs: vec![],
            count: 0,
        })),
    );
    let proto = emit(
        &mut m,
        entry,
        Op::LoadProp {
            object: page_cls,
            name: proto_sym,
        },
    );
    let ref_clean = load_method_ref(&mut m, entry, page_clean);
    let def_clean = emit(
        &mut m,
        entry,
        Op::DefineMethod {
            object: proto,
            name: clean_sym,
            func: ref_clean,
            length: 1,
        },
    );
    emit_void(
        &mut m,
        entry,
        Op::StoreOwnPropName {
            object: proto,
            name: clean_sym,
            value: def_clean,
            kind: erek_ir::OwnStoreKind::DefineProperty,
        },
    );
    let ref_leak = load_method_ref(&mut m, entry, page_leak);
    emit_void(
        &mut m,
        entry,
        Op::StoreProp {
            object: proto,
            name: leak_sym,
            value: ref_leak,
        },
    );
    let state_key = load_string(&mut m, entry, "stateVal");
    let ref_get = load_method_ref(&mut m, entry, page_get_state);
    let ref_set = load_method_ref(&mut m, entry, page_set_state);
    let false_cid = push_const(&mut m, Const::Bool(false));
    let false_v = emit(&mut m, entry, Op::LoadConst(false_cid));
    let _ = emit(
        &mut m,
        entry,
        Op::DefineGetterSetterByValue {
            obj: proto,
            key: state_key,
            getter: ref_get,
            setter: ref_set,
            set_name: false_v,
        },
    );

    let log_cls = emit(
        &mut m,
        entry,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: log_ctor,
            heritage: None,
            members: log_members,
            member_attrs: vec![
                MemberAttrs {
                    is_static: true,
                    kind: FunctionKind::Function,
                },
                MemberAttrs {
                    is_static: true,
                    kind: FunctionKind::Function,
                },
            ],
            count: 0,
        })),
    );

    let page = emit(
        &mut m,
        entry,
        Op::Call {
            callee: page_cls,
            this: None,
            args: vec![],
            kind: CallKind::New,
        },
    );
    // Store `page` into a fresh local array via `StorePropDyn` (`arr[dyn_idx] = page`)
    // and pass `page` to clean external `ViewPU.create(page)`.
    let local_arr = emit(&mut m, entry, Op::AllocArray { shape: None });
    emit_void(
        &mut m,
        entry,
        Op::StorePropDyn {
            object: local_arr,
            key: dyn_idx,
            value: page,
        },
    );
    let create_fn = emit(
        &mut m,
        entry,
        Op::LoadProp {
            object: viewpu_base,
            name: create_sym,
        },
    );
    let _ = emit(
        &mut m,
        entry,
        Op::Call {
            callee: create_fn,
            this: Some(viewpu_base),
            args: vec![page],
            kind: CallKind::Dynamic,
        },
    );

    let clean_fn = emit(
        &mut m,
        entry,
        Op::LoadProp {
            object: page,
            name: clean_sym,
        },
    );
    let clean_res = emit(
        &mut m,
        entry,
        Op::Call {
            callee: clean_fn,
            this: Some(page),
            args: vec![secret],
            kind: CallKind::Dynamic,
        },
    );
    let sink_page_clean = emit_print(&mut m, entry, clean_res);

    let leak_fn = emit(
        &mut m,
        entry,
        Op::LoadProp {
            object: page,
            name: leak_sym,
        },
    );
    let leak_res = emit(
        &mut m,
        entry,
        Op::Call {
            callee: leak_fn,
            this: Some(page),
            args: vec![secret],
            kind: CallKind::Dynamic,
        },
    );
    let sink_page_leak = emit_print(&mut m, entry, leak_res);

    let log_info_fn = emit(
        &mut m,
        entry,
        Op::LoadProp {
            object: log_cls,
            name: info_sym,
        },
    );
    let log_res = emit(
        &mut m,
        entry,
        Op::Call {
            callee: log_info_fn,
            this: Some(log_cls),
            args: vec![secret],
            kind: CallKind::Dynamic,
        },
    );
    let sink_log_clean = emit_print(&mut m, entry, log_res);
    emit_void(&mut m, entry, Op::Return { value: None });

    let cfg = TaintConfig {
        sources: vec![SourceSpec::FunctionParams {
            name: "func_main_0".to_owned(),
            params: Some(vec![1]),
        }],
        native_identity: true,
        ..std_config_at(2)
    };
    let report = crate::ohos_run_taint(&m, &cfg);
    let hit_calls: Vec<_> = report.hits.iter().map(|h| h.call).collect();
    assert!(
        hit_calls.contains(&sink_page_leak),
        "closed overflow prototype method `page.leakHelper(secret)` must propagate taint: {hit_calls:?}"
    );
    assert!(
        !hit_calls.contains(&sink_page_clean),
        "closed `ViewPU` subclass overflow prototype method `page.cleanHelper(secret)` must not trigger `native_identity`: {hit_calls:?}"
    );
    assert!(
        !hit_calls.contains(&sink_log_clean),
        "closed static `Log.info(secret)` using `CallKind::Apply` must not trigger `native_identity`: {hit_calls:?}"
    );
}
