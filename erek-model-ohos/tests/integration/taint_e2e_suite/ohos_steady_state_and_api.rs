//! Issue #94 regressions: `globalThis` (`R7`), `#private` fields, `export * as ns` (`R8`),
//! captured `LexVar` level shifts (`R10`), DAG sharing, steady-state OHOS lifecycle (`D3`),
//! `Endpoint::parse` (`L6`), and `FlowSink` zero-copy parity (`D6`).

use std::cell::RefCell;
use std::collections::HashMap;

use crate::taint_ohos_e2e::taint_common::*;
use erek_analysis::callgraph::CallGraph;
use erek_analysis::dataflow::Rung0AliasOracle;
use erek_ir::consts::Const;
use erek_ir::function::FunctionData;
use erek_ir::module::{ClassData, EsModule, ExportDecl, FunctionKind, ImportDecl, ModuleRequest};
use erek_ir::op::{DefineClassData, MemberAttrs, ModuleVarKind, SuperKey};
use erek_ir::{
    CallKind, ClassId, Edge, EdgeKind, FuncId, LexEnvKind, LitMethodKind, Modifiers, Module, Op,
};
use erek_taint::driver::run_taint;
use erek_taint::fact::Fact;
use erek_taint::names::{call_base_value, callee_name_candidates};
use erek_taint::summary::Endpoint;
use erek_taint::{
    Oracle, ProtoFamily, PrototypeResolver, SinkSpec, SourceSpec, SummaryRegistry, TaintConfig,
};

use crate::taint_ohos_e2e::i94_helpers::{emit_print, std_config_at};

/// `names.rs` & `prototype.rs` diamond DAG sharing (`Phi(v, v)` and shared `v`
/// across two `LoadProp`s), `call_base_value` `Op::Mov` peeling across all member
/// load ops, `gap::resolve_callback_funcs` with `DefineMethod`, and `OhmUrl`.
#[test]
fn names_and_prototype_diamond_dag_sharing_and_call_base_mov_peeling() {
    let mut m = mk_module();
    let cb_fn = add_func_named(&mut m, "myMethodCb");
    {
        let cb_b = entry_of(&m, cb_fn);
        emit_void(&mut m, cb_b, Op::Return { value: None });
    }

    let f = add_func_named(&mut m, "func_main_0");
    let b0 = entry_of(&m, f);
    let b1 = add_block(&mut m, f);
    let b2 = add_block(&mut m, f);
    let b_join = add_block(&mut m, f);

    // Shared root `v_glob = TryGetGlobal("console")` and `v_arr = AllocArray` across a diamond `Phi`.
    let v_glob = try_get_global(&mut m, b0, "console");
    let v_arr = alloc_array(&mut m, b0);
    let cond = load_number(&mut m, b0, 1.0);
    emit_void(
        &mut m,
        b0,
        Op::CondBranch {
            cond,
            true_dest: b1,
            false_dest: b2,
        },
    );
    link(&mut m, b0, b1);
    link(&mut m, b0, b2);

    let log_sym = intern(&mut m, "log");
    let warn_sym = intern(&mut m, "warn");
    let lp1 = emit(
        &mut m,
        b1,
        Op::LoadProp {
            object: v_glob,
            name: log_sym,
        },
    );
    let a1 = emit(&mut m, b1, Op::Mov { src: v_arr });
    emit_void(&mut m, b1, Op::Branch { dest: b_join });
    link(&mut m, b1, b_join);

    let lp2 = emit(
        &mut m,
        b2,
        Op::LoadProp {
            object: v_glob,
            name: warn_sym,
        },
    );
    let a2 = emit(&mut m, b2, Op::Mov { src: v_arr });
    emit_void(&mut m, b2, Op::Branch { dest: b_join });
    link(&mut m, b2, b_join);

    let phi_callee = emit(
        &mut m,
        b_join,
        Op::Phi {
            entries: vec![
                (
                    Edge {
                        from: b1,
                        kind: EdgeKind::Normal,
                    },
                    lp1,
                ),
                (
                    Edge {
                        from: b2,
                        kind: EdgeKind::Normal,
                    },
                    lp2,
                ),
            ],
        },
    );
    let phi_arr = emit(
        &mut m,
        b_join,
        Op::Phi {
            entries: vec![
                (
                    Edge {
                        from: b1,
                        kind: EdgeKind::Normal,
                    },
                    a1,
                ),
                (
                    Edge {
                        from: b2,
                        kind: EdgeKind::Normal,
                    },
                    a2,
                ),
            ],
        },
    );
    let iter_val = emit(&mut m, b_join, Op::GetIterator { obj: phi_arr });

    // `call_base_value` Mov peeling across LoadProp, LoadPropDyn, LoadPropIdx, LoadPrivate, LoadSuper, and `this`.
    let recv = alloc_object(&mut m, b_join);
    let recv_mov = emit(&mut m, b_join, Op::Mov { src: recv });
    let idx0 = load_number(&mut m, b_join, 0.0);

    let m_prop = emit(
        &mut m,
        b_join,
        Op::LoadProp {
            object: recv_mov,
            name: log_sym,
        },
    );
    let m_prop_mov = emit(&mut m, b_join, Op::Mov { src: m_prop });
    let c_prop = push_inst(
        &mut m,
        b_join,
        Op::Call {
            callee: m_prop_mov,
            this: None,
            args: vec![],
            kind: CallKind::Dynamic,
        },
    );

    let m_dyn = emit(
        &mut m,
        b_join,
        Op::LoadPropDyn {
            object: recv_mov,
            key: idx0,
        },
    );
    let m_dyn_mov = emit(&mut m, b_join, Op::Mov { src: m_dyn });
    let c_dyn = push_inst(
        &mut m,
        b_join,
        Op::Call {
            callee: m_dyn_mov,
            this: None,
            args: vec![],
            kind: CallKind::Dynamic,
        },
    );

    let m_idx = emit(
        &mut m,
        b_join,
        Op::LoadPropIdx {
            object: recv_mov,
            index: idx0,
        },
    );
    let m_idx_mov = emit(&mut m, b_join, Op::Mov { src: m_idx });
    let c_idx = push_inst(
        &mut m,
        b_join,
        Op::Call {
            callee: m_idx_mov,
            this: None,
            args: vec![],
            kind: CallKind::Dynamic,
        },
    );

    let m_priv = emit(
        &mut m,
        b_join,
        Op::LoadPrivate {
            level: 0,
            slot: 0,
            obj: recv_mov,
        },
    );
    let m_priv_mov = emit(&mut m, b_join, Op::Mov { src: m_priv });
    let c_priv = push_inst(
        &mut m,
        b_join,
        Op::Call {
            callee: m_priv_mov,
            this: None,
            args: vec![],
            kind: CallKind::Dynamic,
        },
    );

    let m_sup = emit(
        &mut m,
        b_join,
        Op::LoadSuper {
            key: SuperKey::Name(log_sym),
            this_value: recv_mov,
        },
    );
    let m_sup_mov = emit(&mut m, b_join, Op::Mov { src: m_sup });
    let c_sup = push_inst(
        &mut m,
        b_join,
        Op::Call {
            callee: m_sup_mov,
            this: None,
            args: vec![],
            kind: CallKind::Dynamic,
        },
    );

    let c_this = push_inst(
        &mut m,
        b_join,
        Op::Call {
            callee: v_glob,
            this: Some(recv_mov),
            args: vec![],
            kind: CallKind::Dynamic,
        },
    );

    // `DefineMethod` callback resolution via `gap::resolve_callback_funcs`.
    let def_cb = emit(
        &mut m,
        b_join,
        Op::DefineFunc {
            body: cb_fn,
            env: erek_ir::EnvBase::Current,
            captures: vec![],
            length: 0,
        },
    );
    let dm_val = emit(
        &mut m,
        b_join,
        Op::DefineMethod {
            object: recv,
            name: log_sym,
            func: def_cb,
            length: 0,
        },
    );
    emit_void(&mut m, b_join, Op::Return { value: None });

    // 1. Both branches of the diamond `Phi` sharing `v_glob` resolve!
    let cands = callee_name_candidates(&m, phi_callee);
    assert!(
        cands.contains(&"console.log".to_owned()) && cands.contains(&"console.warn".to_owned()),
        "diamond DAG sharing `v_glob` must keep both candidates: {cands:?}"
    );

    // 2. Diamond `Phi(Mov(v_arr), Mov(v_arr))` -> `GetIterator` stays `Iterator` AND `precise == true`!
    let oracle = Oracle::Rung0(Rung0AliasOracle::new(&m));
    let memo = RefCell::new(HashMap::new());
    let resolver = PrototypeResolver::new(&m, &oracle, &memo);
    let fam_arr = resolver.families_of(phi_arr, c_prop);
    assert!(fam_arr.families.contains(&ProtoFamily::Array));
    assert!(
        fam_arr.precise,
        "acyclic diamond Phi(Mov(arr), Mov(arr)) must stay precise"
    );
    let fam_iter = resolver.families_of(iter_val, c_prop);
    assert!(
        fam_iter.families.contains(&ProtoFamily::Iterator),
        "GetIterator over diamond array must resolve Iterator: {fam_iter:?}"
    );

    // 3. `call_base_value` peels `Mov` on both `callee` and `this` across all 5 member-load ops!
    for cid in [c_prop, c_dyn, c_idx, c_priv, c_sup, c_this] {
        assert_eq!(
            call_base_value(&m, m.inst(cid).unwrap()),
            Some(recv),
            "call {cid:?} must recover peeled receiver `recv`"
        );
    }

    // 4. `gap::resolve_callback_funcs` resolves `DefineMethod`!
    let cbs = erek_taint::gap::resolve_callback_funcs(&m, &oracle, dm_val, c_prop);
    assert_eq!(cbs, vec![cb_fn]);

    // 5. `OhmUrl`-backed `normalize_sdk_specifier`.
    assert_eq!(
        erek_model_ohos::taint::normalize_sdk_specifier("@ohos:net.http"),
        "@ohos.net.http"
    );
    assert_eq!(
        erek_model_ohos::taint::normalize_sdk_specifier("@kit:NetworkKit"),
        "@kit.NetworkKit"
    );
    assert_eq!(
        erek_model_ohos::taint::normalize_sdk_specifier("@hms:core.push"),
        "@hms.core.push"
    );
    assert_eq!(
        erek_model_ohos::taint::normalize_sdk_specifier(
            "@normalized:N&entry&com.demo&entry/src/main/ets/Api&1.0.0"
        ),
        "entry/src/main/ets/Api"
    );
}

/// `D3`: `EntryModel` steady-state `while (*)` OHOS lifecycle loop discovers
/// order-independent cross-callback taint flows (`onNewWant` / `onBackground`
/// writing `this.pendingWant = want` and `onForeground` reading `this.pendingWant`
/// into `@ohos.hilog.info`, even though `onForeground` precedes `onBackground`
/// in linear declaration order!).
#[test]
fn ohos_entry_model_steady_state_order_independent_lifecycle_flow() {
    let mut m = Module::new();
    let cid = ClassId::new(0);
    let desc = m.sym.intern("LEntryAbility;");
    let ui_ability_sym = m.sym.intern("UIAbility");
    let ability_spec = m.sym.intern("@ohos:app.ability.UIAbility");
    let hilog_spec = m.sym.intern("@ohos:hilog");
    let hilog_sym = m.sym.intern("hilog");
    let default_sym = m.sym.intern("default");
    let entry_sym = m.sym.intern("EntryAbility");
    let info_sym = m.sym.intern("info");
    let pending_sym = m.sym.intern("pendingWant");
    let on_fg_sym = m.sym.intern("onForeground");
    let on_bg_sym = m.sym.intern("onBackground");
    let on_nw_sym = m.sym.intern("onNewWant");

    let mut cls = ClassData::new(desc, desc);
    cls.role = erek_ir::ClassRole::ModuleRecord;
    m.classes.push(cls);
    m.add_module_record(erek_ir::ModuleRecord {
        name: desc,
        owner_class: Some(cid),
        entry_func: None,
        kind: erek_ir::ModuleRecordKind::Esm(EsModule {
            imports: vec![
                ImportDecl::Regular {
                    local_name: ui_ability_sym,
                    import_name: default_sym,
                    module_request: ability_spec,
                },
                ImportDecl::Regular {
                    local_name: hilog_sym,
                    import_name: default_sym,
                    module_request: hilog_spec,
                },
            ],
            exports: vec![ExportDecl::Local {
                export_name: default_sym,
                local_name: entry_sym,
            }],
            module_requests: vec![
                ModuleRequest {
                    specifier: ability_spec,
                    lazy: false,
                },
                ModuleRequest {
                    specifier: hilog_spec,
                    lazy: false,
                },
            ],
        }),
    });

    let mk_fn = |m: &mut Module, name: &str, kind: FunctionKind| -> FuncId {
        let nsym = m.sym.intern(name);
        let fid = FuncId::new(m.functions.len() as u32);
        let mut fd = FunctionData::new(cid, nsym, kind);
        fd.modifiers = Modifiers::STATIC;
        m.functions.push(fd);
        m.classes[0].methods.push(fid);
        add_block(m, fid);
        fid
    };

    let ctor = mk_fn(&mut m, "EntryAbility", FunctionKind::Constructor);
    {
        let b = entry_of(&m, ctor);
        add_param(&mut m, ctor, 0);
        add_param(&mut m, ctor, 1);
        let this_v = add_param(&mut m, ctor, 2);
        emit_void(
            &mut m,
            b,
            Op::Return {
                value: Some(this_v),
            },
        );
    }

    // `onForeground(this)` reads `this.pendingWant` and logs it via `hilog.info`.
    let on_fg = mk_fn(&mut m, "onForeground", FunctionKind::Function);
    let hilog_call_iid;
    {
        let b = entry_of(&m, on_fg);
        add_param(&mut m, on_fg, 0);
        add_param(&mut m, on_fg, 1);
        let this_v = add_param(&mut m, on_fg, 2);
        let pw = emit(
            &mut m,
            b,
            Op::LoadProp {
                object: this_v,
                name: pending_sym,
            },
        );
        let hilog_mod = emit(
            &mut m,
            b,
            Op::LoadModuleVar {
                index: 1,
                kind: ModuleVarKind::External,
            },
        );
        let info_fn = emit(
            &mut m,
            b,
            Op::LoadProp {
                object: hilog_mod,
                name: info_sym,
            },
        );
        let dom = load_number(&mut m, b, 0.0);
        let tag = load_string(&mut m, b, "tag");
        hilog_call_iid = push_inst(
            &mut m,
            b,
            Op::Call {
                callee: info_fn,
                this: Some(hilog_mod),
                args: vec![dom, tag, pw],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }

    // `onNewWant(want, launchParam)` runs LATER in linear order and stores `this.pendingWant = want`!
    let on_nw = mk_fn(&mut m, "onNewWant", FunctionKind::Function);
    {
        let b = entry_of(&m, on_nw);
        add_param(&mut m, on_nw, 0);
        add_param(&mut m, on_nw, 1);
        let this_v = add_param(&mut m, on_nw, 2);
        let want_v = add_param(&mut m, on_nw, 3);
        emit_void(
            &mut m,
            b,
            Op::StoreProp {
                object: this_v,
                name: pending_sym,
                value: want_v,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }

    let on_bg = mk_fn(&mut m, "onBackground", FunctionKind::Function);
    {
        let b = entry_of(&m, on_bg);
        add_param(&mut m, on_bg, 0);
        add_param(&mut m, on_bg, 1);
        add_param(&mut m, on_bg, 2);
        emit_void(&mut m, b, Op::Return { value: None });
    }

    let members_cid = {
        let k1 = push_const(&mut m, Const::String(on_fg_sym));
        let v1 = push_const(
            &mut m,
            Const::MethodRef {
                func: on_fg,
                kind: LitMethodKind::Method,
            },
        );
        let k2 = push_const(&mut m, Const::String(on_bg_sym));
        let v2 = push_const(
            &mut m,
            Const::MethodRef {
                func: on_bg,
                kind: LitMethodKind::Method,
            },
        );
        let k3 = push_const(&mut m, Const::String(on_nw_sym));
        let v3 = push_const(
            &mut m,
            Const::MethodRef {
                func: on_nw,
                kind: LitMethodKind::Method,
            },
        );
        let cnt = push_const(&mut m, Const::Int32(3));
        push_const(
            &mut m,
            Const::ArrayLiteral(vec![k1, v1, k2, v2, k3, v3, cnt]),
        )
    };

    let main_fn = mk_fn(&mut m, "func_main_0", FunctionKind::Function);
    {
        let b = entry_of(&m, main_fn);
        let super_cls = emit(
            &mut m,
            b,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::External,
            },
        );
        let cls_val = emit(
            &mut m,
            b,
            Op::DefineClass(Box::new(DefineClassData {
                ctor,
                heritage: Some(super_cls),
                members: members_cid,
                member_attrs: vec![
                    MemberAttrs {
                        is_static: false,
                        kind: FunctionKind::Function,
                    },
                    MemberAttrs {
                        is_static: false,
                        kind: FunctionKind::Function,
                    },
                    MemberAttrs {
                        is_static: false,
                        kind: FunctionKind::Function,
                    },
                ],
                count: 0,
            })),
        );
        emit_void(
            &mut m,
            b,
            Op::StoreModuleVar {
                index: 0,
                value: cls_val,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }

    let cfg = erek_model_ohos::ohos_preset();
    let report = crate::taint_ohos_e2e::ohos_run_taint(&m, &cfg);
    assert!(
        report.hits.iter().any(|h| h.call == hilog_call_iid),
        "steady-state EntryModel loop must propagate `onNewWant` -> `this.pendingWant` -> `onForeground` hilog sink: {:?}",
        report.hits
    );
}

/// `L6`: `erek_taint::Endpoint::parse` & `Endpoint::is_valid_flow_source`
/// public crate-root API contract.
#[test]
fn endpoint_parse_reexported_api_contract() {
    let base = erek_taint::Endpoint::parse("base").expect("base");
    let ret = erek_taint::Endpoint::parse("return").expect("return");
    let p2 = erek_taint::Endpoint::parse("param:2").expect("param:2");
    let var1 = erek_taint::Endpoint::parse("any_param_from:1").expect("any_param_from:1");

    assert_eq!(base, Endpoint::Base);
    assert_eq!(ret, Endpoint::Return);
    assert_eq!(p2, Endpoint::Param(2));
    assert_eq!(var1, Endpoint::AnyParamFrom(1));

    assert!(base.is_valid_flow_source());
    assert!(p2.is_valid_flow_source());
    assert!(var1.is_valid_flow_source());
    assert!(!ret.is_valid_flow_source());
    assert!(erek_taint::Endpoint::parse("invalid").is_err());
    assert!(erek_taint::Endpoint::parse("param:99999").is_err());
}

/// `D6`: Direct unit check that `TaintProblem` `*_flow` wrappers and `*_flow_out`
/// zero-copy `FlowSink` produce 100% identical fact sets across normal, call,
/// return, call-to-return, and uncaught-exit edges.
#[test]
fn d6_flow_sink_zero_copy_matches_vec_flow_wrappers_bit_for_bit() {
    use erek_analysis::dataflow::ifds::{FactId, FlowSink, IfdsProblem};

    let mut m = mk_module();
    let callee = add_func_named(&mut m, "calleeThrow");
    m.func_mut(callee).unwrap().modifiers = Modifiers::STATIC;
    let throw_iid;
    {
        let b = entry_of(&m, callee);
        add_param(&mut m, callee, 0);
        add_param(&mut m, callee, 1);
        add_param(&mut m, callee, 2);
        let p = add_param(&mut m, callee, 3);
        throw_iid = emit_void(&mut m, b, Op::Throw { value: p });
    }

    let main_fn = add_func_named(&mut m, "func_main_0");
    let b = entry_of(&m, main_fn);
    add_param(&mut m, main_fn, 0);
    let s = add_param(&mut m, main_fn, 1);
    let mov_s = emit(&mut m, b, Op::Mov { src: s });
    let cref = load_method_ref(&mut m, b, callee);
    let call_res = emit(
        &mut m,
        b,
        Op::Call {
            callee: cref,
            this: None,
            args: vec![mov_s],
            kind: CallKind::Direct,
        },
    );
    let ret_iid = emit_void(
        &mut m,
        b,
        Op::Return {
            value: Some(call_res),
        },
    );

    let cg = CallGraph::build(&m);
    let oracle = Oracle::Rung0(Rung0AliasOracle::new(&m));
    let reg = SummaryRegistry::with_builtins();
    let cfg = std_config_at(0);
    let problem = erek_taint::TaintProblem::new(&m, &cg, oracle, &reg, &cfg);

    let erek_ir::ValueDef::Inst(mov_iid) = m.value(mov_s).unwrap().def else {
        panic!("mov");
    };
    let erek_ir::ValueDef::Inst(call_iid) = m.value(call_res).unwrap().def else {
        panic!("call");
    };

    let expand_sink = |src: &Fact, sink: &mut FlowSink<Fact>| -> Vec<Fact> {
        let mut v = Vec::new();
        if sink.has_pass_through() && !matches!(src, Fact::Zero) {
            v.push(src.clone());
        }
        v.append(sink.facts_mut());
        v
    };

    let src_fact = Fact::of(erek_taint::TaintFact::local(s));
    let mut v1 = Vec::new();
    let mut s1 = FlowSink::new();
    problem.normal_flow(&m, mov_iid, call_iid, &src_fact, &mut v1);
    problem.normal_flow_out(&m, mov_iid, call_iid, FactId(1), &src_fact, &mut s1);
    assert!(
        s1.has_pass_through(),
        "live local `s` uses zero-copy pass_through"
    );
    assert_eq!(v1, expand_sink(&src_fact, &mut s1));

    let mov_fact = Fact::of(erek_taint::TaintFact::local(mov_s));
    let mut vc = Vec::new();
    let mut sc = FlowSink::new();
    problem.call_flow(&m, call_iid, callee, &mov_fact, &mut vc);
    problem.call_flow_out(&m, call_iid, callee, FactId(2), &mov_fact, &mut sc);
    assert_eq!(vc, expand_sink(&mov_fact, &mut sc));

    let mut vctr = Vec::new();
    let mut sctr = FlowSink::new();
    problem.call_to_return_flow(&m, call_iid, ret_iid, &src_fact, &mut vctr);
    problem.call_to_return_flow_out(&m, call_iid, ret_iid, FactId(1), &src_fact, &mut sctr);
    assert_eq!(vctr, expand_sink(&src_fact, &mut sctr));

    let callee_p = m.func(callee).unwrap().params[3];
    let throw_fact = Fact::of(erek_taint::TaintFact::local(callee_p));
    let mut vu = Vec::new();
    let mut su = FlowSink::new();
    problem.call_uncaught_exit_flow(&m, call_iid, callee, throw_iid, &throw_fact, &mut vu);
    problem.call_uncaught_exit_flow_out(
        &m,
        call_iid,
        callee,
        throw_iid,
        FactId(3),
        &throw_fact,
        &mut su,
    );
    assert_eq!(vu, expand_sink(&throw_fact, &mut su));
}
