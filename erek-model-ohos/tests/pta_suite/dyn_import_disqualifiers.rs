//! Dynamic import escape, user throw, and namespace mutation carrier disqualifiers.

use super::dyn_import_const_carriers::*;
use super::*;
use erek_ir::op::{DefineClassData, MemberAttrs, ModuleVarKind};
use erek_ir::{ClassData, EsModule, ExportDecl, FunctionKind, ModuleRequest};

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

        let links = ohos_links(&m);
        let arkui = build_ohos_reactive_index(&m, &links);
        assert_eq!(
            arkui.resolve_const_string_sym(&m, read_in_target),
            None,
            "untracked dynamic import hazard must soundly disqualify Target.KEY"
        );
    }
}
