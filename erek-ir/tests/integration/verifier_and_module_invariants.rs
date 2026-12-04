//! Exceptional SSA dominance, call/env/own-store modifier invariants, and module verifier checks.

use erek_ir::{
    CallKind, Catch, ClassId, Const, ConstId, DefineClassData, DynPrim, EdgeKind, EnvBase, FuncId,
    LexEnvKind, LitMethodKind, Op, OwnStoreKind, Sym, TryRegion, Ty, TypedArrayTag, Value,
    ValueDef, ValueId, VerifyErrorKind, verify_func, verify_module,
};

use crate::common::{
    add_block, add_exc_param, add_func, add_param, add_try, emit, emit_void, link, mk_module,
};

#[test]
fn r2_c1_h2_post_throw_def_and_handler_join_soundness() {
    // 1. Post-throw def in protected block T cannot be used in single-pred H or join J.
    let mut m = mk_module();
    let f = add_func(&mut m);
    let entry = m.func(f).unwrap().blocks[0];
    let callee = add_param(&mut m, f, 0, Ty::Any);
    let t = add_block(&mut m, f);
    let h = add_block(&mut m, f);
    let j = add_block(&mut m, f);
    emit_void(&mut m, entry, Op::Branch { dest: t });
    link(&mut m, entry, t, EdgeKind::Normal);
    let exc = add_exc_param(&mut m, h);
    add_try(&mut m, f, vec![t], h, exc);

    let c1 = m.consts.push(Const::number(1.0));
    let pre_throw = emit(&mut m, t, Op::LoadConst(c1), Ty::DynPrim(DynPrim::Number));
    let post_throw = emit(
        &mut m,
        t,
        Op::Call {
            callee,
            this: None,
            args: vec![],
            kind: CallKind::Dynamic,
        },
        Ty::Any,
    );
    emit_void(&mut m, t, Op::Branch { dest: j });
    link(&mut m, t, j, EdgeKind::Normal);

    // `pre_throw` dominates both H and J; `post_throw` dominates NEITHER H nor J!
    let _ok_use = emit(&mut m, h, Op::Mov { src: pre_throw }, Ty::Any);
    let _bad_h = emit(&mut m, h, Op::Mov { src: post_throw }, Ty::Any);
    emit_void(&mut m, h, Op::Branch { dest: j });
    link(&mut m, h, j, EdgeKind::Normal);
    emit_void(
        &mut m,
        j,
        Op::Return {
            value: Some(post_throw),
        },
    );

    let r = verify_func(&m, f);
    let non_dom: Vec<_> = r
        .errors
        .iter()
        .filter(|e| matches!(e.kind, VerifyErrorKind::UseNotDominated { value, .. } if value == post_throw))
        .collect();
    assert_eq!(
        non_dom.len(),
        2,
        "both H and J must reject post_throw: {:?}",
        r.errors
    );
    assert!(
        !r.errors
            .iter()
            .any(|e| matches!(e.kind, VerifyErrorKind::UseNotDominated { value, .. } if value == pre_throw)),
        "pre_throw must remain valid in H: {:?}",
        r.errors
    );

    // 2. Handler subgraph diamond: def in H1 used in H_join is rejected.
    let mut m2 = mk_module();
    let f2 = add_func(&mut m2);
    let e2 = m2.func(f2).unwrap().blocks[0];
    let cond = add_param(&mut m2, f2, 0, Ty::Any);
    let h0 = add_block(&mut m2, f2);
    let h1 = add_block(&mut m2, f2);
    let h2 = add_block(&mut m2, f2);
    let hj = add_block(&mut m2, f2);
    let exc2 = add_exc_param(&mut m2, h0);
    add_try(&mut m2, f2, vec![e2], h0, exc2);
    emit_void(&mut m2, e2, Op::Return { value: None });
    emit_void(
        &mut m2,
        h0,
        Op::CondBranch {
            cond,
            true_dest: h1,
            false_dest: h2,
        },
    );
    link(&mut m2, h0, h1, EdgeKind::Normal);
    link(&mut m2, h0, h2, EdgeKind::Normal);
    let c2 = m2.consts.push(Const::number(9.0));
    let h1_val = emit(&mut m2, h1, Op::LoadConst(c2), Ty::Any);
    emit_void(&mut m2, h1, Op::Branch { dest: hj });
    emit_void(&mut m2, h2, Op::Branch { dest: hj });
    link(&mut m2, h1, hj, EdgeKind::Normal);
    link(&mut m2, h2, hj, EdgeKind::Normal);
    emit_void(
        &mut m2,
        hj,
        Op::Return {
            value: Some(h1_val),
        },
    );
    let r2 = verify_func(&m2, f2);
    assert!(
        r2.errors.iter().any(
            |e| matches!(e.kind, VerifyErrorKind::UseNotDominated { value, .. } if value == h1_val)
        ),
        "handler diamond non-dominated use must error: {:?}",
        r2.errors
    );

    // 3. ExceptionParam(h) used in post-try join J (`entry -> J` & `entry ~exc~> h -> J`) is rejected,
    // AND protected `entry` throwing def used in `h` is rejected!
    let mut m3 = mk_module();
    let f3 = add_func(&mut m3);
    let e3 = m3.func(f3).unwrap().blocks[0];
    let p3 = add_param(&mut m3, f3, 0, Ty::Any);
    let h3 = add_block(&mut m3, f3);
    let j3 = add_block(&mut m3, f3);
    let exc3 = add_exc_param(&mut m3, h3);
    add_try(&mut m3, f3, vec![e3], h3, exc3);
    let entry_throw_val = emit(
        &mut m3,
        e3,
        Op::Call {
            callee: p3,
            this: None,
            args: vec![],
            kind: CallKind::Dynamic,
        },
        Ty::Any,
    );
    emit_void(&mut m3, e3, Op::Branch { dest: j3 });
    link(&mut m3, e3, j3, EdgeKind::Normal);
    let _bad_entry_use = emit(
        &mut m3,
        h3,
        Op::Mov {
            src: entry_throw_val,
        },
        Ty::Any,
    );
    emit_void(&mut m3, h3, Op::Branch { dest: j3 });
    link(&mut m3, h3, j3, EdgeKind::Normal);
    emit_void(&mut m3, j3, Op::Return { value: Some(exc3) });
    let r3 = verify_func(&m3, f3);
    assert!(
        r3.errors
            .iter()
            .any(|e| matches!(e.kind, VerifyErrorKind::UseNotDominated { value, .. } if value == entry_throw_val)),
        "protected entry throwing def must not dominate handler: {:?}",
        r3.errors
    );
    assert!(
        r3.errors
            .iter()
            .any(|e| matches!(e.kind, VerifyErrorKind::ExceptionParamOutOfScope { value, .. } if value == exc3)),
        "ExceptionParam must not escape into post-try join: {:?}",
        r3.errors
    );
}

#[test]
fn r3_stage1_call_lex_ownstore_and_const_verifier_checks() {
    let mut m = mk_module();
    let f = add_func(&mut m);
    let b = m.func(f).unwrap().blocks[0];
    let p0 = add_param(&mut m, f, 0, Ty::Any);
    let h = add_block(&mut m, f);
    let exc = add_exc_param(&mut m, h);
    link(&mut m, b, h, EdgeKind::Exceptional);
    m.func_mut(f).unwrap().try_regions.push(TryRegion {
        protected: vec![b],
        catches: vec![Catch {
            handler: h,
            exception: exc,
            type_class: Some(ClassId::new(404)),
        }],
    });
    emit_void(&mut m, h, Op::Return { value: None });

    // InvalidCallShape for NewSpread (with `this`), SuperArrow (with `this`), ClassInit (with arg).
    let _ = emit(
        &mut m,
        b,
        Op::Call {
            callee: p0,
            this: Some(p0),
            args: vec![p0],
            kind: CallKind::NewSpread,
        },
        Ty::Any,
    );
    let _ = emit(
        &mut m,
        b,
        Op::Call {
            callee: p0,
            this: Some(p0),
            args: vec![],
            kind: CallKind::SuperArrow,
        },
        Ty::Any,
    );
    let _ = emit(
        &mut m,
        b,
        Op::Call {
            callee: p0,
            this: Some(p0),
            args: vec![p0],
            kind: CallKind::ClassInit,
        },
        Ty::Any,
    );

    // InvalidOpModifier for NewLexEnv(Patch), GetLexVar(Patch, level=1), GetLexVar(Patch, env=Value), StoreOwnPropDyn(DefineProperty), StoreOwnPropIdx(OwnPropWithNameSet).
    let _ = emit(
        &mut m,
        b,
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 1,
            kind: LexEnvKind::Patch,
        },
        Ty::Any,
    );
    let _ = emit(
        &mut m,
        b,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 1,
            slot: 0,
            kind: LexEnvKind::Patch,
        },
        Ty::Any,
    );
    let _ = emit(
        &mut m,
        b,
        Op::GetLexVar {
            env: EnvBase::Value(p0),
            level: 0,
            slot: 0,
            kind: LexEnvKind::Patch,
        },
        Ty::Any,
    );
    emit_void(
        &mut m,
        b,
        Op::StoreOwnPropDyn {
            object: p0,
            key: p0,
            value: p0,
            kind: OwnStoreKind::DefineProperty,
        },
    );
    emit_void(
        &mut m,
        b,
        Op::StoreOwnPropIdx {
            object: p0,
            index: p0,
            value: p0,
            kind: OwnStoreKind::OwnPropWithNameSet,
        },
    );
    emit_void(&mut m, b, Op::Return { value: None });

    // Const checks: EtsImplements(SymOutOfRange), MethodRef { func, kind } (FuncOutOfRange),
    // TypedArrayLiteral -> LiteralBufferRef cycle (`ConstCycle`).
    m.consts.push(Const::EtsImplements(Sym::new(555)));
    m.consts.push(Const::method_ref_with_kind(
        FuncId::new(666),
        LitMethodKind::Setter,
    ));
    let cyc_a = ConstId::new(m.consts.len() as u32);
    let cyc_b = ConstId::new(m.consts.len() as u32 + 1);
    m.consts.push(Const::TypedArrayLiteral {
        tag: TypedArrayTag::I32,
        items: vec![cyc_b],
    });
    m.consts.push(Const::LiteralBufferRef(cyc_a));

    let r = verify_module(&m);
    assert!(
        r.errors.iter().any(
            |e| matches!(e.kind, VerifyErrorKind::ClassOutOfRange(c) if c == ClassId::new(404))
        )
    );
    for want in [
        CallKind::NewSpread,
        CallKind::SuperArrow,
        CallKind::ClassInit,
    ] {
        assert!(
            r.errors.iter().any(
                |e| matches!(e.kind, VerifyErrorKind::InvalidCallShape { kind } if kind == want)
            ),
            "missing InvalidCallShape for {want:?}: {:?}",
            r.errors
        );
    }
    let mod_errs = r
        .errors
        .iter()
        .filter(|e| matches!(e.kind, VerifyErrorKind::InvalidOpModifier { .. }))
        .count();
    assert_eq!(
        mod_errs, 5,
        "expected 5 InvalidOpModifier errors, got: {:?}",
        r.errors
    );
    assert!(
        r.errors
            .iter()
            .any(|e| matches!(e.kind, VerifyErrorKind::SymOutOfRange(s) if s == Sym::new(555)))
    );
    assert!(
        r.errors.iter().any(
            |e| matches!(e.kind, VerifyErrorKind::FuncOutOfRange(id) if id == FuncId::new(666))
        )
    );
    assert!(
        r.errors
            .iter()
            .any(|e| matches!(e.kind, VerifyErrorKind::ConstCycle(c) if c == cyc_a))
    );
}

#[test]
fn r2_h5_structural_negative_checks() {
    let mut m = mk_module();
    let f = add_func(&mut m);
    let b = m.func(f).unwrap().blocks[0];
    let p0 = add_param(&mut m, f, 0, Ty::Any);

    // Dynamic call with explicit receiver (`callthis*`) is valid; Apply with `this: None`
    // and SuperSpread with `this: Some` trigger InvalidCallShape.
    let ok_dyn_this = emit(
        &mut m,
        b,
        Op::Call {
            callee: p0,
            this: Some(p0),
            args: vec![],
            kind: CallKind::Dynamic,
        },
        Ty::Any,
    );
    let bad_call = emit(
        &mut m,
        b,
        Op::Call {
            callee: p0,
            this: None,
            args: vec![ok_dyn_this],
            kind: CallKind::Apply,
        },
        Ty::Any,
    );
    let _ = emit(
        &mut m,
        b,
        Op::Call {
            callee: p0,
            this: Some(p0),
            args: vec![ok_dyn_this],
            kind: CallKind::SuperSpread,
        },
        Ty::Any,
    );
    let _ = emit(
        &mut m,
        b,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: FuncId::new(777),
            heritage: Some(bad_call),
            members: ConstId::new(888),
            member_attrs: vec![],
            count: 0,
        })),
        Ty::Any,
    );
    let _ = emit(
        &mut m,
        b,
        Op::LoadProp {
            object: p0,
            name: Sym::new(999),
        },
        Ty::Any,
    );

    // ResultPresenceMismatch + DuplicateInst: void Return given `result: Some`, listed twice.
    let ret = emit_void(&mut m, b, Op::Return { value: None });
    let extra_val = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::Inst(ret),
        ty: Ty::Any,
    });
    m.inst_mut(ret).unwrap().result = Some(extra_val);
    m.block_mut(b).unwrap().insts.push(ret);

    // ObjectLiteralArityMismatch + ConstCycle (`c_cyc0 -> c_cyc1 -> c_cyc0`).
    let c_k = m.consts.push(Const::Null);
    m.consts.push_object(vec![c_k], vec![]);
    let next_cid = ConstId::new(m.consts.len() as u32);
    let next_cid_2 = ConstId::new(m.consts.len() as u32 + 1);
    m.consts.push_array(vec![next_cid_2]);
    m.consts.push_array(vec![next_cid]);

    let r = verify_module(&m);
    assert!(!r.errors.iter().any(|e| matches!(
        e.kind,
        VerifyErrorKind::InvalidCallShape {
            kind: CallKind::Dynamic
        }
    )));
    assert!(r.errors.iter().any(|e| matches!(
        e.kind,
        VerifyErrorKind::InvalidCallShape {
            kind: CallKind::Apply
        }
    )));
    assert!(r.errors.iter().any(|e| matches!(
        e.kind,
        VerifyErrorKind::InvalidCallShape {
            kind: CallKind::SuperSpread
        }
    )));
    assert!(
        r.errors.iter().any(
            |e| matches!(e.kind, VerifyErrorKind::FuncOutOfRange(id) if id == FuncId::new(777))
        )
    );
    assert!(r.errors.iter().any(
        |e| matches!(e.kind, VerifyErrorKind::ConstOutOfRange(id) if id == ConstId::new(888))
    ));
    assert!(
        r.errors
            .iter()
            .any(|e| matches!(e.kind, VerifyErrorKind::SymOutOfRange(id) if id == Sym::new(999)))
    );
    assert!(
        r.errors
            .iter()
            .any(|e| matches!(e.kind, VerifyErrorKind::ResultPresenceMismatch { .. }))
    );
    assert!(
        r.errors
            .iter()
            .any(|e| matches!(e.kind, VerifyErrorKind::DuplicateInst(id) if id == ret))
    );
    assert!(
        r.errors
            .iter()
            .any(|e| matches!(e.kind, VerifyErrorKind::ObjectLiteralArityMismatch { .. }))
    );
    assert!(
        r.errors
            .iter()
            .any(|e| matches!(e.kind, VerifyErrorKind::ConstCycle(_)))
    );
}
