//! Unit tests for instruction selection (`isel`): accumulator-as-cache
//! hit/miss tracking, dead-result suppression, operand materialization order,
//! `acc` invalidation across multi-bytecode expansions, `ThrowUndefinedIfHole`
//! operand order, and narrow `u8` immediate overflow / invalid `SuperSpread`
//! error diagnostics.

use std::collections::HashSet;

use erek_abc::isa::{Bytecode, Reg};
use erek_ir::{FuncId, ValueId};

use super::{
    AccContent, LowerError, RegAlloc, RegSlot, ensure_acc, home_result, materialize_operands,
    val_reg,
};

const F: FuncId = FuncId(0);

fn alloc_with(slots: &[(ValueId, u16)]) -> RegAlloc {
    RegAlloc {
        allocation: slots.iter().map(|&(v, r)| (v, RegSlot::Reg(r))).collect(),
        num_regs: 8,
        ..Default::default()
    }
}

fn used_set(values: &[ValueId]) -> HashSet<ValueId> {
    values.iter().copied().collect()
}

#[test]
fn reg_colored_operand_passes_through_without_emission() {
    let v = ValueId::new(1);
    let alloc = alloc_with(&[(v, 2)]);
    let mut codes = Vec::new();
    let r = val_reg(F, v, &alloc, &mut codes, 0).expect("reg operand must resolve");
    assert_eq!(r, Reg(2));
    assert!(codes.is_empty(), "no lda/sta expected, got {codes:?}");
}

#[test]
fn unallocated_operand_is_a_hard_error_not_silent_acc() {
    let alloc = alloc_with(&[]);
    let mut codes = Vec::new();
    let mut tracker = AccContent::Hole;
    let dangling = ValueId::new(42);
    assert!(matches!(
        val_reg(F, dangling, &alloc, &mut codes, 0),
        Err(LowerError::UnallocatedOperand { value, .. }) if value == dangling
    ));
    assert!(matches!(
        ensure_acc(&mut tracker, F, dangling, &alloc, &mut codes),
        Err(LowerError::UnallocatedOperand { value, .. }) if value == dangling
    ));
}

#[test]
fn ensure_acc_loads_the_home_on_a_miss_and_records_the_content() {
    let v = ValueId::new(1);
    let alloc = alloc_with(&[(v, 3)]);
    let mut codes = Vec::new();
    let mut tracker = AccContent::Hole;
    ensure_acc(&mut tracker, F, v, &alloc, &mut codes).expect("load must succeed");
    assert!(
        matches!(codes.as_slice(), [Bytecode::Lda(Reg(3))]),
        "a tracker miss must emit Lda(home), got {codes:?}"
    );
    assert_eq!(tracker, AccContent::Holds(v));
}

#[test]
fn ensure_acc_hit_emits_no_load() {
    let v = ValueId::new(1);
    let alloc = alloc_with(&[(v, 3)]);
    let mut codes = Vec::new();
    let mut tracker = AccContent::Holds(v);
    ensure_acc(&mut tracker, F, v, &alloc, &mut codes).expect("hit must succeed");
    assert!(codes.is_empty(), "a cache hit must not emit, got {codes:?}");
    // A DIFFERENT value is a miss even when the tracker holds something.
    let w = ValueId::new(2);
    let alloc = alloc_with(&[(v, 3), (w, 4)]);
    ensure_acc(&mut tracker, F, w, &alloc, &mut codes).expect("miss must succeed");
    assert!(
        matches!(codes.as_slice(), [Bytecode::Lda(Reg(4))]),
        "a different value must reload from its own home, got {codes:?}"
    );
    assert_eq!(tracker, AccContent::Holds(w));
}

#[test]
fn used_results_are_homed_and_tracked_dead_results_are_not() {
    let live = ValueId::new(1);
    let dead = ValueId::new(2);
    let alloc = alloc_with(&[(live, 5), (dead, 6)]);
    let used = used_set(&[live]);
    let mut codes = Vec::new();
    let mut tracker = AccContent::Hole;

    home_result(&mut tracker, Some(live), &used, F, &alloc, &mut codes)
        .expect("homing must succeed");
    assert!(
        matches!(codes.as_slice(), [Bytecode::Sta(Reg(5))]),
        "a used result must be homed with Sta, got {codes:?}"
    );
    assert_eq!(tracker, AccContent::Holds(live));

    codes.clear();
    home_result(&mut tracker, Some(dead), &used, F, &alloc, &mut codes)
        .expect("dead result must not error");
    assert!(codes.is_empty(), "a dead result gets no Sta, got {codes:?}");
    assert_eq!(
        tracker,
        AccContent::Unknown,
        "a dead result's acc content is untracked"
    );
}

#[test]
fn register_operands_read_homes_and_the_acc_operand_loads_last() {
    // obj in R7, key in R0: val_reg emits nothing (low homes), then
    // ensure_acc(key) emits the Lda. No spill slot, no Sta — the old
    // B3 spill-before-load dance is gone by construction.
    let obj = ValueId::new(1);
    let key = ValueId::new(2);
    let alloc = alloc_with(&[(obj, 7), (key, 0)]);
    let mut codes = Vec::new();
    let mut tracker = AccContent::Hole;
    let regs = materialize_operands(&mut tracker, F, &[obj], Some(key), &alloc, &mut codes)
        .expect("materialization must succeed");
    assert_eq!(regs, vec![Reg(7)]);
    assert!(
        matches!(codes.as_slice(), [Bytecode::Lda(Reg(0))]),
        "expected exactly the key's Lda(home), got {codes:?}"
    );
    assert_eq!(tracker, AccContent::Holds(key));
}

fn mk_fn_module() -> (erek_ir::Module, FuncId, erek_ir::BlockId) {
    let mut m = erek_ir::Module::new();
    let desc = m.sym.intern("Ltest;");
    let fid = FuncId::new(0);
    let mut cls = erek_ir::ClassData::new(desc, desc);
    cls.methods.push(fid);
    m.classes.push(cls);
    let fname = m.sym.intern("f");
    let bb = erek_ir::BlockId::new(0);
    m.blocks.push(erek_ir::Block::default());
    let mut f = erek_ir::FunctionData::new(
        erek_ir::ClassId::new(0),
        fname,
        erek_ir::FunctionKind::Function,
    );
    f.blocks.push(bb);
    m.functions.push(f);
    (m, fid, bb)
}

fn push_inst(
    m: &mut erek_ir::Module,
    bb: erek_ir::BlockId,
    op: erek_ir::Op,
    has_res: bool,
) -> Option<ValueId> {
    let iid = erek_ir::InstId::new(m.insts.len() as u32);
    let res = has_res.then(|| {
        let vid = ValueId::new(m.values.len() as u32);
        m.values.push(erek_ir::Value {
            def: erek_ir::ValueDef::Inst(iid),
            ty: erek_ir::Ty::Any,
        });
        vid
    });
    m.insts.push(erek_ir::Inst {
        op,
        result: res,
        block: bb,
        loc: None,
    });
    m.blocks[bb.index()].insts.push(iid);
    res
}

#[test]
fn empty_excluded_keys_and_unused_sendable_env_invalidate_acc_tracker() {
    let (mut m, fid, bb) = mk_fn_module();
    let c42 = m.consts.intern(erek_ir::Const::number(42.0));
    // `obj` is in `acc` right before `CreateObjectWithExcludedKeys { obj, keys: [] }`:
    // `Createemptyobject` clobbers `acc`, so `ensure_acc(obj)` MUST emit `Lda`!
    let obj = push_inst(&mut m, bb, erek_ir::Op::LoadConst(c42), true).unwrap();
    let copy = push_inst(
        &mut m,
        bb,
        erek_ir::Op::CreateObjectWithExcludedKeys {
            obj,
            keys: Vec::new(),
        },
        true,
    )
    .unwrap();
    // Unused `NewLexEnv(Sendable)` must invalidate `tracker` (`Holds(copy)` -> `Unknown`)
    // so `Return { value: Some(copy) }` reloads `copy` via `Lda`!
    let _unused_env = push_inst(
        &mut m,
        bb,
        erek_ir::Op::NewLexEnv {
            parent: erek_ir::EnvBase::Current,
            num_vars: 2,
            kind: erek_ir::LexEnvKind::Sendable,
        },
        true,
    );
    let _ = push_inst(&mut m, bb, erek_ir::Op::Return { value: Some(copy) }, false);

    let lowered = crate::lower::lower_function(&m, fid).expect("must lower");
    let bcs = &lowered.bytecodes;
    let create_pos = bcs
        .iter()
        .position(|bc| matches!(bc, Bytecode::Createemptyobject))
        .expect("createemptyobject");
    let copydp_pos = bcs
        .iter()
        .position(|bc| matches!(bc, Bytecode::Copydataproperties(_)))
        .expect("copydataproperties");
    assert!(
        bcs[create_pos..copydp_pos]
            .iter()
            .any(|bc| matches!(bc, Bytecode::Lda(_))),
        "Lda(obj) must be emitted between Createemptyobject and Copydataproperties: {bcs:?}"
    );
    let sendable_pos = bcs
        .iter()
        .position(|bc| matches!(bc, Bytecode::CallruntimeNewsendableenv(_)))
        .expect("newsendableenv");
    assert!(
        bcs[sendable_pos + 1..]
            .iter()
            .any(|bc| matches!(bc, Bytecode::Lda(_))),
        "unused NewLexEnv(Sendable) must invalidate acc so Return reloads copy: {bcs:?}"
    );
}

#[test]
fn throw_undefined_if_hole_orders_value_first_then_name() {
    let (mut m, fid, bb) = mk_fn_module();
    let name = ValueId::new(0);
    let value = ValueId::new(1);
    m.values.push(erek_ir::Value {
        def: erek_ir::ValueDef::Param(0),
        ty: erek_ir::Ty::Any,
    });
    m.values.push(erek_ir::Value {
        def: erek_ir::ValueDef::Param(1),
        ty: erek_ir::Ty::Any,
    });
    m.functions[0].params.extend([name, value]);
    let _ = push_inst(
        &mut m,
        bb,
        erek_ir::Op::ThrowUndefinedIfHole { name, value },
        false,
    );
    let _ = push_inst(&mut m, bb, erek_ir::Op::Return { value: None }, false);

    let sup = crate::lower::fusion::analyze(&m, &m.functions[0].blocks);
    let alloc = crate::lower::regalloc::allocate(&m, fid, &sup).unwrap();
    let RegSlot::Reg(name_r) = alloc.allocation[&name];
    let RegSlot::Reg(val_r) = alloc.allocation[&value];
    assert_ne!(name_r, val_r);

    let lowered = crate::lower::lower_function(&m, fid).unwrap();
    assert!(
        lowered
            .bytecodes
            .iter()
            .any(|bc| matches!(bc, Bytecode::ThrowUndefinedifhole(v1, v2) if v1.0 == val_r && v2.0 == name_r)),
        "isa.yaml requires throw.undefinedifhole v1(value), v2(name): {:?}",
        lowered.bytecodes
    );
}

#[test]
fn narrow_u8_immediate_overflows_and_invalid_superspread_return_errors() {
    // 1. AllocRegExp flags > 255
    {
        let (mut m, fid, bb) = mk_fn_module();
        let pat = m.sym.intern("a");
        let _ = push_inst(
            &mut m,
            bb,
            erek_ir::Op::AllocRegExp {
                pattern: pat,
                flags: 256,
            },
            true,
        );
        let _ = push_inst(&mut m, bb, erek_ir::Op::Return { value: None }, false);
        assert!(matches!(
            crate::lower::lower_function(&m, fid),
            Err(LowerError::ImmediateOutOfRange {
                op: "AllocRegExp",
                field: "flags",
                value: 256,
                ..
            })
        ));
    }
    // 2. Fused DefineFunc + AllocClosure length > 255
    {
        let (mut m, fid, bb) = mk_fn_module();
        let df = push_inst(
            &mut m,
            bb,
            erek_ir::Op::DefineFunc {
                env: erek_ir::EnvBase::Current,
                body: fid,
                captures: Vec::new(),
                length: 300,
            },
            true,
        )
        .unwrap();
        let _ = push_inst(&mut m, bb, erek_ir::Op::AllocClosure { func: df }, true);
        let _ = push_inst(&mut m, bb, erek_ir::Op::Return { value: None }, false);
        assert!(matches!(
            crate::lower::lower_function(&m, fid),
            Err(LowerError::ImmediateOutOfRange {
                op: "DefineFunc",
                field: "length",
                value: 300,
                ..
            })
        ));
    }
    // 3. DefineMethod length > 255
    {
        let (mut m, fid, bb) = mk_fn_module();
        let c0 = m.consts.intern(erek_ir::Const::Null);
        let obj = push_inst(&mut m, bb, erek_ir::Op::LoadConst(c0), true).unwrap();
        let df = push_inst(
            &mut m,
            bb,
            erek_ir::Op::DefineFunc {
                env: erek_ir::EnvBase::Current,
                body: fid,
                captures: Vec::new(),
                length: 1,
            },
            true,
        )
        .unwrap();
        let clos = push_inst(&mut m, bb, erek_ir::Op::AllocClosure { func: df }, true).unwrap();
        let mname = m.sym.intern("m");
        let _ = push_inst(
            &mut m,
            bb,
            erek_ir::Op::DefineMethod {
                object: obj,
                name: mname,
                func: clos,
                length: 256,
            },
            false,
        );
        let _ = push_inst(&mut m, bb, erek_ir::Op::Return { value: None }, false);
        assert!(matches!(
            crate::lower::lower_function(&m, fid),
            Err(LowerError::ImmediateOutOfRange {
                op: "DefineMethod",
                field: "length",
                value: 256,
                ..
            })
        ));
    }
    // 4. SuperSpread with invalid shape (empty args)
    {
        let (mut m, fid, bb) = mk_fn_module();
        let c0 = m.consts.intern(erek_ir::Const::Null);
        let callee = push_inst(&mut m, bb, erek_ir::Op::LoadConst(c0), true).unwrap();
        let _ = push_inst(
            &mut m,
            bb,
            erek_ir::Op::Call {
                callee,
                this: None,
                args: Vec::new(),
                kind: erek_ir::CallKind::SuperSpread,
            },
            true,
        );
        let _ = push_inst(&mut m, bb, erek_ir::Op::Return { value: None }, false);
        assert!(matches!(
            crate::lower::lower_function(&m, fid),
            Err(LowerError::UnsupportedInstruction { .. })
        ));
    }
}

#[test]
fn binary_and_compare_ops_materialize_lhs_in_reg_and_rhs_in_acc() {
    let (mut m, fid, bb) = mk_fn_module();
    let lhs = ValueId::new(0);
    let rhs = ValueId::new(1);
    m.values.push(erek_ir::Value {
        def: erek_ir::ValueDef::Param(0),
        ty: erek_ir::Ty::Any,
    });
    m.values.push(erek_ir::Value {
        def: erek_ir::ValueDef::Param(1),
        ty: erek_ir::Ty::Any,
    });
    m.functions[0].params.extend([lhs, rhs]);

    let diff = push_inst(
        &mut m,
        bb,
        erek_ir::Op::BinaryOp {
            op: erek_ir::BinOp::Sub,
            lhs,
            rhs,
        },
        true,
    )
    .unwrap();
    let cmp = push_inst(
        &mut m,
        bb,
        erek_ir::Op::Compare {
            op: erek_ir::CmpOp::Less,
            lhs: diff,
            rhs,
        },
        true,
    )
    .unwrap();
    let is_in = push_inst(
        &mut m,
        bb,
        erek_ir::Op::Compare {
            op: erek_ir::CmpOp::In,
            lhs,
            rhs: cmp,
        },
        true,
    )
    .unwrap();
    let _ = push_inst(
        &mut m,
        bb,
        erek_ir::Op::Return { value: Some(is_in) },
        false,
    );

    let sup = crate::lower::fusion::analyze(&m, &m.functions[0].blocks);
    let alloc = crate::lower::regalloc::allocate(&m, fid, &sup).unwrap();
    let RegSlot::Reg(lhs_r) = alloc.allocation[&lhs];
    let RegSlot::Reg(rhs_r) = alloc.allocation[&rhs];
    let RegSlot::Reg(diff_r) = alloc.allocation[&diff];
    assert_ne!(lhs_r, rhs_r);

    let lowered = crate::lower::lower_function(&m, fid).expect("must lower");
    let bcs = &lowered.bytecodes;
    // First op (`lhs - rhs`): `Lda(Reg(rhs_r))` followed by `Sub2(_, Reg(lhs_r))`.
    let sub_pos = bcs
        .iter()
        .position(|bc| matches!(bc, Bytecode::Sub2(_, r) if r.0 == lhs_r))
        .expect("Sub2 must read lhs from register operand");
    assert!(
        sub_pos > 0 && matches!(bcs[sub_pos - 1], Bytecode::Lda(r) if r.0 == rhs_r),
        "rhs must be loaded into acc right before Sub2: {bcs:?}"
    );
    // Second op (`diff < rhs`): `Less(_, Reg(diff_r))` with `rhs` reloaded into `acc`.
    assert!(
        bcs.iter()
            .any(|bc| matches!(bc, Bytecode::Less(_, r) if r.0 == diff_r)),
        "Less must read lhs (diff) from register operand: {bcs:?}"
    );
    // Third op (`lhs in cmp`): `cmp` is already in `acc` (cache hit!), `Isin(_, Reg(lhs_r))`.
    let isin_pos = bcs
        .iter()
        .position(|bc| matches!(bc, Bytecode::Isin(_, r) if r.0 == lhs_r))
        .expect("Isin must read lhs from register operand");
    assert!(
        !matches!(bcs[isin_pos - 1], Bytecode::Lda(_)),
        "rhs (cmp) already held in acc must hit cache with zero Lda: {bcs:?}"
    );
}

#[test]
fn explicit_lex_env_value_getenv_and_require_module_return_typed_errors() {
    let mk_with_param = || {
        let (mut m, fid, bb) = mk_fn_module();
        let p0 = ValueId::new(0);
        m.values.push(erek_ir::Value {
            def: erek_ir::ValueDef::Param(0),
            ty: erek_ir::Ty::Any,
        });
        m.functions[0].params.push(p0);
        (m, fid, bb, p0)
    };

    // 1. `Op::GetEnv` (both `Current` and `Value`) -> `ExplicitLexEnvValue`
    for base in [
        erek_ir::EnvBase::Current,
        erek_ir::EnvBase::Value(ValueId::new(0)),
    ] {
        let (mut m, fid, bb, _) = mk_with_param();
        let _ = push_inst(
            &mut m,
            bb,
            erek_ir::Op::GetEnv {
                env: base,
                level: 0,
            },
            true,
        );
        let _ = push_inst(&mut m, bb, erek_ir::Op::Return { value: None }, false);
        assert!(matches!(
            crate::lower::lower_function(&m, fid),
            Err(LowerError::ExplicitLexEnvValue { func }) if func == fid
        ));
    }

    // 2. `NewLexEnv`, `NewLexEnvWithName`, `GetLexVar`, `PutLexVar` with `EnvBase::Value`
    {
        let (mut m, fid, bb, env_v) = mk_with_param();
        let _ = push_inst(
            &mut m,
            bb,
            erek_ir::Op::NewLexEnv {
                parent: erek_ir::EnvBase::Value(env_v),
                num_vars: 1,
                kind: erek_ir::LexEnvKind::Plain,
            },
            true,
        );
        let _ = push_inst(&mut m, bb, erek_ir::Op::Return { value: None }, false);
        assert!(matches!(
            crate::lower::lower_function(&m, fid),
            Err(LowerError::ExplicitLexEnvValue { func }) if func == fid
        ));
    }
    {
        let (mut m, fid, bb, env_v) = mk_with_param();
        let shape = m.consts.push_array(Vec::new());
        let _ = push_inst(
            &mut m,
            bb,
            erek_ir::Op::NewLexEnvWithName {
                parent: erek_ir::EnvBase::Value(env_v),
                num_vars: 1,
                scope_names: shape,
            },
            true,
        );
        let _ = push_inst(&mut m, bb, erek_ir::Op::Return { value: None }, false);
        assert!(matches!(
            crate::lower::lower_function(&m, fid),
            Err(LowerError::ExplicitLexEnvValue { func }) if func == fid
        ));
    }
    {
        let (mut m, fid, bb, env_v) = mk_with_param();
        let _ = push_inst(
            &mut m,
            bb,
            erek_ir::Op::GetLexVar {
                env: erek_ir::EnvBase::Value(env_v),
                level: 0,
                slot: 0,
                kind: erek_ir::LexEnvKind::Plain,
            },
            true,
        );
        let _ = push_inst(&mut m, bb, erek_ir::Op::Return { value: None }, false);
        assert!(matches!(
            crate::lower::lower_function(&m, fid),
            Err(LowerError::ExplicitLexEnvValue { func }) if func == fid
        ));
    }
    {
        let (mut m, fid, bb, env_v) = mk_with_param();
        let _ = push_inst(
            &mut m,
            bb,
            erek_ir::Op::PutLexVar {
                env: erek_ir::EnvBase::Value(env_v),
                level: 0,
                slot: 0,
                value: env_v,
                kind: erek_ir::LexEnvKind::Plain,
            },
            false,
        );
        let _ = push_inst(&mut m, bb, erek_ir::Op::Return { value: None }, false);
        assert!(matches!(
            crate::lower::lower_function(&m, fid),
            Err(LowerError::ExplicitLexEnvValue { func }) if func == fid
        ));
    }

    // 3. `DefineFunc { env: EnvBase::Value(..), .. } + AllocClosure` must NOT fuse
    //    away the explicit environment error!
    {
        let (mut m, fid, bb, env_v) = mk_with_param();
        let df = push_inst(
            &mut m,
            bb,
            erek_ir::Op::DefineFunc {
                env: erek_ir::EnvBase::Value(env_v),
                body: fid,
                captures: Vec::new(),
                length: 0,
            },
            true,
        )
        .unwrap();
        let clos = push_inst(&mut m, bb, erek_ir::Op::AllocClosure { func: df }, true).unwrap();
        let _ = push_inst(&mut m, bb, erek_ir::Op::Return { value: Some(clos) }, false);
        let sup = crate::lower::fusion::analyze(&m, &m.functions[0].blocks);
        assert!(
            !sup.values.contains(&df),
            "fusion must not suppress DefineFunc carrying explicit EnvBase::Value"
        );
        assert!(matches!(
            crate::lower::lower_function(&m, fid),
            Err(LowerError::ExplicitLexEnvValue { func }) if func == fid
        ));
    }

    // 4. `Op::RequireModule` -> `LowerError::RequireModule`
    {
        let (mut m, fid, bb, spec) = mk_with_param();
        let _ = push_inst(
            &mut m,
            bb,
            erek_ir::Op::RequireModule { specifier: spec },
            true,
        );
        let _ = push_inst(&mut m, bb, erek_ir::Op::Return { value: None }, false);
        assert!(matches!(
            crate::lower::lower_function(&m, fid),
            Err(LowerError::RequireModule { func }) if func == fid
        ));
    }
}

#[test]
fn switch_lowering_empty_multi_case_and_non_scalar_error() {
    // 1. Empty `Switch` whose `default_dest` immediately follows in RPO elides fallthrough `Jmp`.
    {
        let (mut m, fid, b0) = mk_fn_module();
        let b1 = erek_ir::BlockId::new(1);
        m.blocks.push(erek_ir::Block {
            preds: vec![erek_ir::Edge {
                from: b0,
                kind: erek_ir::EdgeKind::Normal,
            }],
            insts: Vec::new(),
        });
        m.functions[0].blocks.push(b1);
        let c7 = m.consts.intern(erek_ir::Const::Int32(7));
        let disc = push_inst(&mut m, b0, erek_ir::Op::LoadConst(c7), true).unwrap();
        let _ = push_inst(
            &mut m,
            b0,
            erek_ir::Op::Switch(Box::new(erek_ir::SwitchData {
                discriminant: disc,
                cases: Vec::new(),
                default_dest: b1,
            })),
            false,
        );
        let _ = push_inst(&mut m, b1, erek_ir::Op::Return { value: Some(disc) }, false);
        assert!(erek_ir::verify_module(&m).is_ok());
        let lowered = crate::lower::lower_function(&m, fid).expect("empty switch must lower");
        assert_eq!(lowered.ic_size, 0);
        assert!(
            !lowered
                .bytecodes
                .iter()
                .any(|bc| matches!(bc, Bytecode::Jmp(_))),
            "empty Switch falling through to next RPO block must elide Jmp: {:?}",
            lowered.bytecodes
        );
    }

    // 2. Multi-case `Switch` emits one `Stricteq(ic, disc_reg) + Jnez` per case.
    {
        let (mut m, fid, b0) = mk_fn_module();
        let b1 = erek_ir::BlockId::new(1);
        let b2 = erek_ir::BlockId::new(2);
        let b_def = erek_ir::BlockId::new(3);
        for _ in 0..3 {
            m.blocks.push(erek_ir::Block {
                preds: vec![erek_ir::Edge {
                    from: b0,
                    kind: erek_ir::EdgeKind::Normal,
                }],
                insts: Vec::new(),
            });
        }
        m.functions[0].blocks.extend([b1, b2, b_def]);
        let p0 = ValueId::new(0);
        m.values.push(erek_ir::Value {
            def: erek_ir::ValueDef::Param(0),
            ty: erek_ir::Ty::Any,
        });
        m.functions[0].params.push(p0);

        let c10 = m.consts.intern(erek_ir::Const::Int32(10));
        let s_hi = m.sym.intern("hi");
        let c_hi = m.consts.intern(erek_ir::Const::String(s_hi));
        let c100 = m.consts.intern(erek_ir::Const::Int32(100));
        let c200 = m.consts.intern(erek_ir::Const::Int32(200));
        let c999 = m.consts.intern(erek_ir::Const::Int32(999));

        let _ = push_inst(
            &mut m,
            b0,
            erek_ir::Op::Switch(Box::new(erek_ir::SwitchData {
                discriminant: p0,
                cases: vec![(c10, b1), (c_hi, b2)],
                default_dest: b_def,
            })),
            false,
        );
        let v1 = push_inst(&mut m, b1, erek_ir::Op::LoadConst(c100), true).unwrap();
        let _ = push_inst(&mut m, b1, erek_ir::Op::Return { value: Some(v1) }, false);
        let v2 = push_inst(&mut m, b2, erek_ir::Op::LoadConst(c200), true).unwrap();
        let _ = push_inst(&mut m, b2, erek_ir::Op::Return { value: Some(v2) }, false);
        let vd = push_inst(&mut m, b_def, erek_ir::Op::LoadConst(c999), true).unwrap();
        let _ = push_inst(
            &mut m,
            b_def,
            erek_ir::Op::Return { value: Some(vd) },
            false,
        );

        assert!(erek_ir::verify_module(&m).is_ok());
        let lowered = crate::lower::lower_function(&m, fid).expect("multi-case switch must lower");
        assert_eq!(lowered.ic_size, 2);
        let stricteq_regs: Vec<u16> = lowered
            .bytecodes
            .iter()
            .filter_map(|bc| match bc {
                Bytecode::Stricteq(_, r) => Some(r.0),
                _ => None,
            })
            .collect();
        assert_eq!(stricteq_regs.len(), 2);
        assert_eq!(
            stricteq_regs[0], stricteq_regs[1],
            "disc_reg must stay fixed across the entire Switch comparison chain"
        );
    }

    // 3. Non-scalar case constant fails honestly with `LowerError::UnsupportedInstruction`.
    {
        let (mut m, fid, b0) = mk_fn_module();
        let b1 = erek_ir::BlockId::new(1);
        m.blocks.push(erek_ir::Block {
            preds: vec![erek_ir::Edge {
                from: b0,
                kind: erek_ir::EdgeKind::Normal,
            }],
            insts: Vec::new(),
        });
        m.functions[0].blocks.push(b1);
        let p0 = ValueId::new(0);
        m.values.push(erek_ir::Value {
            def: erek_ir::ValueDef::Param(0),
            ty: erek_ir::Ty::Any,
        });
        m.functions[0].params.push(p0);
        let bad_shape = m.consts.push_array(Vec::new());
        let _ = push_inst(
            &mut m,
            b0,
            erek_ir::Op::Switch(Box::new(erek_ir::SwitchData {
                discriminant: p0,
                cases: vec![(bad_shape, b1)],
                default_dest: b1,
            })),
            false,
        );
        let _ = push_inst(&mut m, b1, erek_ir::Op::Return { value: None }, false);
        assert!(matches!(
            crate::lower::lower_function(&m, fid),
            Err(LowerError::UnsupportedInstruction { func, .. }) if func == fid
        ));
    }
}
