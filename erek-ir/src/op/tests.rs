//! Unit tests for [`crate::op`] single-point visitors, arity contracts, and
//! opcode predicates.

use super::*;

// ── Single-point operand & entity visitors ───────────────────────────────

/// The two single-point operand accessors must agree (drift guard
/// behind the verifier's arity check).
#[test]
fn operands_and_operands_mut_agree() {
    let v = || ValueId::new(1);
    let s = Sym::new(0);
    let mut ops = vec![
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: v(),
            rhs: v(),
        },
        Op::UnaryOp {
            op: UnOp::Minus,
            operand: v(),
        },
        Op::Mov { src: v() },
        Op::LoadConst(ConstId::new(0)),
        Op::AllocObject {
            shape: ConstId::new(0),
        },
        Op::LoadProp {
            object: v(),
            name: s,
        },
        Op::StorePropIdx {
            object: v(),
            index: v(),
            value: v(),
        },
        Op::DeleteProp {
            object: v(),
            key: v(),
        },
        Op::LoadPropIdx {
            object: v(),
            index: v(),
        },
        Op::LoadPropDyn {
            object: v(),
            key: v(),
        },
        Op::TestProp {
            object: v(),
            key: PropKey::Dynamic(v()),
        },
        Op::Call {
            callee: v(),
            this: Some(v()),
            args: vec![v(), v()],
            kind: CallKind::Direct,
        },
        Op::DefineFunc {
            body: FuncId::new(0),
            env: EnvBase::Current,
            captures: vec![(s, v())],
            length: 2,
        },
        Op::Phi { entries: vec![] },
        Op::Branch {
            dest: BlockId::new(0),
        },
        Op::Return { value: Some(v()) },
        Op::Unreachable,
        // ── Full ISA coverage ops ──
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 3,
            kind: LexEnvKind::Plain,
        },
        Op::NewLexEnvWithName {
            parent: EnvBase::Value(v()),
            num_vars: 3,
            scope_names: ConstId::new(0),
        },
        Op::GetEnv {
            env: EnvBase::Value(v()),
            level: 1,
        },
        Op::RequireModule { specifier: v() },
        Op::Switch(Box::new(SwitchData {
            discriminant: v(),
            cases: vec![(ConstId::new(0), BlockId::new(1))],
            default_dest: BlockId::new(2),
        })),
        Op::PopLexEnv,
        Op::SetObjectWithProto {
            proto: v(),
            obj: v(),
        },
        Op::ArraySpread {
            dst: v(),
            index: v(),
            src: v(),
        },
        Op::CreateObjectWithExcludedKeys {
            obj: v(),
            keys: vec![v(), v()],
        },
        Op::DefineGetterSetterByValue {
            obj: v(),
            key: v(),
            getter: v(),
            setter: v(),
            set_name: v(),
        },
        Op::GetTemplateObject { literal: v() },
        Op::CreateIterResultObj {
            value: v(),
            done: v(),
        },
        Op::GetAsyncIterator { obj: v() },
        Op::CopyRestArgs { start_index: 1 },
        Op::GetUnmappedArgs,
        Op::LoadNewTarget,
        Op::LoadGlobalObject,
        Op::LoadFunction,
        Op::AsyncFunctionEnter,
        Op::AwaitUncaught {
            funcobj: v(),
            value: v(),
        },
        Op::ThrowUndefinedIfHoleWithName {
            name: s,
            value: v(),
        },
        Op::ThrowNotExists,
        Op::ThrowPatternNonCoercible,
        Op::ThrowDeleteSuperProperty,
        Op::Debugger,
        Op::DefineMethod {
            object: v(),
            name: s,
            func: v(),
            length: 1,
        },
        Op::DefineClass(Box::new(DefineClassData {
            ctor: FuncId::new(0),
            heritage: Some(v()),
            members: ConstId::new(0),
            member_attrs: Vec::new(),
            count: 2,
        })),
        Op::DefineSendableClass(Box::new(DefineClassData {
            ctor: FuncId::new(0),
            heritage: Some(v()),
            members: ConstId::new(0),
            member_attrs: Vec::new(),
            count: 2,
        })),
        Op::CreatePrivateNames {
            count: 2,
            names: ConstId::new(0),
        },
    ];
    for op in &mut ops {
        assert_eq!(op.operands().len(), op.operands_mut().len(), "{op:?}");
        if let Arity::Exact(n) = op.arity() {
            assert_eq!(op.operands().len(), n, "{op:?}");
        }
    }
}

/// All 97 variants' operand accessors (`operands`, `for_each_operand`,
/// `has_operand`, `operands_mut`), entity visitors, and fixed `arity()` agree
/// in exact order on distinct `ValueId`s.
#[test]
fn all_97_variants_operand_visitors_agree_in_order() {
    use crate::function::EdgeKind;

    assert!(
        std::mem::size_of::<Op>() <= 40,
        "Op size {} exceeded 40B",
        std::mem::size_of::<Op>()
    );

    let mut next_id = 1u32;
    let mut v = || {
        let id = ValueId::new(next_id);
        next_id += 1;
        id
    };
    let s = Sym::new(0);
    let c = ConstId::new(0);
    let f = FuncId::new(0);
    let b = BlockId::new(0);
    let edge = |idx| Edge {
        from: BlockId::new(idx),
        kind: EdgeKind::Normal,
    };

    let mut ops = vec![
        // Compute (5)
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: v(),
            rhs: v(),
        },
        Op::UnaryOp {
            op: UnOp::Minus,
            operand: v(),
        },
        Op::Compare {
            op: CmpOp::Eq,
            lhs: v(),
            rhs: v(),
        },
        Op::Mov { src: v() },
        Op::LoadConst(c),
        // Objects / arrays (23)
        Op::AllocObject { shape: c },
        Op::AllocArray { shape: Some(c) },
        Op::AllocRegExp {
            pattern: s,
            flags: 0,
        },
        Op::AllocClosure { func: v() },
        Op::LoadProp {
            object: v(),
            name: s,
        },
        Op::StoreProp {
            object: v(),
            name: s,
            value: v(),
        },
        Op::LoadPropIdx {
            object: v(),
            index: v(),
        },
        Op::StorePropIdx {
            object: v(),
            index: v(),
            value: v(),
        },
        Op::LoadPropDyn {
            object: v(),
            key: v(),
        },
        Op::StorePropDyn {
            object: v(),
            key: v(),
            value: v(),
        },
        Op::StoreOwnPropName {
            object: v(),
            name: s,
            value: v(),
            kind: OwnStoreKind::OwnProp,
        },
        Op::StoreOwnPropDyn {
            object: v(),
            key: v(),
            value: v(),
            kind: OwnStoreKind::OwnProp,
        },
        Op::StoreOwnPropIdx {
            object: v(),
            index: v(),
            value: v(),
            kind: OwnStoreKind::OwnProp,
        },
        Op::DefineMethod {
            object: v(),
            name: s,
            func: v(),
            length: 1,
        },
        Op::DeleteProp {
            object: v(),
            key: v(),
        },
        Op::TestProp {
            object: v(),
            key: PropKey::Name(s),
        },
        Op::TestProp {
            object: v(),
            key: PropKey::Index(v()),
        },
        Op::TestProp {
            object: v(),
            key: PropKey::Dynamic(v()),
        },
        Op::CopyDataProps { dst: v(), src: v() },
        Op::SetObjectWithProto {
            proto: v(),
            obj: v(),
        },
        Op::ArraySpread {
            dst: v(),
            index: v(),
            src: v(),
        },
        Op::CreateObjectWithExcludedKeys {
            obj: v(),
            keys: vec![v(), v()],
        },
        Op::DefineGetterSetterByValue {
            obj: v(),
            key: v(),
            getter: v(),
            setter: v(),
            set_name: v(),
        },
        Op::GetTemplateObject { literal: v() },
        Op::CreateIterResultObj {
            value: v(),
            done: v(),
        },
        // Iteration (7)
        Op::GetIterator { obj: v() },
        Op::GetAsyncIterator { obj: v() },
        Op::IteratorNext { iterator: v() },
        Op::IteratorReturn { iterator: v() },
        Op::IteratorThrow { iterator: v() },
        Op::GetPropIterator { obj: v() },
        Op::NextPropName { iterator: v() },
        // Lexical / global / module (15)
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 2,
            kind: LexEnvKind::Plain,
        },
        Op::NewLexEnv {
            parent: EnvBase::Value(v()),
            num_vars: 2,
            kind: LexEnvKind::Plain,
        },
        Op::NewLexEnvWithName {
            parent: EnvBase::Current,
            num_vars: 2,
            scope_names: c,
        },
        Op::NewLexEnvWithName {
            parent: EnvBase::Value(v()),
            num_vars: 2,
            scope_names: c,
        },
        Op::PopLexEnv,
        Op::GetEnv {
            env: EnvBase::Current,
            level: 1,
        },
        Op::GetEnv {
            env: EnvBase::Value(v()),
            level: 1,
        },
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 1,
            kind: LexEnvKind::Plain,
        },
        Op::GetLexVar {
            env: EnvBase::Value(v()),
            level: 0,
            slot: 1,
            kind: LexEnvKind::Plain,
        },
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 1,
            value: v(),
            kind: LexEnvKind::Plain,
        },
        Op::PutLexVar {
            env: EnvBase::Value(v()),
            level: 0,
            slot: 1,
            value: v(),
            kind: LexEnvKind::Plain,
        },
        Op::TryGetGlobal {
            name: s,
            default: None,
        },
        Op::TryGetGlobal {
            name: s,
            default: Some(v()),
        },
        Op::StoreGlobal {
            name: s,
            value: v(),
        },
        Op::StoreGlobalRecord {
            name: s,
            value: v(),
            is_const: true,
        },
        Op::TryStoreGlobal {
            name: s,
            value: v(),
        },
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::Local,
        },
        Op::StoreModuleVar {
            index: 0,
            value: v(),
        },
        Op::GetModuleNamespace { index: 0 },
        Op::DynamicImport { specifier: v() },
        Op::RequireModule { specifier: v() },
        // Calls / definitions (4)
        Op::Call {
            callee: v(),
            this: None,
            args: vec![],
            kind: CallKind::Dynamic,
        },
        Op::Call {
            callee: v(),
            this: Some(v()),
            args: vec![v(), v()],
            kind: CallKind::Direct,
        },
        Op::DefineFunc {
            body: f,
            env: EnvBase::Current,
            captures: vec![(s, v()), (s, v())],
            length: 2,
        },
        Op::DefineFunc {
            body: f,
            env: EnvBase::Value(v()),
            captures: vec![(s, v()), (s, v())],
            length: 2,
        },
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f,
            heritage: None,
            members: c,
            member_attrs: Vec::new(),
            count: 0,
        })),
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f,
            heritage: Some(v()),
            members: c,
            member_attrs: Vec::new(),
            count: 1,
        })),
        Op::DefineSendableClass(Box::new(DefineClassData {
            ctor: f,
            heritage: Some(v()),
            members: c,
            member_attrs: Vec::new(),
            count: 1,
        })),
        // Private properties (5)
        Op::LoadPrivate {
            level: 0,
            slot: 0,
            obj: v(),
        },
        Op::StorePrivate {
            level: 0,
            slot: 0,
            obj: v(),
            value: v(),
        },
        Op::DefinePrivate {
            level: 0,
            slot: 0,
            obj: v(),
            value: v(),
        },
        Op::TestPrivate {
            level: 0,
            slot: 0,
            obj: v(),
        },
        Op::CreatePrivateNames { count: 1, names: c },
        // Exceptions (9)
        Op::Throw { value: v() },
        Op::ThrowIfSuperNotCalled {
            value: v(),
            kind: SuperCheck::NotCalled,
        },
        Op::ThrowUndefinedIfHole {
            name: v(),
            value: v(),
        },
        Op::ThrowUndefinedIfHoleWithName {
            name: s,
            value: v(),
        },
        Op::ThrowNotExists,
        Op::ThrowPatternNonCoercible,
        Op::ThrowDeleteSuperProperty,
        Op::ThrowConstAssignment { name: v() },
        Op::ThrowIfNotObject { value: v() },
        // Generator / async / concurrent (14)
        Op::CreateGenerator { func: v() },
        Op::CreateAsyncGenerator { func: v() },
        Op::SetGeneratorState {
            genobj: v(),
            state: 1,
        },
        Op::SuspendGenerator {
            genobj: v(),
            value: v(),
        },
        Op::ResumeGenerator { genobj: v() },
        Op::GetResumeMode { genobj: v() },
        Op::Await { value: v() },
        Op::AwaitUncaught {
            funcobj: v(),
            value: v(),
        },
        Op::AsyncFunctionEnter,
        Op::AsyncResolve {
            funcobj: v(),
            value: v(),
        },
        Op::AsyncReject {
            funcobj: v(),
            value: v(),
        },
        Op::AsyncGeneratorResolve {
            genobj: v(),
            value: v(),
            done: v(),
        },
        Op::AsyncGeneratorReject {
            genobj: v(),
            value: v(),
        },
        Op::NotifyConcurrentResult { value: v() },
        // Frame / special value loaders (6)
        Op::LoadSymbol,
        Op::LoadNewTarget,
        Op::LoadGlobalObject,
        Op::LoadFunction,
        Op::GetUnmappedArgs,
        Op::CopyRestArgs { start_index: 1 },
        // Super (2)
        Op::LoadSuper {
            key: SuperKey::Name(s),
            this_value: v(),
        },
        Op::LoadSuper {
            key: SuperKey::Dynamic(v()),
            this_value: v(),
        },
        Op::StoreSuper {
            key: SuperKey::Name(s),
            this_value: v(),
            value: v(),
        },
        Op::StoreSuper {
            key: SuperKey::Dynamic(v()),
            this_value: v(),
            value: v(),
        },
        // Control (6)
        Op::Branch { dest: b },
        Op::CondBranch {
            cond: v(),
            true_dest: b,
            false_dest: BlockId::new(1),
        },
        Op::Switch(Box::new(SwitchData {
            discriminant: v(),
            cases: vec![(c, b), (ConstId::new(1), BlockId::new(2))],
            default_dest: BlockId::new(3),
        })),
        Op::Return { value: None },
        Op::Return { value: Some(v()) },
        Op::Phi {
            entries: vec![(edge(0), v()), (edge(1), v())],
        },
        Op::Unreachable,
        // Debug (1)
        Op::Debugger,
    ];

    let absent = ValueId::new(u32::MAX);
    let mut distinct_discriminants = std::collections::HashSet::new();
    for op in &mut ops {
        distinct_discriminants.insert(std::mem::discriminant(op));
        let vec_ops = op.operands();
        let mut visited = Vec::new();
        op.for_each_operand(|val| visited.push(val));
        assert_eq!(visited, vec_ops, "for_each_operand order mismatch: {op:?}");

        let mut_ops: Vec<ValueId> = op.operands_mut().into_iter().map(|r| *r).collect();
        assert_eq!(mut_ops, vec_ops, "operands_mut order mismatch: {op:?}");

        for &operand in &vec_ops {
            assert!(
                op.has_operand(operand),
                "missing operand {operand} in {op:?}"
            );
        }
        assert!(!op.has_operand(absent), "unexpected absent match in {op:?}");

        if let Arity::Exact(n) = op.arity() {
            assert_eq!(vec_ops.len(), n, "arity mismatch: {op:?}");
        }

        // Terminator jump-target visitor parity (`Phi` must NOT yield block targets).
        let mut t_imm = Vec::new();
        let mut t_mut = Vec::new();
        op.for_each_block_target(|id| t_imm.push(id));
        op.for_each_block_target_mut(|id| t_mut.push(*id));
        assert_eq!(t_imm, t_mut, "block_target visitor mismatch: {op:?}");
        if op.is_phi() {
            assert!(t_imm.is_empty(), "Phi must not emit block targets: {op:?}");
        }

        // Entity visitor & mut-visitor parity across all 97 variants.
        let mut b_imm = Vec::new();
        let mut b_mut = Vec::new();
        op.for_each_block_id(|id| b_imm.push(id));
        op.for_each_block_id_mut(|id| {
            b_mut.push(*id);
            *id = BlockId::new(id.0 + 10);
        });
        assert_eq!(b_imm, b_mut, "block_id visitor mismatch: {op:?}");
        let mut b_after = Vec::new();
        op.for_each_block_id(|id| b_after.push(id));
        assert_eq!(
            b_after,
            b_imm
                .iter()
                .map(|id| BlockId::new(id.0 + 10))
                .collect::<Vec<_>>()
        );

        let mut c_imm = Vec::new();
        let mut c_mut = Vec::new();
        op.for_each_const_id(|id| c_imm.push(id));
        op.for_each_const_id_mut(|id| {
            c_mut.push(*id);
            *id = ConstId::new(id.0 + 10);
        });
        assert_eq!(c_imm, c_mut, "const_id visitor mismatch: {op:?}");

        let mut f_imm = Vec::new();
        let mut f_mut = Vec::new();
        op.for_each_func_id(|id| f_imm.push(id));
        op.for_each_func_id_mut(|id| {
            f_mut.push(*id);
            *id = FuncId::new(id.0 + 10);
        });
        assert_eq!(f_imm, f_mut, "func_id visitor mismatch: {op:?}");

        let mut s_imm = Vec::new();
        let mut s_mut = Vec::new();
        op.for_each_sym(|id| s_imm.push(id));
        op.for_each_sym_mut(|id| {
            s_mut.push(*id);
            *id = Sym::new(id.0 + 10);
        });
        assert_eq!(s_imm, s_mut, "sym visitor mismatch: {op:?}");

        let mut cls_imm = Vec::new();
        let mut cls_mut = Vec::new();
        op.for_each_class_id(|id| cls_imm.push(id));
        op.for_each_class_id_mut(|id| {
            cls_mut.push(*id);
            *id = ClassId::new(id.0 + 10);
        });
        assert_eq!(cls_imm, cls_mut, "class_id visitor mismatch: {op:?}");
    }
    assert_eq!(
        distinct_discriminants.len(),
        97,
        "test must cover all 97 Op variants"
    );
}

#[test]
fn env_base_first_operand_order_and_switch_predicates() {
    assert_eq!(EnvBase::default(), EnvBase::Current);
    assert_eq!(EnvBase::Current.as_value(), None);
    let env_val = ValueId::new(10);
    let val_a = ValueId::new(20);
    let val_b = ValueId::new(30);
    assert_eq!(EnvBase::Value(env_val).as_value(), Some(env_val));

    let mut visited_env = Vec::new();
    EnvBase::Current.for_each_operand(|v| visited_env.push(v));
    assert!(visited_env.is_empty());
    EnvBase::Value(env_val).for_each_operand(|v| visited_env.push(v));
    assert_eq!(visited_env, vec![env_val]);

    // `EnvBase::Value(env_val)` MUST be visited FIRST before `PutLexVar.value` and `DefineFunc.captures`!
    let mut put = Op::PutLexVar {
        env: EnvBase::Value(env_val),
        level: 2,
        slot: 3,
        value: val_a,
        kind: LexEnvKind::Plain,
    };
    assert_eq!(put.arity(), Arity::Variadic);
    assert_eq!(put.operands(), vec![env_val, val_a]);
    put.for_each_operand_mut(|v| *v = ValueId::new(v.raw() + 1));
    assert_eq!(put.operands(), vec![ValueId::new(11), ValueId::new(21)]);

    let def_fn = Op::DefineFunc {
        body: FuncId::new(0),
        env: EnvBase::Value(env_val),
        captures: vec![(Sym::new(0), val_a), (Sym::new(1), val_b)],
        length: 1,
    };
    assert_eq!(def_fn.arity(), Arity::Variadic);
    assert_eq!(def_fn.operands(), vec![env_val, val_a, val_b]);

    let get_env = Op::GetEnv {
        env: EnvBase::Current,
        level: 0,
    };
    assert!(get_env.has_result());
    assert!(!get_env.is_terminator());
    assert_eq!(get_env.arity(), Arity::Variadic);
    assert!(get_env.operands().is_empty());

    let req = Op::RequireModule { specifier: val_a };
    assert!(req.has_result());
    assert!(!req.is_terminator());
    assert_eq!(req.arity(), Arity::Exact(1));
    assert_eq!(req.operands(), vec![val_a]);

    let mut sw = Op::Switch(Box::new(SwitchData {
        discriminant: val_a,
        cases: vec![
            (ConstId::new(1), BlockId::new(5)),
            (ConstId::new(2), BlockId::new(6)),
        ],
        default_dest: BlockId::new(7),
    }));
    assert!(!sw.has_result());
    assert!(sw.is_terminator());
    assert_eq!(sw.arity(), Arity::Exact(1));
    assert_eq!(sw.operands(), vec![val_a]);

    let mut targets = Vec::new();
    sw.for_each_block_target(|b| targets.push(b));
    assert_eq!(
        targets,
        vec![BlockId::new(5), BlockId::new(6), BlockId::new(7)]
    );
    sw.for_each_block_target_mut(|b| *b = BlockId::new(b.raw() + 100));
    let mut after_targets = Vec::new();
    sw.for_each_block_target(|b| after_targets.push(b));
    assert_eq!(
        after_targets,
        vec![BlockId::new(105), BlockId::new(106), BlockId::new(107)]
    );
}

// ── Boolean result & module-var predicates ───────────────────────────────

#[test]
fn produces_bool_and_produces_bool_in_cover_constants_movs_and_phis() {
    use crate::function::{EdgeKind, Inst, Value};
    use crate::id::InstId;

    let mut m = Module::new();
    let c_true = m.consts.push(Const::Bool(true));
    let c_num = m.consts.push(Const::number(1.0));
    let b0 = BlockId::new(0);

    let v_bool_const = ValueId::new(0);
    m.values.push(Value {
        def: ValueDef::Inst(InstId::new(0)),
        ty: Ty::Any,
    });
    m.insts.push(Inst {
        op: Op::LoadConst(c_true),
        result: Some(v_bool_const),
        block: b0,
        loc: None,
    });

    let v_mov = ValueId::new(1);
    m.values.push(Value {
        def: ValueDef::Inst(InstId::new(1)),
        ty: Ty::Any,
    });
    m.insts.push(Inst {
        op: Op::Mov { src: v_bool_const },
        result: Some(v_mov),
        block: b0,
        loc: None,
    });

    let v_num = ValueId::new(2);
    m.values.push(Value {
        def: ValueDef::Const(c_num),
        ty: Ty::DynPrim(DynPrim::Number),
    });

    assert!(
        Op::Compare {
            op: CmpOp::Eq,
            lhs: v_num,
            rhs: v_num,
        }
        .produces_bool()
    );
    assert!(
        Op::TestProp {
            object: v_num,
            key: PropKey::Name(Sym::new(0)),
        }
        .produces_bool()
    );
    assert!(
        Op::TestPrivate {
            level: 0,
            slot: 0,
            obj: v_num,
        }
        .produces_bool()
    );
    assert!(
        Op::DeleteProp {
            object: v_num,
            key: v_num,
        }
        .produces_bool()
    );
    assert!(!Op::LoadConst(c_true).produces_bool());
    assert!(Op::LoadConst(c_true).produces_bool_in(&m));
    assert!(!Op::LoadConst(c_num).produces_bool_in(&m));
    assert!(Op::Mov { src: v_mov }.produces_bool_in(&m));
    assert!(!Op::Mov { src: v_num }.produces_bool_in(&m));

    let edge = Edge {
        from: b0,
        kind: EdgeKind::Normal,
    };
    assert!(
        Op::Phi {
            entries: vec![(edge, v_bool_const), (edge, v_mov)],
        }
        .produces_bool_in(&m)
    );
    assert!(
        !Op::Phi {
            entries: vec![(edge, v_bool_const), (edge, v_num)],
        }
        .produces_bool_in(&m)
    );
}

#[test]
fn module_var_kind_local_and_lazy_predicates() {
    assert!(ModuleVarKind::Local.is_local());
    assert!(ModuleVarKind::SendableLocal.is_local());
    assert!(ModuleVarKind::SendableClass.is_local());
    assert!(!ModuleVarKind::External.is_local());
    assert!(!ModuleVarKind::SendableExternal.is_local());
    assert!(!ModuleVarKind::Lazy.is_local());
    assert!(!ModuleVarKind::LazySendable.is_local());

    assert!(ModuleVarKind::Lazy.is_lazy());
    assert!(ModuleVarKind::LazySendable.is_lazy());
    assert!(!ModuleVarKind::SendableClass.is_lazy());
}

// ── Coroutine / generator role-aware helpers (`#100`) ────────────────────

#[test]
fn resume_mode_from_code_and_code_roundtrip() {
    assert_eq!(ResumeMode::from_code(0), Some(ResumeMode::Return));
    assert_eq!(ResumeMode::from_code(1), Some(ResumeMode::Throw));
    assert_eq!(ResumeMode::from_code(2), Some(ResumeMode::Next));
    assert_eq!(ResumeMode::from_code(-1), None);
    assert_eq!(ResumeMode::from_code(3), None);
    assert_eq!(ResumeMode::from_code(i64::MIN), None);
    assert_eq!(ResumeMode::from_code(i64::MAX), None);

    for mode in [ResumeMode::Return, ResumeMode::Throw, ResumeMode::Next] {
        assert_eq!(ResumeMode::from_code(mode.code()), Some(mode));
    }
}

#[test]
fn coroutine_helpers_separate_handles_payloads_and_settlements() {
    let handle = ValueId::new(10);
    let payload = ValueId::new(20);
    let done = ValueId::new(30);
    let closure = ValueId::new(40);

    let async_res = Op::AsyncResolve {
        funcobj: handle,
        value: payload,
    };
    assert_eq!(async_res.coroutine_object(), Some(handle));
    assert_eq!(async_res.coroutine_payload(), Some(payload));
    assert_eq!(
        async_res.coroutine_transfer(),
        Some((CoroutinePayloadKind::AsyncResolve, Some(handle), payload))
    );
    assert_eq!(
        async_res.async_settlement(),
        Some(AsyncSettlement {
            kind: CoroutinePayloadKind::AsyncResolve,
            handle,
            payload,
            done: None,
            is_reject: false,
            is_generator: false,
        })
    );
    assert!(async_res.is_coroutine_resolve());
    assert!(!async_res.is_coroutine_reject());

    let async_rej = Op::AsyncReject {
        funcobj: handle,
        value: payload,
    };
    assert_eq!(async_rej.coroutine_object(), Some(handle));
    assert_eq!(async_rej.coroutine_payload(), Some(payload));
    assert_eq!(
        async_rej.coroutine_transfer(),
        Some((CoroutinePayloadKind::AsyncReject, Some(handle), payload))
    );
    assert_eq!(
        async_rej.async_settlement(),
        Some(AsyncSettlement {
            kind: CoroutinePayloadKind::AsyncReject,
            handle,
            payload,
            done: None,
            is_reject: true,
            is_generator: false,
        })
    );
    assert!(!async_rej.is_coroutine_resolve());
    assert!(async_rej.is_coroutine_reject());

    let agen_res = Op::AsyncGeneratorResolve {
        genobj: handle,
        value: payload,
        done,
    };
    assert_eq!(agen_res.coroutine_object(), Some(handle));
    assert_eq!(agen_res.coroutine_payload(), Some(payload));
    assert_ne!(agen_res.coroutine_payload(), Some(handle));
    assert_ne!(agen_res.coroutine_payload(), Some(done));
    assert_eq!(
        agen_res.coroutine_transfer(),
        Some((
            CoroutinePayloadKind::AsyncGeneratorResolve,
            Some(handle),
            payload
        ))
    );
    assert_eq!(
        agen_res.async_settlement(),
        Some(AsyncSettlement {
            kind: CoroutinePayloadKind::AsyncGeneratorResolve,
            handle,
            payload,
            done: Some(done),
            is_reject: false,
            is_generator: true,
        })
    );
    assert!(agen_res.is_coroutine_resolve());
    assert!(!agen_res.is_coroutine_reject());

    let agen_rej = Op::AsyncGeneratorReject {
        genobj: handle,
        value: payload,
    };
    assert_eq!(agen_rej.coroutine_object(), Some(handle));
    assert_eq!(agen_rej.coroutine_payload(), Some(payload));
    assert_eq!(
        agen_rej.coroutine_transfer(),
        Some((
            CoroutinePayloadKind::AsyncGeneratorReject,
            Some(handle),
            payload
        ))
    );
    assert_eq!(
        agen_rej.async_settlement(),
        Some(AsyncSettlement {
            kind: CoroutinePayloadKind::AsyncGeneratorReject,
            handle,
            payload,
            done: None,
            is_reject: true,
            is_generator: true,
        })
    );
    assert!(!agen_rej.is_coroutine_resolve());
    assert!(agen_rej.is_coroutine_reject());

    let suspend = Op::SuspendGenerator {
        genobj: handle,
        value: payload,
    };
    assert_eq!(suspend.coroutine_object(), Some(handle));
    assert_eq!(suspend.coroutine_payload(), Some(payload));
    assert_eq!(
        suspend.coroutine_transfer(),
        Some((CoroutinePayloadKind::Suspend, Some(handle), payload))
    );
    assert_eq!(suspend.async_settlement(), None);
    assert!(!suspend.is_coroutine_resolve());
    assert!(!suspend.is_coroutine_reject());

    let await_op = Op::Await { value: payload };
    assert_eq!(await_op.coroutine_object(), None);
    assert_eq!(await_op.coroutine_payload(), Some(payload));
    assert_eq!(
        await_op.coroutine_transfer(),
        Some((CoroutinePayloadKind::Await, None, payload))
    );
    assert_eq!(await_op.async_settlement(), None);

    let await_uncaught = Op::AwaitUncaught {
        funcobj: handle,
        value: payload,
    };
    assert_eq!(await_uncaught.coroutine_object(), Some(handle));
    assert_eq!(await_uncaught.coroutine_payload(), Some(payload));
    assert_eq!(
        await_uncaught.coroutine_transfer(),
        Some((CoroutinePayloadKind::Await, Some(handle), payload))
    );
    assert_eq!(await_uncaught.async_settlement(), None);

    // Handle-only generator state ops expose `coroutine_object`, never payload/settlement.
    for handle_only in [
        Op::ResumeGenerator { genobj: handle },
        Op::GetResumeMode { genobj: handle },
        Op::SetGeneratorState {
            genobj: handle,
            state: 1,
        },
    ] {
        assert_eq!(
            handle_only.coroutine_object(),
            Some(handle),
            "{handle_only:?}"
        );
        assert_eq!(handle_only.coroutine_payload(), None, "{handle_only:?}");
        assert_eq!(handle_only.coroutine_transfer(), None, "{handle_only:?}");
        assert_eq!(handle_only.async_settlement(), None, "{handle_only:?}");
        assert!(!handle_only.is_coroutine_resolve());
        assert!(!handle_only.is_coroutine_reject());
    }

    // Factory/non-coroutine ops return `None` across all coroutine accessors.
    for non_transfer in [
        Op::CreateGenerator { func: closure },
        Op::CreateAsyncGenerator { func: closure },
        Op::AsyncFunctionEnter,
        Op::NotifyConcurrentResult { value: payload },
        Op::CreateIterResultObj {
            value: payload,
            done,
        },
        Op::Throw { value: payload },
        Op::Return {
            value: Some(payload),
        },
    ] {
        assert_eq!(non_transfer.coroutine_object(), None, "{non_transfer:?}");
        assert_eq!(non_transfer.coroutine_payload(), None, "{non_transfer:?}");
        assert_eq!(non_transfer.coroutine_transfer(), None, "{non_transfer:?}");
        assert_eq!(non_transfer.async_settlement(), None, "{non_transfer:?}");
        assert!(!non_transfer.is_coroutine_resolve());
        assert!(!non_transfer.is_coroutine_reject());
    }
}
