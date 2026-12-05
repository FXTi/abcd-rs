//! Pure-Rust L1 tests for `erek_hbc_ir::lift`: multi-level lexical closures,
//! `CreateInnerEnvironment`, `v84` `lexicalData` & `v96` `scopeDescData`,
//! `CreateThis`/`Construct`/`SelectObject`, and `HermesBuiltin.*` intrinsics.

use erek_hbc::isa::{FunctionId, HbcBuiltin, HbcOp, HbcVersion, Reg, call_arg_reg};
use erek_hbc::{
    FunctionDebugOffsets, FunctionSpec, HbcBuilder, HbcDebugInfo, HbcFile, LexicalScopeEntry,
    ProhibitInvoke, ScopeDescEntry,
};
use erek_hbc_ir::lift::{LiftOptions, lift_hbc_with_options};
use erek_ir::{
    BinOp, CallKind, EnvBase, FuncId, FunctionKind, Module, Op, modules_structurally_eq,
    verify_module,
};

fn lift_both_and_verify(hbc: &HbcFile) -> Module {
    let par = lift_hbc_with_options(
        hbc,
        LiftOptions {
            parallel: true,
            ..Default::default()
        },
    )
    .expect("parallel lift");
    let rep_par = verify_module(&par);
    assert!(
        rep_par.is_ok(),
        "parallel verify failed: {:?}",
        rep_par.errors
    );

    let seq = lift_hbc_with_options(
        hbc,
        LiftOptions {
            parallel: false,
            ..Default::default()
        },
    )
    .expect("sequential lift");
    let rep_seq = verify_module(&seq);
    assert!(
        rep_seq.is_ok(),
        "sequential verify failed: {:?}",
        rep_seq.errors
    );

    modules_structurally_eq(&par, &seq).expect("N20 parallel vs sequential structural equality");
    par
}

#[test]
fn multi_level_closures_inner_env_and_debug_scopes_lift_accurately() {
    let mut b = HbcBuilder::new(HbcVersion::V96);
    let g_name = b.add_identifier("global");
    let outer_name = b.add_identifier("outer");
    let mid_name = b.add_identifier("middle");
    let inner_name = b.add_identifier("inner");
    let src_sid = b.add_string("function inner() { return a + b; }");

    b.add_function(FunctionSpec::new(
        g_name,
        1,
        8,
        vec![
            HbcOp::LoadConstUndefined { dst: Reg(0) },
            HbcOp::CreateClosure {
                dst: Reg(1),
                env: Reg(0),
                func_id: FunctionId(1),
            },
            HbcOp::Ret { value: Reg(1) },
        ],
    ));

    let mut outer_spec = FunctionSpec::new(
        outer_name,
        2,
        10,
        vec![
            HbcOp::CreateEnvironment { dst: Reg(0) },
            HbcOp::LoadParam {
                dst: Reg(1),
                param_idx: 1,
            },
            HbcOp::StoreToEnvironment {
                env: Reg(0),
                slot: 0,
                value: Reg(1),
            },
            HbcOp::CreateInnerEnvironment {
                dst: Reg(2),
                parent: Reg(0),
                size: 1,
            },
            HbcOp::StoreNPToEnvironment {
                env: Reg(2),
                slot: 0,
                value: Reg(1),
            },
            HbcOp::CreateClosure {
                dst: Reg(3),
                env: Reg(2),
                func_id: FunctionId(2),
            },
            HbcOp::Ret { value: Reg(3) },
        ],
    );
    outer_spec.environment_size = 1;
    outer_spec.debug_offsets = Some(FunctionDebugOffsets {
        source_locations: None,
        lexical_or_scope_data: Some(0),
        textified_callees: None,
    });
    b.add_function(outer_spec);

    let mut mid_spec = FunctionSpec::new(
        mid_name,
        1,
        8,
        vec![
            HbcOp::CreateEnvironment { dst: Reg(0) },
            HbcOp::GetEnvironment {
                dst: Reg(1),
                depth: 0,
            },
            HbcOp::LoadFromEnvironment {
                dst: Reg(2),
                env: Reg(1),
                slot: 0,
            },
            HbcOp::StoreToEnvironment {
                env: Reg(0),
                slot: 0,
                value: Reg(2),
            },
            HbcOp::CreateClosure {
                dst: Reg(3),
                env: Reg(0),
                func_id: FunctionId(3),
            },
            HbcOp::Ret { value: Reg(3) },
        ],
    );
    mid_spec.environment_size = 1;
    b.add_function(mid_spec);

    let inner_fid = b.add_function(FunctionSpec::new(
        inner_name,
        1,
        10,
        vec![
            HbcOp::GetEnvironment {
                dst: Reg(0),
                depth: 0,
            },
            HbcOp::GetEnvironment {
                dst: Reg(1),
                depth: 1,
            },
            HbcOp::GetEnvironment {
                dst: Reg(2),
                depth: 2,
            },
            HbcOp::LoadFromEnvironment {
                dst: Reg(3),
                env: Reg(0),
                slot: 0,
            },
            HbcOp::LoadFromEnvironment {
                dst: Reg(4),
                env: Reg(2),
                slot: 0,
            },
            HbcOp::Add {
                dst: Reg(5),
                lhs: Reg(3),
                rhs: Reg(4),
            },
            HbcOp::Ret { value: Reg(5) },
        ],
    ));
    b.add_function_source(inner_fid, src_sid);
    b.set_debug_info(HbcDebugInfo {
        filenames: Vec::new(),
        file_regions: Vec::new(),
        function_locations: Vec::new(),
        lexical_entries: Vec::new(),
        scope_descriptors: vec![ScopeDescEntry {
            offset: 0,
            parent_scope_offset: None,
            is_inner_scope: false,
            is_dynamic: false,
            raw_flags: 0,
            variable_names: vec!["capturedA".to_string()],
        }],
        textified_callees: Vec::new(),
    });

    let hbc = HbcFile::decode(&b.build().unwrap()).unwrap();
    let m = lift_both_and_verify(&hbc);

    let f0_ops: Vec<&Op> = m
        .func(FuncId::new(0))
        .unwrap()
        .blocks
        .iter()
        .flat_map(|&bb| &m.block(bb).unwrap().insts)
        .map(|&iid| &m.inst(iid).unwrap().op)
        .collect();
    assert!(f0_ops.iter().any(|op| matches!(
        op,
        Op::DefineFunc {
            env: EnvBase::Current,
            ..
        }
    )));

    let f1_ops: Vec<&Op> = m
        .func(FuncId::new(1))
        .unwrap()
        .blocks
        .iter()
        .flat_map(|&bb| &m.block(bb).unwrap().insts)
        .map(|&iid| &m.inst(iid).unwrap().op)
        .collect();
    assert!(
        f1_ops
            .iter()
            .any(|op| matches!(op, Op::NewLexEnvWithName { .. }))
    );

    assert_eq!(
        m.func(FuncId::new(3))
            .unwrap()
            .debug
            .as_ref()
            .and_then(|d| d.source_code.as_deref()),
        Some("function inner() { return a + b; }")
    );
}

#[test]
fn v84_lexical_debug_scope_names_lift_cleanly() {
    let mut b = HbcBuilder::new(HbcVersion::V84);
    let g_name = b.add_identifier("global");
    let mut spec = FunctionSpec::new(
        g_name,
        1,
        6,
        vec![
            HbcOp::CreateEnvironment { dst: Reg(0) },
            HbcOp::LoadConstUndefined { dst: Reg(1) },
            HbcOp::Ret { value: Reg(1) },
        ],
    );
    spec.environment_size = 2;
    spec.debug_offsets = Some(FunctionDebugOffsets {
        source_locations: None,
        lexical_or_scope_data: Some(0),
        textified_callees: None,
    });
    b.add_function(spec);
    b.set_debug_info(HbcDebugInfo {
        filenames: Vec::new(),
        file_regions: Vec::new(),
        function_locations: Vec::new(),
        lexical_entries: vec![LexicalScopeEntry {
            offset: 0,
            parent_function_id: None,
            variable_names: vec!["x".to_string(), "y".to_string()],
        }],
        scope_descriptors: Vec::new(),
        textified_callees: Vec::new(),
    });
    let hbc = HbcFile::decode(&b.build().unwrap()).unwrap();
    let m = lift_both_and_verify(&hbc);
    assert!(
        m.insts
            .iter()
            .any(|i| matches!(i.op, Op::NewLexEnvWithName { num_vars: 2, .. }))
    );
}

#[test]
fn create_this_construct_select_object_and_all_hermes_builtins_verify() {
    let mut b = HbcBuilder::new(HbcVersion::V96);
    let g_name = b.add_identifier("global");
    let ctor_name = b.add_identifier("Widget");
    let proto_sid = b.add_identifier("prototype");
    let excl_sid = b.add_identifier("skipMe");
    let msg_sid = b.add_string("bad");

    let frame_size = 18u32;
    let r_this = call_arg_reg(frame_size, 0).unwrap();
    let r_arg0 = call_arg_reg(frame_size, 1).unwrap();
    let r_arg1 = call_arg_reg(frame_size, 2).unwrap();
    let r_arg2 = call_arg_reg(frame_size, 3).unwrap();

    let builtin_idx = |bi: HbcBuiltin| bi.to_index(HbcVersion::V96).unwrap();

    let ops = vec![
        HbcOp::GetGlobalObject { dst: Reg(0) },
        HbcOp::DeclareGlobalVar { name_id: ctor_name },
        HbcOp::ThrowIfHasRestrictedGlobalProperty { name_id: ctor_name },
        HbcOp::TryGetById {
            dst: Reg(1),
            obj: Reg(0),
            cache_idx: 0,
            name_id: ctor_name,
        },
        HbcOp::GetById {
            dst: Reg(2),
            obj: Reg(1),
            cache_idx: 0,
            name_id: proto_sid,
        },
        HbcOp::CreateThis {
            dst: Reg(3),
            prototype: Reg(2),
            closure: Reg(1),
        },
        HbcOp::Mov {
            dst: r_this,
            src: Reg(3),
        },
        HbcOp::LoadConstInt {
            dst: r_arg0,
            value: 42,
        },
        HbcOp::Construct {
            dst: Reg(4),
            callee: Reg(1),
            argc: 2,
        },
        HbcOp::SelectObject {
            dst: Reg(4),
            this_obj: Reg(3),
            constructed: Reg(4),
        },
        HbcOp::SelectObject {
            dst: Reg(4),
            this_obj: Reg(4),
            constructed: Reg(1),
        },
        HbcOp::LoadConstZero { dst: r_arg0 },
        HbcOp::CallBuiltin {
            dst: Reg(5),
            builtin_idx: builtin_idx(HbcBuiltin::HermesBuiltinRequireFast),
            argc: 2,
        },
        HbcOp::LoadConstInt {
            dst: r_arg0,
            value: 2,
        },
        HbcOp::LoadConstInt {
            dst: r_arg1,
            value: 8,
        },
        HbcOp::CallBuiltin {
            dst: Reg(5),
            builtin_idx: builtin_idx(HbcBuiltin::HermesBuiltinExponentiationOperator),
            argc: 3,
        },
        HbcOp::NewArray {
            dst: Reg(6),
            size: 0,
        },
        HbcOp::Mov {
            dst: r_arg0,
            src: Reg(6),
        },
        HbcOp::Mov {
            dst: r_arg1,
            src: Reg(4),
        },
        HbcOp::LoadConstZero { dst: r_arg2 },
        HbcOp::CallBuiltin {
            dst: Reg(5),
            builtin_idx: builtin_idx(HbcBuiltin::HermesBuiltinArraySpread),
            argc: 4,
        },
        HbcOp::Mov {
            dst: r_arg0,
            src: Reg(1),
        },
        HbcOp::Mov {
            dst: r_arg1,
            src: Reg(6),
        },
        HbcOp::CallBuiltin {
            dst: Reg(5),
            builtin_idx: builtin_idx(HbcBuiltin::HermesBuiltinApply),
            argc: 3,
        },
        HbcOp::Mov {
            dst: r_arg0,
            src: Reg(1),
        },
        HbcOp::Mov {
            dst: r_arg1,
            src: Reg(6),
        },
        HbcOp::Mov {
            dst: r_arg2,
            src: Reg(4),
        },
        HbcOp::CallBuiltin {
            dst: Reg(5),
            builtin_idx: builtin_idx(HbcBuiltin::HermesBuiltinApply),
            argc: 4,
        },
        HbcOp::NewObject { dst: Reg(7) },
        HbcOp::LoadConstNull { dst: Reg(8) },
        HbcOp::NewObjectWithParent {
            dst: Reg(8),
            parent: Reg(8),
        },
        HbcOp::LoadConstZero { dst: Reg(9) },
        HbcOp::PutNewOwnById {
            obj: Reg(8),
            value: Reg(9),
            name_id: excl_sid,
        },
        HbcOp::Mov {
            dst: r_arg0,
            src: Reg(7),
        },
        HbcOp::Mov {
            dst: r_arg1,
            src: Reg(4),
        },
        HbcOp::Mov {
            dst: r_arg2,
            src: Reg(8),
        },
        HbcOp::CallBuiltin {
            dst: Reg(7),
            builtin_idx: builtin_idx(HbcBuiltin::HermesBuiltinCopyDataProperties),
            argc: 4,
        },
        HbcOp::NewObject { dst: Reg(8) },
        HbcOp::Mov {
            dst: r_arg0,
            src: Reg(8),
        },
        HbcOp::Mov {
            dst: r_arg1,
            src: Reg(7),
        },
        HbcOp::CallBuiltin {
            dst: Reg(8),
            builtin_idx: builtin_idx(HbcBuiltin::HermesBuiltinCopyDataProperties),
            argc: 3,
        },
        HbcOp::Mov {
            dst: r_arg0,
            src: Reg(8),
        },
        HbcOp::Mov {
            dst: r_arg1,
            src: Reg(2),
        },
        HbcOp::CallBuiltin {
            dst: Reg(8),
            builtin_idx: builtin_idx(HbcBuiltin::HermesBuiltinSilentSetPrototypeOf),
            argc: 3,
        },
        HbcOp::LoadConstInt {
            dst: r_arg0,
            value: 1,
        },
        HbcOp::CallBuiltin {
            dst: Reg(9),
            builtin_idx: builtin_idx(HbcBuiltin::HermesBuiltinCopyRestArgs),
            argc: 2,
        },
        HbcOp::LoadConstZero { dst: r_arg0 },
        HbcOp::LoadConstTrue { dst: r_arg1 },
        HbcOp::LoadConstString {
            dst: r_arg2,
            str_id: msg_sid,
        },
        HbcOp::CallBuiltin {
            dst: Reg(9),
            builtin_idx: builtin_idx(HbcBuiltin::HermesBuiltinGetTemplateObject),
            argc: 4,
        },
        HbcOp::Mov {
            dst: r_arg0,
            src: Reg(8),
        },
        HbcOp::LoadConstString {
            dst: r_arg1,
            str_id: msg_sid,
        },
        HbcOp::CallBuiltin {
            dst: Reg(9),
            builtin_idx: builtin_idx(HbcBuiltin::HermesBuiltinEnsureObject),
            argc: 3,
        },
        HbcOp::Mov {
            dst: r_arg0,
            src: Reg(8),
        },
        HbcOp::LoadConstString {
            dst: r_arg1,
            str_id: proto_sid,
        },
        HbcOp::CallBuiltin {
            dst: Reg(9),
            builtin_idx: builtin_idx(HbcBuiltin::HermesBuiltinGetMethod),
            argc: 3,
        },
        HbcOp::Mov {
            dst: r_arg0,
            src: Reg(8),
        },
        HbcOp::Mov {
            dst: r_arg1,
            src: Reg(7),
        },
        HbcOp::CallBuiltin {
            dst: Reg(9),
            builtin_idx: builtin_idx(HbcBuiltin::HermesBuiltinExportAll),
            argc: 3,
        },
        HbcOp::LoadConstInt {
            dst: r_arg0,
            value: 3,
        },
        HbcOp::LoadConstInt {
            dst: r_arg1,
            value: 4,
        },
        HbcOp::CallBuiltin {
            dst: Reg(9),
            builtin_idx: builtin_idx(HbcBuiltin::MathPow),
            argc: 3,
        },
        HbcOp::Ret { value: Reg(9) },
    ];
    b.add_function(FunctionSpec::new(g_name, 2, frame_size, ops));

    let mut ctor_spec = FunctionSpec::new(
        ctor_name,
        2,
        6,
        vec![
            HbcOp::GetNewTarget { dst: Reg(0) },
            HbcOp::Ret { value: Reg(0) },
        ],
    );
    ctor_spec.prohibit_invoke = ProhibitInvoke::ProhibitCall;
    b.add_function(ctor_spec);

    let hbc = HbcFile::decode(&b.build().unwrap()).unwrap();
    let m = lift_both_and_verify(&hbc);

    assert_eq!(
        m.func(FuncId::new(1)).unwrap().kind,
        FunctionKind::Constructor
    );
    assert!(
        m.insts
            .iter()
            .any(|i| matches!(i.op, Op::RequireModule { .. }))
    );
    assert!(
        m.insts
            .iter()
            .any(|i| matches!(i.op, Op::BinaryOp { op: BinOp::Exp, .. }))
    );
    assert!(
        m.insts
            .iter()
            .any(|i| matches!(i.op, Op::ArraySpread { .. }))
    );
    assert!(m.insts.iter().any(|i| matches!(
        i.op,
        Op::Call {
            kind: CallKind::New,
            ..
        }
    )));
    assert!(m.insts.iter().any(|i| matches!(
        i.op,
        Op::Call {
            kind: CallKind::NewSpread,
            ..
        }
    )));
    assert!(m.insts.iter().any(|i| matches!(
        i.op,
        Op::Call {
            kind: CallKind::Apply,
            ..
        }
    )));
    assert!(
        m.insts
            .iter()
            .any(|i| matches!(i.op, Op::CreateObjectWithExcludedKeys { .. }))
    );
    assert!(
        m.insts
            .iter()
            .any(|i| matches!(i.op, Op::CopyDataProps { .. }))
    );
    assert!(
        m.insts
            .iter()
            .any(|i| matches!(i.op, Op::SetObjectWithProto { .. }))
    );
    assert!(
        m.insts
            .iter()
            .any(|i| matches!(i.op, Op::CopyRestArgs { start_index: 1 }))
    );
    assert!(
        m.insts
            .iter()
            .any(|i| matches!(i.op, Op::GetTemplateObject { .. }))
    );
}

#[test]
fn remaining_calls_property_mutations_and_builtin_fallbacks_verify() {
    let mut b = HbcBuilder::new(HbcVersion::V96);
    let g_name = b.add_identifier("global");
    let helper_name = b.add_identifier("helperFn");
    let prop_x = b.add_identifier("x");
    let prop_decl = b.add_identifier("declX");
    let prop_hidden = b.add_identifier("hidden");
    let frame_size = 18u32;
    let r_this = call_arg_reg(frame_size, 0).unwrap();
    let r_arg0 = call_arg_reg(frame_size, 1).unwrap();
    let r_arg1 = call_arg_reg(frame_size, 2).unwrap();
    let r_arg2 = call_arg_reg(frame_size, 3).unwrap();
    let builtin_idx = |bi: HbcBuiltin| bi.to_index(HbcVersion::V96).unwrap();

    let ops = vec![
        HbcOp::DeclareGlobalVar { name_id: prop_decl },
        HbcOp::LoadParam {
            dst: Reg(0),
            param_idx: 1,
        },
        HbcOp::GetGlobalObject { dst: Reg(1) },
        // Declared `PutById` (`TryStoreGlobal`), undeclared `PutById` (`StoreProp`),
        // & undeclared `TryPutById` (`StoreGlobal`)
        HbcOp::PutById {
            obj: Reg(1),
            value: Reg(0),
            cache_idx: 0,
            name_id: prop_decl,
        },
        HbcOp::PutById {
            obj: Reg(1),
            value: Reg(0),
            cache_idx: 0,
            name_id: prop_x,
        },
        HbcOp::TryPutById {
            obj: Reg(1),
            value: Reg(0),
            cache_idx: 0,
            name_id: prop_x,
        },
        // Object `PutNewOwnNEById`, `PutOwnByVal` (enum & non-enum), `PutOwnGetterSetterByVal`,
        // `DelById`, `GetByVal`, `PutByVal`, `DelByVal`
        HbcOp::NewObject { dst: Reg(2) },
        HbcOp::PutNewOwnNEById {
            obj: Reg(2),
            value: Reg(0),
            name_id: prop_hidden,
        },
        HbcOp::PutOwnByVal {
            obj: Reg(2),
            value: Reg(0),
            key: Reg(0),
            is_enumerable: true,
        },
        HbcOp::PutOwnByVal {
            obj: Reg(2),
            value: Reg(0),
            key: Reg(0),
            is_enumerable: false,
        },
        HbcOp::LoadConstUndefined { dst: Reg(3) },
        HbcOp::CreateClosure {
            dst: Reg(4),
            env: Reg(3),
            func_id: FunctionId(1),
        },
        HbcOp::PutOwnGetterSetterByVal {
            obj: Reg(2),
            key: Reg(0),
            getter: Reg(4),
            setter: Reg(3),
            is_enumerable: true,
        },
        HbcOp::PutByVal {
            obj: Reg(2),
            key: Reg(0),
            value: Reg(0),
        },
        HbcOp::GetByVal {
            dst: Reg(5),
            obj: Reg(2),
            key: Reg(0),
        },
        HbcOp::DelById {
            dst: Reg(5),
            obj: Reg(2),
            name_id: prop_x,
        },
        HbcOp::DelByVal {
            dst: Reg(5),
            obj: Reg(2),
            key: Reg(0),
        },
        // `Call1`, `Call2`, `Call3`, `Call`, `CallDirect`
        HbcOp::Call1 {
            dst: Reg(5),
            callee: Reg(4),
            arg0: Reg(3),
        },
        HbcOp::Call2 {
            dst: Reg(5),
            callee: Reg(4),
            arg0: Reg(2),
            arg1: Reg(0),
        },
        HbcOp::Call3 {
            dst: Reg(5),
            callee: Reg(4),
            arg0: Reg(3),
            arg1: Reg(0),
            arg2: Reg(5),
        },
        HbcOp::Mov {
            dst: r_this,
            src: Reg(3),
        },
        HbcOp::Mov {
            dst: r_arg0,
            src: Reg(0),
        },
        HbcOp::Call {
            dst: Reg(5),
            callee: Reg(4),
            argc: 2,
        },
        HbcOp::CallDirect {
            dst: Reg(5),
            argc: 2,
            func_id: FunctionId(1),
        },
        // `GetBuiltinClosure` on `PublicMethod`, `ExportAll`, `CopyDataProperties`, `PrivateNative`
        HbcOp::GetBuiltinClosure {
            dst: Reg(6),
            builtin_idx: builtin_idx(HbcBuiltin::ObjectKeys),
        },
        HbcOp::GetBuiltinClosure {
            dst: Reg(6),
            builtin_idx: builtin_idx(HbcBuiltin::HermesBuiltinExportAll),
        },
        HbcOp::GetBuiltinClosure {
            dst: Reg(6),
            builtin_idx: builtin_idx(HbcBuiltin::HermesBuiltinCopyDataProperties),
        },
        HbcOp::GetBuiltinClosure {
            dst: Reg(6),
            builtin_idx: builtin_idx(HbcBuiltin::HermesBuiltinRequireFast),
        },
        // Dynamic `copyRestArgs`, dynamic 3-arg `copyDataProperties`, `initRegexNamedGroups`,
        // `getOriginalNativeErrorConstructor`, `generatorSetDelegated`, `throwTypeError` + `Throw`
        HbcOp::Mov {
            dst: r_arg0,
            src: Reg(0),
        },
        HbcOp::CallBuiltin {
            dst: Reg(6),
            builtin_idx: builtin_idx(HbcBuiltin::HermesBuiltinCopyRestArgs),
            argc: 2,
        },
        HbcOp::Mov {
            dst: r_arg0,
            src: Reg(2),
        },
        HbcOp::Mov {
            dst: r_arg1,
            src: Reg(5),
        },
        HbcOp::Mov {
            dst: r_arg2,
            src: Reg(0),
        },
        HbcOp::CallBuiltin {
            dst: Reg(6),
            builtin_idx: builtin_idx(HbcBuiltin::HermesBuiltinCopyDataProperties),
            argc: 4,
        },
        HbcOp::Mov {
            dst: r_arg0,
            src: Reg(2),
        },
        HbcOp::Mov {
            dst: r_arg1,
            src: Reg(2),
        },
        HbcOp::CallBuiltin {
            dst: Reg(6),
            builtin_idx: builtin_idx(HbcBuiltin::HermesBuiltinInitRegexNamedGroups),
            argc: 3,
        },
        HbcOp::LoadConstInt {
            dst: r_arg0,
            value: 6, // TypeError
        },
        HbcOp::CallBuiltin {
            dst: Reg(6),
            builtin_idx: builtin_idx(HbcBuiltin::HermesBuiltinGetOriginalNativeErrorConstructor),
            argc: 2,
        },
        HbcOp::Mov {
            dst: r_arg0,
            src: Reg(2),
        },
        HbcOp::CallBuiltin {
            dst: Reg(6),
            builtin_idx: builtin_idx(HbcBuiltin::HermesBuiltinGeneratorSetDelegated),
            argc: 2,
        },
        HbcOp::Mov {
            dst: r_arg0,
            src: Reg(0),
        },
        HbcOp::CallBuiltin {
            dst: Reg(6),
            builtin_idx: builtin_idx(HbcBuiltin::HermesBuiltinThrowTypeError),
            argc: 2,
        },
        HbcOp::Throw { value: Reg(6) },
    ];
    b.add_function(FunctionSpec::new(g_name, 2, frame_size, ops));
    b.add_function(FunctionSpec::new(
        helper_name,
        2,
        4,
        vec![
            HbcOp::LoadParam {
                dst: Reg(0),
                param_idx: 1,
            },
            HbcOp::Ret { value: Reg(0) },
        ],
    ));

    let hbc = HbcFile::decode(&b.build().unwrap()).unwrap();
    let m = lift_both_and_verify(&hbc);
    assert!(m.insts.iter().any(|i| matches!(
        i.op,
        Op::Call {
            kind: CallKind::Direct,
            ..
        }
    )));
    assert!(
        m.insts
            .iter()
            .any(|i| matches!(i.op, Op::DefineGetterSetterByValue { .. }))
    );
    assert!(
        m.insts
            .iter()
            .any(|i| matches!(i.op, Op::DeleteProp { .. }))
    );
    assert!(
        m.insts
            .iter()
            .any(|i| matches!(i.op, Op::StoreGlobal { .. }))
    );
    assert!(
        m.insts
            .iter()
            .any(|i| matches!(i.op, Op::TryStoreGlobal { .. }))
    );
}
