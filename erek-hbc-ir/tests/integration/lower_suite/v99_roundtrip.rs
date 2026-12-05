//! L1 roundtrip integration suite for `erek_hbc_ir::lower` (`#111`):
//! `erek_ir::Module -> lower_to_hbc_v99 -> HbcFile::decode -> lift_hbc -> verify_module`.

use std::sync::Arc;

use erek_hbc::{HbcFile, HbcVersion, disassemble_hbc};
use erek_hbc_ir::lift::lift_hbc;
use erek_hbc_ir::lower::{
    LowerError, LowerOptions, lower_to_hbc_builder_v99, lower_to_hbc_v99,
    lower_to_hbc_v99_with_options,
};
use erek_ir::verify::verify_module;
use erek_ir::{
    BinOp, Block, BlockId, CallKind, Catch, ClassData, ClassId, ClassRole, CmpOp, Const, DebugData,
    DefineClassData, Dialect, Edge, EdgeKind, EnvBase, FrameAbi, FuncId, FuncRole, FunctionData,
    FunctionKind, Inst, InstId, LexEnvKind, LitMethodKind, Loc, MemberAttrs, Modifiers, Module,
    ModuleRecord, ModuleRecordKind, ModuleVarKind, Op, OwnStoreKind, PropKey, SuperCheck, SuperKey,
    SwitchData, TryRegion, Ty, UnOp, Value, ValueDef, ValueId,
};

struct IrTestBuilder {
    m: Module,
    global_cls: ClassId,
}

impl IrTestBuilder {
    fn new() -> Self {
        let mut m = Module::new();
        let g_sym = m.sym.intern("global");
        let mut cls = ClassData::new(g_sym, g_sym);
        cls.role = ClassRole::Global;
        cls.source_file = Some(m.sym.intern("test_unit.js"));
        let global_cls = ClassId::new(m.classes.len() as u32);
        m.classes.push(cls);
        Self { m, global_cls }
    }

    fn add_func(
        &mut self,
        name: &str,
        role: FuncRole,
        kind: FunctionKind,
        explicit_params: u16,
        strict: bool,
    ) -> (FuncId, BlockId, Vec<ValueId>) {
        let sym = self.m.sym.intern(name);
        let mut fd = FunctionData::with_dialect(self.global_cls, sym, kind, Dialect::DynamicEcma);
        fd.frame_abi = FrameAbi::HERMES_DEFAULT;
        fd.role = role;
        if strict {
            fd.modifiers |= Modifiers::STRICT;
        }
        let total_params = 1 + explicit_params;
        let mut params = Vec::with_capacity(usize::from(total_params));
        for idx in 0..total_params {
            let vid = ValueId::new(self.m.values.len() as u32);
            self.m.values.push(Value {
                def: ValueDef::Param(idx),
                ty: Ty::Any,
            });
            fd.params.push(vid);
            params.push(vid);
        }
        let entry = BlockId::new(self.m.blocks.len() as u32);
        self.m.blocks.push(Block::default());
        fd.blocks.push(entry);
        let fid = FuncId::new(self.m.functions.len() as u32);
        self.m.functions.push(fd);
        self.m.classes[self.global_cls.index()].methods.push(fid);
        (fid, entry, params)
    }

    fn add_block(&mut self, fid: FuncId) -> BlockId {
        let bb = BlockId::new(self.m.blocks.len() as u32);
        self.m.blocks.push(Block::default());
        self.m.functions[fid.index()].blocks.push(bb);
        bb
    }

    fn wire(&mut self, from: BlockId, to: BlockId, kind: EdgeKind) {
        let edge = Edge { from, kind };
        let preds = &mut self.m.blocks[to.index()].preds;
        if !preds.contains(&edge) {
            preds.push(edge);
        }
    }

    fn emit_val(&mut self, bb: BlockId, op: Op, line: u32) -> ValueId {
        let iid = InstId::new(self.m.insts.len() as u32);
        let vid = ValueId::new(self.m.values.len() as u32);
        self.m.values.push(Value {
            def: ValueDef::Inst(iid),
            ty: Ty::Any,
        });
        self.m.insts.push(Inst {
            op,
            result: Some(vid),
            block: bb,
            loc: (line > 0).then_some(Loc {
                line,
                column: Some(1),
            }),
        });
        self.m.blocks[bb.index()].insts.push(iid);
        vid
    }

    fn emit_void(&mut self, bb: BlockId, op: Op, line: u32) {
        let iid = InstId::new(self.m.insts.len() as u32);
        self.m.insts.push(Inst {
            op,
            result: None,
            block: bb,
            loc: (line > 0).then_some(Loc {
                line,
                column: Some(1),
            }),
        });
        self.m.blocks[bb.index()].insts.push(iid);
    }

    fn const_val(&mut self, bb: BlockId, c: Const) -> ValueId {
        let cid = self.m.consts.intern(c);
        self.emit_val(bb, Op::LoadConst(cid), 1)
    }
}

fn assert_v99_roundtrip(module: &Module) -> HbcFile {
    let rep_in = verify_module(module);
    assert!(
        rep_in.is_ok(),
        "input IR failed verify: {:?}",
        rep_in.errors
    );

    let (bytes, stats) = lower_to_hbc_v99_with_options(module, &LowerOptions::default())
        .expect("lower_to_hbc_v99_with_options");
    assert!(stats.bytes_emitted > 0);
    assert!(stats.functions_lowered >= 1);
    assert!(stats.instructions_emitted >= 2);

    let decoded = HbcFile::decode(&bytes).expect("HbcFile::decode v99");
    assert_eq!(decoded.version, HbcVersion::V99);
    let disasm = disassemble_hbc(&decoded);
    assert!(!disasm.is_empty());

    let lifted = lift_hbc(&decoded).expect("lift_hbc on lowered v99");
    let rep_out = verify_module(&lifted);
    assert!(
        rep_out.is_ok(),
        "re-lifted v99 IR failed verify: {:?}",
        rep_out.errors
    );
    decoded
}
#[test]
fn empty_and_external_modules_lower_cleanly() {
    let empty = Module::new();
    let bytes = lower_to_hbc_v99(&empty).expect("empty module lowers to minimal global stub");
    let dec = HbcFile::decode(&bytes).expect("decode empty module hbc");
    assert_eq!(dec.version, HbcVersion::V99);
    assert_eq!(dec.functions.len(), 1);

    let mut b = IrTestBuilder::new();
    let ext_sym = b.m.sym.intern("ext_fn");
    let mut ext_fd = FunctionData::with_dialect(
        b.global_cls,
        ext_sym,
        FunctionKind::Function,
        Dialect::DynamicEcma,
    );
    ext_fd.is_external = true;
    let ext_fid = FuncId::new(b.m.functions.len() as u32);
    b.m.functions.push(ext_fd);
    b.m.classes[b.global_cls.index()].methods.push(ext_fid);
    let (gfid, gbb, _) = b.add_func(
        "global",
        FuncRole::ModuleInit,
        FunctionKind::Function,
        0,
        false,
    );
    b.m.functions[gfid.index()].debug = Some(DebugData {
        source_file: Some(b.m.sym.intern("app.js")),
        source_code: Some(Arc::from("function main() { return 1; }")),
        ..DebugData::default()
    });
    let one = b.const_val(gbb, Const::Int32(1));
    b.emit_void(gbb, Op::Return { value: Some(one) }, 2);

    let dec_dbg = assert_v99_roundtrip(&b.m);
    assert!(
        dec_dbg
            .debug_info
            .as_ref()
            .is_some_and(|d| !d.function_locations.is_empty())
    );
    assert!(dec_dbg.functions[gfid.index()].debug_offsets.is_some());
    assert_eq!(dec_dbg.function_sources.len(), 1);

    let (no_dbg_bytes, _) = lower_to_hbc_v99_with_options(
        &b.m,
        &LowerOptions {
            emit_debug_info: false,
        },
    )
    .expect("lower without debug info");
    let dec_no_dbg = HbcFile::decode(&no_dbg_bytes).expect("decode no-debug hbc");
    assert!(
        dec_no_dbg
            .debug_info
            .as_ref()
            .is_none_or(|d| d.function_locations.is_empty())
    );
    assert!(dec_no_dbg.functions[gfid.index()].debug_offsets.is_none());
}

#[test]
fn empty_non_external_function_returns_typed_error() {
    let mut b = IrTestBuilder::new();
    let sym = b.m.sym.intern("broken");
    let fd = FunctionData::with_dialect(
        b.global_cls,
        sym,
        FunctionKind::Function,
        Dialect::DynamicEcma,
    );
    b.m.functions.push(fd);
    let err = lower_to_hbc_v99(&b.m).expect_err("non-external empty function must error");
    assert!(matches!(err, LowerError::EmptyFunction(_)));
}

#[test]
fn compute_constants_and_frame_loaders_roundtrip() {
    let mut b = IrTestBuilder::new();
    let (_gfid, bb, params) = b.add_func(
        "global",
        FuncRole::ModuleInit,
        FunctionKind::Function,
        2,
        true,
    );
    let a = params[1];
    let c = params[2];

    // Exercise all 12 BinOps (including Exp, ToInt32, ToUint32).
    let zero = b.const_val(bb, Const::Int32(0));
    let mut acc = a;
    for bop in [
        BinOp::Add,
        BinOp::Sub,
        BinOp::Mul,
        BinOp::Div,
        BinOp::Mod,
        BinOp::Exp,
        BinOp::Shl,
        BinOp::Shr,
        BinOp::Ashr,
        BinOp::BitAnd,
        BinOp::BitOr,
        BinOp::BitXor,
    ] {
        acc = b.emit_val(
            bb,
            Op::BinaryOp {
                op: bop,
                lhs: acc,
                rhs: c,
            },
            3,
        );
    }
    let _to_i32 = b.emit_val(
        bb,
        Op::BinaryOp {
            op: BinOp::BitOr,
            lhs: acc,
            rhs: zero,
        },
        4,
    );
    let _to_u32 = b.emit_val(
        bb,
        Op::BinaryOp {
            op: BinOp::Shr,
            lhs: acc,
            rhs: zero,
        },
        4,
    );

    // Exercise all 14 UnOps.
    for uop in [
        UnOp::Minus,
        UnOp::BitNot,
        UnOp::LogicalNot,
        UnOp::Inc,
        UnOp::Dec,
        UnOp::TypeOf,
        UnOp::ToNumber,
        UnOp::ToNumeric,
        UnOp::ToPropertyKey,
        UnOp::Void,
        UnOp::IsTrue,
        UnOp::IsFalse,
        UnOp::JumpEqz,
        UnOp::JumpNez,
    ] {
        acc = b.emit_val(
            bb,
            Op::UnaryOp {
                op: uop,
                operand: acc,
            },
            5,
        );
    }

    // Exercise all 10 CmpOps.
    for cop in [
        CmpOp::StrictEq,
        CmpOp::StrictNotEq,
        CmpOp::Eq,
        CmpOp::NotEq,
        CmpOp::Less,
        CmpOp::LessEq,
        CmpOp::Greater,
        CmpOp::GreaterEq,
        CmpOp::In,
        CmpOp::InstanceOf,
    ] {
        let _ = b.emit_val(
            bb,
            Op::Compare {
                op: cop,
                lhs: a,
                rhs: c,
            },
            6,
        );
    }

    // Scalar + BigInt + lone-surrogate UTF-16 + nested aggregate constants.
    let lone_sym = b.m.sym.intern_raw_mutf8(&[0xED, 0xA0, 0x80, b'A']);
    let bi_sym = b.m.sym.intern("-999999999999999999999999999999");
    let _ = b.const_val(bb, Const::Undefined);
    let _ = b.const_val(bb, Const::Null);
    let _ = b.const_val(bb, Const::Hole);
    let _ = b.const_val(bb, Const::Bool(true));
    let _ = b.const_val(bb, Const::Int8(7));
    let _ = b.const_val(bb, Const::Int32((-42i32) as u32));
    let _ = b.const_val(bb, Const::float32(1.5));
    let _ = b.const_val(bb, Const::number(-0.0));
    let _ = b.const_val(bb, Const::number(f64::NAN));
    let _ = b.const_val(bb, Const::Int64(1_000_000_000_000));
    let _ = b.const_val(bb, Const::UInt64(u64::MAX));
    let _ = b.const_val(bb, Const::String(lone_sym));
    let _ = b.const_val(bb, Const::BigInt(bi_sym));

    let k_a = b.m.consts.intern(Const::String(b.m.sym.intern("a")));
    let k_proto =
        b.m.consts
            .intern(Const::String(b.m.sym.intern("__proto__")));
    let v_null = b.m.consts.intern(Const::Null);
    let v_hole = b.m.consts.intern(Const::Hole);
    let v_ten = b.m.consts.intern(Const::Int32(10));
    let inner_arr =
        b.m.consts
            .intern(Const::ArrayLiteral(vec![v_ten, v_hole, v_null]));
    let outer_obj = b.m.consts.intern(Const::ObjectLiteral {
        keys: vec![k_proto, k_a],
        values: vec![v_null, inner_arr],
    });
    let _ = b.emit_val(bb, Op::AllocObject { shape: outer_obj }, 8);
    let _ = b.emit_val(
        bb,
        Op::AllocArray {
            shape: Some(inner_arr),
        },
        9,
    );
    let _ = b.emit_val(bb, Op::AllocArray { shape: None }, 9);
    let pat = b.m.sym.intern("^(a|b)+$");
    let _ = b.emit_val(
        bb,
        Op::AllocRegExp {
            pattern: pat,
            flags: 0b0011,
        },
        10,
    );
    let done_t = b.const_val(bb, Const::Bool(false));
    let _ = b.emit_val(
        bb,
        Op::CreateIterResultObj {
            value: acc,
            done: done_t,
        },
        11,
    );

    // Frame loaders.
    let _ = b.emit_val(bb, Op::LoadSymbol, 12);
    let _ = b.emit_val(bb, Op::LoadNewTarget, 12);
    let _ = b.emit_val(bb, Op::LoadGlobalObject, 12);
    let _ = b.emit_val(bb, Op::LoadFunction, 12);
    let _ = b.emit_val(bb, Op::GetUnmappedArgs, 12);
    let rest = b.emit_val(bb, Op::CopyRestArgs { start_index: 1 }, 12);
    let mov_r = b.emit_val(bb, Op::Mov { src: rest }, 13);
    b.emit_void(bb, Op::Debugger, 13);
    b.emit_void(bb, Op::Return { value: Some(mov_r) }, 14);

    let _ = assert_v99_roundtrip(&b.m);
}
#[test]
fn closures_scopes_props_globals_modules_and_super_roundtrip() {
    let mut b = IrTestBuilder::new();
    let (gfid, gbb, gparams) = b.add_func(
        "global",
        FuncRole::ModuleInit,
        FunctionKind::Function,
        1,
        false,
    );
    let (inner_fid, ibb, _iparams) =
        b.add_func("inner", FuncRole::Normal, FunctionKind::Arrow, 1, true);
    let (cjs_fid, cbb, _cparams) = b.add_func(
        "cjs_mod",
        FuncRole::Normal,
        FunctionKind::Function,
        0,
        false,
    );

    let metro_sym = b.m.sym.intern("cjs_module_7");
    b.m.add_module_record(ModuleRecord {
        name: metro_sym,
        owner_class: None,
        entry_func: Some(cjs_fid),
        kind: ModuleRecordKind::Metro { module_id: 7 },
    });
    let c_ret = b.const_val(cbb, Const::Int32(77));
    b.emit_void(cbb, Op::Return { value: Some(c_ret) }, 1);

    // Inner closure reads both `EnvBase::Current` at levels 0 & 1 and `EnvBase::Value`.
    let e0 = b.emit_val(
        ibb,
        Op::GetEnv {
            env: EnvBase::Current,
            level: 0,
        },
        2,
    );
    let v0 = b.emit_val(
        ibb,
        Op::GetLexVar {
            env: EnvBase::Value(e0),
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
        2,
    );
    let _ = b.emit_val(
        ibb,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 1,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
        3,
    );
    b.emit_void(ibb, Op::Return { value: Some(v0) }, 3);

    // Outer `global`: stack-scoped `NewLexEnv` / `NewLexEnvWithName` / `PopLexEnv` + `DefineFunc` captures.
    let _ = b.emit_val(
        gbb,
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 2,
            kind: LexEnvKind::Plain,
        },
        4,
    );
    let forty_two = b.const_val(gbb, Const::Int32(42));
    b.emit_void(
        gbb,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            value: forty_two,
            kind: LexEnvKind::Plain,
        },
        4,
    );
    let scope_arr = b.m.consts.intern(Const::ArrayLiteral(Vec::new()));
    let _ = b.emit_val(
        gbb,
        Op::NewLexEnvWithName {
            parent: EnvBase::Current,
            num_vars: 1,
            scope_names: scope_arr,
        },
        5,
    );
    b.emit_void(gbb, Op::PopLexEnv, 5);

    let cap_sym = b.m.sym.intern("cap");
    let def_f = b.emit_val(
        gbb,
        Op::DefineFunc {
            body: inner_fid,
            env: EnvBase::Current,
            captures: vec![(cap_sym, forty_two)],
            length: 1,
        },
        6,
    );
    let cls_f = b.emit_val(gbb, Op::AllocClosure { func: def_f }, 6);

    // Property / own-property / spread / accessor / template / global / module / super ops.
    let empty_obj = b.m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let obj = b.emit_val(gbb, Op::AllocObject { shape: empty_obj }, 7);
    let k_foo = b.m.sym.intern("foo");
    let k_num = b.m.sym.intern("12");
    let idx_v = b.const_val(gbb, Const::Int32(3));
    let dyn_k_sym = b.m.sym.intern("dynKey");
    let dyn_k = b.const_val(gbb, Const::String(dyn_k_sym));

    b.emit_void(
        gbb,
        Op::StoreProp {
            object: obj,
            name: k_foo,
            value: forty_two,
        },
        8,
    );
    b.emit_void(
        gbb,
        Op::StoreProp {
            object: obj,
            name: k_num,
            value: forty_two,
        },
        8,
    );
    let _ = b.emit_val(
        gbb,
        Op::LoadProp {
            object: obj,
            name: k_foo,
        },
        8,
    );
    let _ = b.emit_val(
        gbb,
        Op::LoadProp {
            object: obj,
            name: k_num,
        },
        8,
    );
    b.emit_void(
        gbb,
        Op::StorePropIdx {
            object: obj,
            index: idx_v,
            value: forty_two,
        },
        9,
    );
    let _ = b.emit_val(
        gbb,
        Op::LoadPropIdx {
            object: obj,
            index: idx_v,
        },
        9,
    );
    b.emit_void(
        gbb,
        Op::StorePropDyn {
            object: obj,
            key: dyn_k,
            value: forty_two,
        },
        9,
    );
    let _ = b.emit_val(
        gbb,
        Op::LoadPropDyn {
            object: obj,
            key: dyn_k,
        },
        9,
    );

    b.emit_void(
        gbb,
        Op::StoreOwnPropName {
            object: obj,
            name: k_foo,
            value: cls_f,
            kind: OwnStoreKind::OwnPropWithNameSet,
        },
        10,
    );
    b.emit_void(
        gbb,
        Op::StoreOwnPropDyn {
            object: obj,
            key: dyn_k,
            value: cls_f,
            kind: OwnStoreKind::OwnPropWithNameSet,
        },
        10,
    );
    b.emit_void(
        gbb,
        Op::StoreOwnPropIdx {
            object: obj,
            index: idx_v,
            value: forty_two,
            kind: OwnStoreKind::OwnProp,
        },
        10,
    );
    let _ = b.emit_val(
        gbb,
        Op::DefineMethod {
            object: obj,
            name: k_foo,
            func: cls_f,
            length: 1,
        },
        11,
    );
    let _ = b.emit_val(
        gbb,
        Op::TestProp {
            object: obj,
            key: PropKey::Name(k_foo),
        },
        11,
    );
    let _ = b.emit_val(
        gbb,
        Op::TestProp {
            object: obj,
            key: PropKey::Index(idx_v),
        },
        11,
    );
    let _ = b.emit_val(
        gbb,
        Op::TestProp {
            object: obj,
            key: PropKey::Dynamic(dyn_k),
        },
        11,
    );
    let _ = b.emit_val(
        gbb,
        Op::DeleteProp {
            object: obj,
            key: dyn_k,
        },
        11,
    );

    let obj2 = b.emit_val(gbb, Op::AllocObject { shape: empty_obj }, 12);
    b.emit_void(
        gbb,
        Op::CopyDataProps {
            dst: obj2,
            src: obj,
        },
        12,
    );
    b.emit_void(
        gbb,
        Op::SetObjectWithProto {
            proto: obj,
            obj: obj2,
        },
        12,
    );
    let arr = b.emit_val(gbb, Op::AllocArray { shape: None }, 12);
    let z = b.const_val(gbb, Const::Int32(0));
    let _ = b.emit_val(
        gbb,
        Op::ArraySpread {
            dst: arr,
            index: z,
            src: arr,
        },
        12,
    );
    let _ = b.emit_val(
        gbb,
        Op::CreateObjectWithExcludedKeys {
            obj: obj2,
            keys: vec![dyn_k],
        },
        13,
    );
    let t_bool = b.const_val(gbb, Const::Bool(true));
    let undef_v = b.const_val(gbb, Const::Undefined);
    let _ = b.emit_val(
        gbb,
        Op::DefineGetterSetterByValue {
            obj: obj2,
            key: dyn_k,
            getter: cls_f,
            setter: undef_v,
            set_name: t_bool,
        },
        13,
    );

    let s_cid = b.m.consts.intern(Const::String(b.m.sym.intern("hi")));
    let raw_cid = b.m.consts.intern(Const::ArrayLiteral(vec![s_cid]));
    let pair_cid =
        b.m.consts
            .intern(Const::ArrayLiteral(vec![raw_cid, raw_cid]));
    let pair_v = b.emit_val(
        gbb,
        Op::AllocArray {
            shape: Some(pair_cid),
        },
        14,
    );
    let _ = b.emit_val(gbb, Op::GetTemplateObject { literal: pair_v }, 14);

    let g_var = b.m.sym.intern("myGlobal");
    b.emit_void(
        gbb,
        Op::TryStoreGlobal {
            name: g_var,
            value: forty_two,
        },
        15,
    );
    b.emit_void(
        gbb,
        Op::StoreGlobal {
            name: g_var,
            value: forty_two,
        },
        15,
    );
    b.emit_void(
        gbb,
        Op::StoreGlobalRecord {
            name: g_var,
            value: forty_two,
            is_const: false,
        },
        15,
    );
    let _ = b.emit_val(
        gbb,
        Op::TryGetGlobal {
            name: g_var,
            default: None,
        },
        15,
    );
    let _ = b.emit_val(
        gbb,
        Op::TryGetGlobal {
            name: g_var,
            default: Some(z),
        },
        15,
    );

    b.emit_void(
        gbb,
        Op::StoreModuleVar {
            index: 0,
            value: forty_two,
        },
        16,
    );
    let _ = b.emit_val(
        gbb,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::Local,
        },
        16,
    );
    let _ = b.emit_val(gbb, Op::GetModuleNamespace { index: 0 }, 16);
    let metro_spec = b.const_val(gbb, Const::String(metro_sym));
    let _ = b.emit_val(
        gbb,
        Op::RequireModule {
            specifier: metro_spec,
        },
        16,
    );
    let _ = b.emit_val(gbb, Op::DynamicImport { specifier: dyn_k }, 16);

    let (sup_meth_fid, sm_bb, sm_params) = b.add_func(
        "superMeth",
        FuncRole::Normal,
        FunctionKind::Function,
        1,
        true,
    );
    let s_v1 = b.emit_val(
        sm_bb,
        Op::LoadSuper {
            key: SuperKey::Name(k_foo),
            this_value: sm_params[0],
        },
        17,
    );
    let _ = b.emit_val(
        sm_bb,
        Op::LoadSuper {
            key: SuperKey::Dynamic(sm_params[1]),
            this_value: sm_params[0],
        },
        17,
    );
    let sm_z = b.const_val(sm_bb, Const::Int32(0));
    b.emit_void(
        sm_bb,
        Op::StoreSuper {
            key: SuperKey::Name(k_foo),
            this_value: sm_params[0],
            value: sm_z,
        },
        17,
    );
    b.emit_void(sm_bb, Op::Return { value: Some(s_v1) }, 17);

    let k_sm =
        b.m.consts
            .intern(Const::String(b.m.sym.intern("superMeth")));
    let v_sm = b.m.consts.intern(Const::method_ref(sup_meth_fid));
    let sm_shape = b.m.consts.intern(Const::ObjectLiteral {
        keys: vec![k_sm],
        values: vec![v_sm],
    });
    let _ = b.emit_val(gbb, Op::AllocObject { shape: sm_shape }, 17);
    b.emit_void(gbb, Op::NotifyConcurrentResult { value: gparams[1] }, 18);
    b.emit_void(gbb, Op::Return { value: Some(cls_f) }, 18);
    let _ = gfid;

    let dec = assert_v99_roundtrip(&b.m);
    assert_eq!(dec.cjs_modules.len(), 1);
}
#[test]
fn classes_private_calls_switches_exceptions_and_iteration_roundtrip() {
    let mut b = IrTestBuilder::new();
    let (gfid, gbb, gparams) = b.add_func(
        "global",
        FuncRole::ModuleInit,
        FunctionKind::Function,
        1,
        true,
    );
    let (_base_ctor, bc_bb, bc_params) =
        b.add_func("Base", FuncRole::Normal, FunctionKind::Constructor, 1, true);
    let (_sub_ctor, sc_bb, sc_params) =
        b.add_func("Sub", FuncRole::Normal, FunctionKind::Constructor, 1, true);
    let (meth_fid, m_bb, m_params) =
        b.add_func("getVal", FuncRole::Normal, FunctionKind::Getter, 0, true);
    let (smeth_fid, sm_bb, _sm_params) = b.add_func(
        "staticTag",
        FuncRole::Normal,
        FunctionKind::Function,
        0,
        true,
    );

    // Base constructor: defines `#priv` and returns `this`.
    b.emit_void(
        bc_bb,
        Op::DefinePrivate {
            level: 0,
            slot: 0,
            obj: bc_params[0],
            value: bc_params[1],
        },
        2,
    );
    b.emit_void(
        bc_bb,
        Op::Return {
            value: Some(bc_params[0]),
        },
        2,
    );

    // Derived constructor: exercises `SuperCheck::Rebind`, `CallKind::Super`, `SuperCheck::NotCalled`.
    let fn_self = b.emit_val(sc_bb, Op::LoadFunction, 3);
    b.emit_void(
        sc_bb,
        Op::ThrowIfSuperNotCalled {
            value: sc_params[0],
            kind: SuperCheck::Rebind,
        },
        3,
    );
    let sup_this = b.emit_val(
        sc_bb,
        Op::Call {
            callee: fn_self,
            this: None,
            args: vec![sc_params[1]],
            kind: CallKind::Super,
        },
        3,
    );
    b.emit_void(
        sc_bb,
        Op::ThrowIfSuperNotCalled {
            value: sup_this,
            kind: SuperCheck::NotCalled,
        },
        4,
    );
    b.emit_void(
        sc_bb,
        Op::Return {
            value: Some(sup_this),
        },
        4,
    );

    // Instance getter & static method using `#private`.
    let _ = b.emit_val(
        m_bb,
        Op::TestPrivate {
            level: 0,
            slot: 0,
            obj: m_params[0],
        },
        5,
    );
    b.emit_void(
        m_bb,
        Op::StorePrivate {
            level: 0,
            slot: 0,
            obj: m_params[0],
            value: m_params[0],
        },
        5,
    );
    let pv = b.emit_val(
        m_bb,
        Op::LoadPrivate {
            level: 0,
            slot: 0,
            obj: m_params[0],
        },
        5,
    );
    b.emit_void(m_bb, Op::Return { value: Some(pv) }, 5);

    let s_ret = b.const_val(sm_bb, Const::Int32(9));
    b.emit_void(sm_bb, Op::Return { value: Some(s_ret) }, 6);

    // In `global`: register `#priv`, build `Base` and `Sub`, exercise calls, switches, try/catch Phi, iterators.
    let priv_sym = b.m.consts.intern(Const::String(b.m.sym.intern("#priv")));
    let priv_arr = b.m.consts.intern(Const::ArrayLiteral(vec![priv_sym]));
    b.emit_void(
        gbb,
        Op::CreatePrivateNames {
            count: 1,
            names: priv_arr,
        },
        7,
    );

    let k_val = b.m.consts.intern(Const::String(b.m.sym.intern("val")));
    let k_tag = b.m.consts.intern(Const::String(b.m.sym.intern("tag")));
    let m_get = b.m.consts.intern(Const::MethodRef {
        func: meth_fid,
        kind: LitMethodKind::Getter,
    });
    let m_st = b.m.consts.intern(Const::method_ref(smeth_fid));
    let n_non_static = b.m.consts.intern(Const::Int32(1));
    let members_cid = b.m.consts.intern(Const::ArrayLiteral(vec![
        k_val,
        m_get,
        k_tag,
        m_st,
        n_non_static,
    ]));

    let base_cls = b.emit_val(
        gbb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: _base_ctor,
            heritage: None,
            members: members_cid,
            member_attrs: vec![
                MemberAttrs {
                    is_static: false,
                    kind: FunctionKind::Getter,
                },
                MemberAttrs {
                    is_static: true,
                    kind: FunctionKind::Function,
                },
            ],
            count: 1,
        })),
        8,
    );
    let empty_members = b.m.consts.intern(Const::ArrayLiteral(Vec::new()));
    let sub_cls = b.emit_val(
        gbb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: _sub_ctor,
            heritage: Some(base_cls),
            members: empty_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
        9,
    );

    let arg_arr = b.emit_val(gbb, Op::AllocArray { shape: None }, 10);
    let inst = b.emit_val(
        gbb,
        Op::Call {
            callee: sub_cls,
            this: None,
            args: vec![gparams[1]],
            kind: CallKind::New,
        },
        10,
    );
    let _ = b.emit_val(
        gbb,
        Op::Call {
            callee: sub_cls,
            this: None,
            args: vec![arg_arr],
            kind: CallKind::NewSpread,
        },
        10,
    );
    let _ = b.emit_val(
        gbb,
        Op::Call {
            callee: sub_cls,
            this: Some(inst),
            args: vec![arg_arr],
            kind: CallKind::Apply,
        },
        10,
    );
    let _ = b.emit_val(
        gbb,
        Op::Call {
            callee: sub_cls,
            this: Some(inst),
            args: Vec::new(),
            kind: CallKind::ClassInit,
        },
        10,
    );

    // Iterators (`for..in`, `for..of`, async iterator, return/throw).
    let pit = b.emit_val(gbb, Op::GetPropIterator { obj: inst }, 11);
    let _ = b.emit_val(gbb, Op::NextPropName { iterator: pit }, 11);
    let it = b.emit_val(gbb, Op::GetIterator { obj: arg_arr }, 11);
    let _ = b.emit_val(gbb, Op::IteratorNext { iterator: it }, 11);
    let _ = b.emit_val(gbb, Op::IteratorReturn { iterator: it }, 11);
    let _ = b.emit_val(gbb, Op::IteratorThrow { iterator: it }, 11);
    let _ = b.emit_val(gbb, Op::GetAsyncIterator { obj: arg_arr }, 11);

    // Split `gbb` -> `b_uint_sw` so `inst` (defined in `gbb`) strictly dominates the
    // protected `b_uint_sw` block (`N21` catch-handler `Op::Phi` dominance rule).
    let b_uint_sw = b.add_block(gfid);
    let b_str_sw = b.add_block(gfid);
    let b_swap_hdr = b.add_block(gfid);
    let b_catch = b.add_block(gfid);
    let b_dead_throws = b.add_block(gfid);

    b.wire(gbb, b_uint_sw, EdgeKind::Normal);
    b.emit_void(gbb, Op::Branch { dest: b_uint_sw }, 12);

    let c0 = b.m.consts.intern(Const::Int32(0));
    let c1 = b.m.consts.intern(Const::Int32(1));
    let c2 = b.m.consts.intern(Const::Int32(2));
    b.wire(b_uint_sw, b_str_sw, EdgeKind::Normal);
    b.wire(b_uint_sw, b_swap_hdr, EdgeKind::Normal);
    b.wire(b_uint_sw, b_dead_throws, EdgeKind::Normal);
    b.wire(b_uint_sw, b_catch, EdgeKind::Exceptional);
    b.emit_void(
        b_uint_sw,
        Op::Switch(Box::new(SwitchData {
            discriminant: gparams[1],
            cases: vec![(c0, b_str_sw), (c1, b_swap_hdr), (c2, b_dead_throws)],
            default_dest: b_str_sw,
        })),
        12,
    );

    let sa = b.m.consts.intern(Const::String(b.m.sym.intern("alpha")));
    let sb_c = b.m.consts.intern(Const::String(b.m.sym.intern("beta")));
    b.wire(b_str_sw, b_swap_hdr, EdgeKind::Normal);
    b.wire(b_str_sw, b_catch, EdgeKind::Exceptional);
    b.emit_void(
        b_str_sw,
        Op::Switch(Box::new(SwitchData {
            discriminant: gparams[1],
            cases: vec![(sa, b_swap_hdr), (sb_c, b_swap_hdr)],
            default_dest: b_swap_hdr,
        })),
        13,
    );

    // Parallel-copy 2-cycle (`p_x <-> p_y`) on self-loop edge of `b_swap_hdr`.
    b.wire(b_swap_hdr, b_swap_hdr, EdgeKind::Normal);
    let b_ret = b.add_block(gfid);
    b.wire(b_swap_hdr, b_ret, EdgeKind::Normal);
    let p_x = b.emit_val(
        b_swap_hdr,
        Op::Phi {
            entries: Vec::new(),
        },
        0,
    );
    let p_y = b.emit_val(
        b_swap_hdr,
        Op::Phi {
            entries: Vec::new(),
        },
        0,
    );
    let iid_px = match b.m.values[p_x.index()].def {
        ValueDef::Inst(i) => i,
        _ => unreachable!(),
    };
    let iid_py = match b.m.values[p_y.index()].def {
        ValueDef::Inst(i) => i,
        _ => unreachable!(),
    };
    b.m.insts[iid_px.index()].op = Op::Phi {
        entries: vec![
            (
                Edge {
                    from: b_uint_sw,
                    kind: EdgeKind::Normal,
                },
                inst,
            ),
            (
                Edge {
                    from: b_str_sw,
                    kind: EdgeKind::Normal,
                },
                inst,
            ),
            (
                Edge {
                    from: b_swap_hdr,
                    kind: EdgeKind::Normal,
                },
                p_y,
            ),
        ],
    };
    b.m.insts[iid_py.index()].op = Op::Phi {
        entries: vec![
            (
                Edge {
                    from: b_uint_sw,
                    kind: EdgeKind::Normal,
                },
                sub_cls,
            ),
            (
                Edge {
                    from: b_str_sw,
                    kind: EdgeKind::Normal,
                },
                sub_cls,
            ),
            (
                Edge {
                    from: b_swap_hdr,
                    kind: EdgeKind::Normal,
                },
                p_x,
            ),
        ],
    };
    let f_cond = b.const_val(b_swap_hdr, Const::Bool(false));
    b.emit_void(
        b_swap_hdr,
        Op::CondBranch {
            cond: f_cond,
            true_dest: b_swap_hdr,
            false_dest: b_ret,
        },
        14,
    );
    b.emit_void(b_ret, Op::Return { value: Some(p_x) }, 14);

    // Dead-throws block exercising remaining exception ops (`Throw*`, `Unreachable`).
    b.emit_void(
        b_dead_throws,
        Op::ThrowUndefinedIfHole {
            name: gparams[1],
            value: gparams[1],
        },
        15,
    );
    let hole_sym = b.m.sym.intern("tdzVar");
    b.emit_void(
        b_dead_throws,
        Op::ThrowUndefinedIfHoleWithName {
            name: hole_sym,
            value: gparams[1],
        },
        15,
    );
    b.emit_void(
        b_dead_throws,
        Op::ThrowIfNotObject { value: gparams[1] },
        15,
    );
    b.emit_void(
        b_dead_throws,
        Op::ThrowConstAssignment { name: gparams[1] },
        15,
    );
    b.emit_void(b_dead_throws, Op::ThrowNotExists, 15);
    b.emit_void(b_dead_throws, Op::ThrowPatternNonCoercible, 15);
    b.emit_void(b_dead_throws, Op::ThrowDeleteSuperProperty, 15);
    b.emit_void(b_dead_throws, Op::Throw { value: gparams[1] }, 15);
    b.emit_void(b_dead_throws, Op::Unreachable, 15);

    // Catch handler with `N21` `Op::Phi` joining `inst` (from `b_uint_sw`) and `exc_val` (from `b_str_sw`).
    let exc_val = ValueId::new(b.m.values.len() as u32);
    b.m.values.push(Value {
        def: ValueDef::ExceptionParam(b_catch),
        ty: Ty::Any,
    });
    let c_phi = b.emit_val(
        b_catch,
        Op::Phi {
            entries: vec![
                (
                    Edge {
                        from: b_uint_sw,
                        kind: EdgeKind::Exceptional,
                    },
                    inst,
                ),
                (
                    Edge {
                        from: b_str_sw,
                        kind: EdgeKind::Exceptional,
                    },
                    exc_val,
                ),
            ],
        },
        0,
    );
    b.emit_void(b_catch, Op::Return { value: Some(c_phi) }, 16);
    b.m.functions[gfid.index()].try_regions.push(TryRegion {
        protected: vec![b_uint_sw, b_str_sw],
        catches: vec![Catch {
            handler: b_catch,
            exception: exc_val,
            type_class: None,
        }],
    });

    let _ = lower_to_hbc_builder_v99(&b.m, &LowerOptions::default()).expect("builder API");
    let _ = assert_v99_roundtrip(&b.m);
}

#[test]
fn standalone_coroutines_generator_and_async_roundtrip() {
    let mut b = IrTestBuilder::new();
    let (_gfid, gbb, _) = b.add_func(
        "global",
        FuncRole::ModuleInit,
        FunctionKind::Function,
        0,
        true,
    );
    let (gen_fid, gen_bb, gen_params) =
        b.add_func("genFn", FuncRole::Normal, FunctionKind::Generator, 1, true);
    let (async_fid, async_bb, async_params) =
        b.add_func("asyncFn", FuncRole::Normal, FunctionKind::Async, 1, true);

    // Standalone generator: `CreateGenerator` -> `SuspendGenerator` -> `ResumeGenerator` -> `GetResumeMode`.
    let fn_obj = b.emit_val(gen_bb, Op::LoadFunction, 2);
    let gen_obj = b.emit_val(gen_bb, Op::CreateGenerator { func: fn_obj }, 2);
    let one = b.const_val(gen_bb, Const::Int32(1));
    let yielded = b.emit_val(
        gen_bb,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: gen_params[1],
            rhs: one,
        },
        3,
    );
    let resumed = b.emit_val(
        gen_bb,
        Op::SuspendGenerator {
            genobj: gen_obj,
            value: yielded,
        },
        3,
    );
    let _ = b.emit_val(gen_bb, Op::ResumeGenerator { genobj: gen_obj }, 4);
    let mode = b.emit_val(gen_bb, Op::GetResumeMode { genobj: gen_obj }, 4);
    let sum = b.emit_val(
        gen_bb,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: resumed,
            rhs: mode,
        },
        4,
    );
    b.emit_void(gen_bb, Op::Return { value: Some(sum) }, 4);

    // Standalone async function: `AsyncFunctionEnter` -> `Await` -> `AsyncResolve` (plus `AsyncReject` handler).
    let async_catch = b.add_block(async_fid);
    b.wire(async_bb, async_catch, EdgeKind::Exceptional);
    let afn_ctx = b.emit_val(async_bb, Op::AsyncFunctionEnter, 6);
    let awaited = b.emit_val(
        async_bb,
        Op::Await {
            value: async_params[1],
        },
        6,
    );
    let resolved = b.emit_val(
        async_bb,
        Op::AsyncResolve {
            funcobj: afn_ctx,
            value: awaited,
        },
        7,
    );
    b.emit_void(
        async_bb,
        Op::Return {
            value: Some(resolved),
        },
        7,
    );

    let a_exc = ValueId::new(b.m.values.len() as u32);
    b.m.values.push(Value {
        def: ValueDef::ExceptionParam(async_catch),
        ty: Ty::Any,
    });
    let rejected = b.emit_val(
        async_catch,
        Op::AsyncReject {
            funcobj: afn_ctx,
            value: a_exc,
        },
        8,
    );
    b.emit_void(
        async_catch,
        Op::Return {
            value: Some(rejected),
        },
        8,
    );
    b.m.functions[async_fid.index()]
        .try_regions
        .push(TryRegion {
            protected: vec![async_bb],
            catches: vec![Catch {
                handler: async_catch,
                exception: a_exc,
                type_class: None,
            }],
        });

    // Global invokes both coroutines.
    let g_def = b.emit_val(
        gbb,
        Op::DefineFunc {
            body: gen_fid,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        10,
    );
    let g_cls = b.emit_val(gbb, Op::AllocClosure { func: g_def }, 10);
    let a_def = b.emit_val(
        gbb,
        Op::DefineFunc {
            body: async_fid,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        10,
    );
    let a_cls = b.emit_val(gbb, Op::AllocClosure { func: a_def }, 10);
    let arg = b.const_val(gbb, Const::Int32(10));
    let _ = b.emit_val(
        gbb,
        Op::Call {
            callee: g_cls,
            this: None,
            args: vec![arg],
            kind: CallKind::Dynamic,
        },
        11,
    );
    let prom = b.emit_val(
        gbb,
        Op::Call {
            callee: a_cls,
            this: None,
            args: vec![arg],
            kind: CallKind::Dynamic,
        },
        11,
    );
    b.emit_void(gbb, Op::Return { value: Some(prom) }, 11);

    let (_, stats) =
        lower_to_hbc_v99_with_options(&b.m, &LowerOptions::default()).expect("lower coroutines");
    assert!(
        stats.coroutines_lowered >= 2,
        "expected >= 2 coroutine headers lowered, got {}",
        stats.coroutines_lowered
    );
    let _ = assert_v99_roundtrip(&b.m);
}

#[test]
fn high_registers_long_call_ic_saturation_and_n20_determinism() {
    let mut b = IrTestBuilder::new();
    let (_gfid, gbb, gparams) = b.add_func(
        "global",
        FuncRole::ModuleInit,
        FunctionKind::Function,
        2,
        true,
    );
    let (callee_fid, cbb, cparams) = b.add_func(
        "sinkMany",
        FuncRole::Normal,
        FunctionKind::Function,
        2,
        true,
    );
    b.emit_void(
        cbb,
        Op::Return {
            value: Some(cparams[1]),
        },
        1,
    );

    let callee_def = b.emit_val(
        gbb,
        Op::DefineFunc {
            body: callee_fid,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 2,
        },
        2,
    );
    let callee_cls = b.emit_val(gbb, Op::AllocClosure { func: callee_def }, 2);

    // Keep > 300 distinct SSA values simultaneously live across a > 260-arg `CallLong`
    // and > 256 `LoadProp` IC sites (exercising `MovLong` staging + `0xFF` IC saturation).
    let mut live_vals = Vec::with_capacity(320);
    for i in 0..320u32 {
        let ci = b.const_val(gbb, Const::Int32(i));
        let v = b.emit_val(
            gbb,
            Op::BinaryOp {
                op: BinOp::Add,
                lhs: gparams[1],
                rhs: ci,
            },
            3,
        );
        live_vals.push(v);
    }

    let call_args = live_vals[..265].to_vec();
    let call_res = b.emit_val(
        gbb,
        Op::Call {
            callee: callee_cls,
            this: None,
            args: call_args,
            kind: CallKind::Dynamic,
        },
        4,
    );

    let mut prop_acc = call_res;
    for i in 0..260u32 {
        let sym = b.m.sym.intern(&format!("prop_{i}"));
        let pv = b.emit_val(
            gbb,
            Op::LoadProp {
                object: gparams[2],
                name: sym,
            },
            5,
        );
        prop_acc = b.emit_val(
            gbb,
            Op::BinaryOp {
                op: BinOp::Add,
                lhs: prop_acc,
                rhs: pv,
            },
            5,
        );
    }

    // Consume all 320 live SSA values after the call & IC loads so none can share registers.
    let mut final_sum = prop_acc;
    for v in live_vals {
        final_sum = b.emit_val(
            gbb,
            Op::BinaryOp {
                op: BinOp::BitXor,
                lhs: final_sum,
                rhs: v,
            },
            6,
        );
    }
    b.emit_void(
        gbb,
        Op::Return {
            value: Some(final_sum),
        },
        7,
    );

    let dec = assert_v99_roundtrip(&b.m);
    assert!(
        dec.functions[0].frame_size > 580,
        "expected frame_size > 580 (>320 locals + >265 call args), got {}",
        dec.functions[0].frame_size
    );

    // `N20` bit-exact determinism across independent lowering runs.
    let (run1, stats1) =
        lower_to_hbc_v99_with_options(&b.m, &LowerOptions::default()).expect("run 1");
    for round in 2..=4 {
        let (run_n, stats_n) =
            lower_to_hbc_v99_with_options(&b.m, &LowerOptions::default()).expect("run n");
        assert_eq!(stats1, stats_n, "stats drifted on round {round}");
        assert_eq!(run1, run_n, "emitted bytes drifted on round {round} (N20)");
    }
}

#[test]
fn small_stack_256kib_500_block_cfg_roundtrip() {
    let handle = std::thread::Builder::new()
        .name("erek-hbc-lower-256k".to_owned())
        .stack_size(256 * 1024)
        .spawn(|| {
            let mut b = IrTestBuilder::new();
            let (gfid, entry_bb, gparams) = b.add_func(
                "global",
                FuncRole::ModuleInit,
                FunctionKind::Function,
                1,
                true,
            );

            // Deeply nested aggregate literal shape (iterative `pool.rs` traversal check).
            let mut nested_cid = b.m.consts.intern(Const::Int32(1));
            for depth in 0..80u32 {
                let d_cid = b.m.consts.intern(Const::Int32(depth));
                nested_cid =
                    b.m.consts
                        .intern(Const::ArrayLiteral(vec![d_cid, nested_cid]));
            }
            let _ = b.emit_val(
                entry_bb,
                Op::AllocArray {
                    shape: Some(nested_cid),
                },
                1,
            );

            // Build a 502-block chain of diamonds (`entry` + 167 * 3 blocks) with `Phi` merges.
            let mut cur_bb = entry_bb;
            let mut cur_val = gparams[1];
            for step in 0..167u32 {
                let b_left = b.add_block(gfid);
                let b_right = b.add_block(gfid);
                let b_join = b.add_block(gfid);

                let c_step = b.const_val(cur_bb, Const::Int32(step));
                let cond = b.emit_val(
                    cur_bb,
                    Op::Compare {
                        op: CmpOp::Less,
                        lhs: cur_val,
                        rhs: c_step,
                    },
                    2,
                );
                b.wire(cur_bb, b_left, EdgeKind::Normal);
                b.wire(cur_bb, b_right, EdgeKind::Normal);
                b.emit_void(
                    cur_bb,
                    Op::CondBranch {
                        cond,
                        true_dest: b_left,
                        false_dest: b_right,
                    },
                    2,
                );

                let one = b.const_val(b_left, Const::Int32(1));
                let lv = b.emit_val(
                    b_left,
                    Op::BinaryOp {
                        op: BinOp::Add,
                        lhs: cur_val,
                        rhs: one,
                    },
                    3,
                );
                b.wire(b_left, b_join, EdgeKind::Normal);
                b.emit_void(b_left, Op::Branch { dest: b_join }, 3);

                let two = b.const_val(b_right, Const::Int32(2));
                let rv = b.emit_val(
                    b_right,
                    Op::BinaryOp {
                        op: BinOp::BitXor,
                        lhs: cur_val,
                        rhs: two,
                    },
                    3,
                );
                b.wire(b_right, b_join, EdgeKind::Normal);
                b.emit_void(b_right, Op::Branch { dest: b_join }, 3);

                cur_val = b.emit_val(
                    b_join,
                    Op::Phi {
                        entries: vec![
                            (
                                Edge {
                                    from: b_left,
                                    kind: EdgeKind::Normal,
                                },
                                lv,
                            ),
                            (
                                Edge {
                                    from: b_right,
                                    kind: EdgeKind::Normal,
                                },
                                rv,
                            ),
                        ],
                    },
                    0,
                );
                cur_bb = b_join;
            }
            assert!(
                b.m.functions[gfid.index()].blocks.len() >= 500,
                "expected >= 500 blocks"
            );
            b.emit_void(
                cur_bb,
                Op::Return {
                    value: Some(cur_val),
                },
                4,
            );

            let _ = assert_v99_roundtrip(&b.m);
        })
        .expect("spawn 256 KiB test thread");

    handle.join().expect("256 KiB 500-block roundtrip panicked");
}

#[test]
fn ra4a_h2_h3_m3_m4_m8_semantics_and_cjs_numbering() {
    let mut b = IrTestBuilder::new();
    let (_gfid, gbb, _) = b.add_func(
        "global",
        FuncRole::ModuleInit,
        FunctionKind::Function,
        0,
        true,
    );
    let (get_fid, get_bb, _) =
        b.add_func("getVal", FuncRole::Normal, FunctionKind::Getter, 0, true);
    let (set_fid, set_bb, set_p) =
        b.add_func("setVal", FuncRole::Normal, FunctionKind::Setter, 1, true);
    let (m5_fid, m5_bb, _) = b.add_func(
        "mod5",
        FuncRole::ModuleInit,
        FunctionKind::Function,
        0,
        true,
    );
    let (ma_fid, ma_bb, _) = b.add_func(
        "modAuto",
        FuncRole::ModuleInit,
        FunctionKind::Function,
        0,
        true,
    );

    let v_lex = b.emit_val(
        get_bb,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
        2,
    );
    b.emit_void(get_bb, Op::Return { value: Some(v_lex) }, 2);
    b.emit_void(
        set_bb,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            value: set_p[1],
            kind: LexEnvKind::Plain,
        },
        3,
    );
    b.emit_void(set_bb, Op::Return { value: None }, 3);
    b.emit_void(m5_bb, Op::Return { value: None }, 4);
    b.emit_void(ma_bb, Op::Return { value: None }, 5);

    // Root pushes `NewLexEnv` without reading `GetLexVar` directly in root (`M4`), then builds
    // an object literal with `MethodRef` Getter/Setter (`H3`).
    let env_v = b.emit_val(
        gbb,
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 1,
            kind: LexEnvKind::Plain,
        },
        6,
    );
    let nine = b.const_val(gbb, Const::Int32(9));
    b.emit_void(
        gbb,
        Op::PutLexVar {
            env: EnvBase::Value(env_v),
            level: 0,
            slot: 0,
            value: nine,
            kind: LexEnvKind::Plain,
        },
        6,
    );
    let k_sym = b.m.sym.intern("prop");
    let k_cid = b.m.consts.intern(Const::String(k_sym));
    let g_cid = b.m.consts.intern(Const::MethodRef {
        func: get_fid,
        kind: LitMethodKind::Getter,
    });
    let s_cid = b.m.consts.intern(Const::MethodRef {
        func: set_fid,
        kind: LitMethodKind::Setter,
    });
    let shape = b.m.consts.intern(Const::ObjectLiteral {
        keys: vec![k_cid, k_cid],
        values: vec![g_cid, s_cid],
    });
    let obj = b.emit_val(gbb, Op::AllocObject { shape }, 7);
    b.emit_void(gbb, Op::Return { value: Some(obj) }, 7);

    let m5_sym = b.m.sym.intern("cjs_module_5");
    b.m.add_module_record(ModuleRecord {
        name: m5_sym,
        owner_class: None,
        entry_func: Some(m5_fid),
        kind: ModuleRecordKind::Metro { module_id: 5 },
    });
    let auto_sym = b.m.sym.intern("auto.js");
    b.m.add_module_record(ModuleRecord {
        name: auto_sym,
        owner_class: None,
        entry_func: Some(ma_fid),
        kind: ModuleRecordKind::Cjs { module_id: None },
    });

    let dec = assert_v99_roundtrip(&b.m);
    let dbg = dec.debug_info.as_ref().expect("debug info emitted");
    assert!(
        dbg.file_regions.iter().all(|r| {
            r.source_mapping_url_id == erek_hbc::DEBUG_V1_INVALID_SOURCE_MAPPING_URL_ID
        })
    );
    let dis = disassemble_hbc(&dec);
    assert!(dis.contains("DefineOwnGetterSetterByVal"), "dis:\n{dis}");

    // Duplicate explicit static `module_id` must be rejected (`M3`).
    b.m.module_records[1].kind = ModuleRecordKind::Metro { module_id: 5 };
    assert!(matches!(
        lower_to_hbc_v99(&b.m),
        Err(LowerError::UnsupportedInstruction { .. })
    ));
}

#[test]
fn ra4a_m4_m7_m8_low_honest_rejection_and_delegated_yield() {
    // 1. `M8`: `HERMES_DEFAULT` generator wraps `.done`-tested plain object unless `SetGeneratorState(1)`.
    {
        let mut b = IrTestBuilder::new();
        let (_, gbb, _) = b.add_func(
            "global",
            FuncRole::ModuleInit,
            FunctionKind::Function,
            0,
            true,
        );
        b.emit_void(gbb, Op::Return { value: None }, 1);
        let (_, gen_bb, gen_p) =
            b.add_func("g", FuncRole::Normal, FunctionKind::Generator, 1, true);
        let fn_v = b.emit_val(gen_bb, Op::LoadFunction, 2);
        let go = b.emit_val(gen_bb, Op::CreateGenerator { func: fn_v }, 2);
        let done_sym = b.m.sym.intern("done");
        let _ = b.emit_val(
            gen_bb,
            Op::LoadProp {
                object: gen_p[1],
                name: done_sym,
            },
            2,
        );
        let _ = b.emit_val(
            gen_bb,
            Op::SuspendGenerator {
                genobj: go,
                value: gen_p[1],
            },
            3,
        );
        b.emit_void(
            gen_bb,
            Op::SetGeneratorState {
                genobj: go,
                state: 1,
            },
            4,
        );
        let _ = b.emit_val(
            gen_bb,
            Op::SuspendGenerator {
                genobj: go,
                value: gen_p[1],
            },
            4,
        );
        b.emit_void(gen_bb, Op::Return { value: None }, 5);
        let _ = assert_v99_roundtrip(&b.m);
    }

    // 2. `M4` + `M7` + `LOW`: invalid standalone / root / BigInt / Switch / CreateGenerator error honestly.
    let assert_rejects = |build: fn(&mut IrTestBuilder, BlockId, &[ValueId])| {
        let mut b = IrTestBuilder::new();
        let (gfid, gbb, gp) = b.add_func(
            "global",
            FuncRole::ModuleInit,
            FunctionKind::Function,
            1,
            true,
        );
        let extra_bb = b.add_block(gfid);
        b.emit_void(extra_bb, Op::Return { value: None }, 9);
        build(&mut b, gbb, &gp);
        assert!(matches!(
            lower_to_hbc_v99(&b.m),
            Err(LowerError::UnsupportedInstruction { .. })
        ));
    };

    assert_rejects(|b, bb, _| {
        let v = b.emit_val(
            bb,
            Op::GetLexVar {
                env: EnvBase::Current,
                level: 0,
                slot: 0,
                kind: LexEnvKind::Plain,
            },
            1,
        );
        b.emit_void(bb, Op::Return { value: Some(v) }, 1);
    });
    assert_rejects(|b, bb, _| {
        let v = b.emit_val(
            bb,
            Op::GetEnv {
                env: EnvBase::Current,
                level: 1,
            },
            1,
        );
        b.emit_void(bb, Op::Return { value: Some(v) }, 1);
    });
    assert_rejects(|b, bb, _| {
        let v = b.const_val(bb, Const::BuiltinTypeIndex(0));
        b.emit_void(bb, Op::Return { value: Some(v) }, 1);
    });
    assert_rejects(|b, bb, _| {
        let v = b.const_val(bb, Const::Accessor(0));
        b.emit_void(bb, Op::Return { value: Some(v) }, 1);
    });
    assert_rejects(|b, bb, _| {
        let bad_bi = b.m.sym.intern("0x___");
        let v = b.const_val(bb, Const::BigInt(bad_bi));
        b.emit_void(bb, Op::Return { value: Some(v) }, 1);
    });
    assert_rejects(|b, bb, gp| {
        let v = b.emit_val(bb, Op::CreateGenerator { func: gp[1] }, 1);
        b.emit_void(bb, Op::Return { value: Some(v) }, 1);
    });
    assert_rejects(|b, bb, gp| {
        let extra_bb = b.m.functions[0].blocks[1];
        let arr_cid = b.m.consts.intern(Const::ArrayLiteral(Vec::new()));
        b.wire(bb, extra_bb, EdgeKind::Normal);
        b.emit_void(
            bb,
            Op::Switch(Box::new(SwitchData {
                discriminant: gp[1],
                cases: vec![(arr_cid, extra_bb)],
                default_dest: extra_bb,
            })),
            1,
        );
    });
}
