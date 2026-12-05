//! Instruction-selection and register-allocation edge-case regression suite (`#111`):
//! structural `v99` roundtrip plus opportunistic Meta Hermes `v99` VM (`hermes -b`) & `hbcdump` verification.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use erek_hbc::{DEBUG_V1_INVALID_SOURCE_MAPPING_URL_ID, DecodeOptions, HbcFile, HbcVersion};
use erek_hbc_ir::lift::lift_hbc;
use erek_hbc_ir::lower::{
    LowerError, LowerOptions, lower_to_hbc_v99, lower_to_hbc_v99_with_options,
};
use erek_ir::verify::verify_module;
use erek_ir::{
    BinOp, Block, BlockId, CallKind, ClassData, ClassId, ClassRole, CmpOp, Const, DebugData,
    DefineClassData, Dialect, Edge, EdgeKind, EnvBase, FrameAbi, FuncId, FuncRole, FunctionData,
    FunctionKind, Inst, InstId, LexEnvKind, LitMethodKind, Loc, MemberAttrs, Modifiers, Module, Op,
    OwnStoreKind, SuperCheck, SuperKey, Ty, Value, ValueDef, ValueId,
};

static NEXT_TMP_ID: AtomicU64 = AtomicU64::new(1);

struct MiniIr {
    m: Module,
    cls: ClassId,
}

impl MiniIr {
    fn new() -> Self {
        let mut m = Module::new();
        let g = m.sym.intern("global");
        let mut cd = ClassData::new(g, g);
        cd.role = ClassRole::Global;
        cd.source_file = Some(m.sym.intern("remediation.js"));
        let cls = ClassId::new(m.classes.len() as u32);
        m.classes.push(cd);
        Self { m, cls }
    }

    fn add_func_abi(
        &mut self,
        name: &str,
        role: FuncRole,
        kind: FunctionKind,
        abi: FrameAbi,
        explicit_params: u16,
    ) -> (FuncId, BlockId, Vec<ValueId>) {
        let sym = self.m.sym.intern(name);
        let mut fd = FunctionData::with_dialect_and_modifiers(
            self.cls,
            sym,
            kind,
            Dialect::DynamicEcma,
            Modifiers::STRICT,
        );
        fd.frame_abi = abi;
        fd.role = role;
        let implicit = abi.slots.formal_offset() as u16;
        let total = implicit + explicit_params;
        let mut params = Vec::with_capacity(usize::from(total));
        for idx in 0..total {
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
        self.m.classes[self.cls.index()].methods.push(fid);
        (fid, entry, params)
    }

    fn add_block(&mut self, fid: FuncId) -> BlockId {
        let bb = BlockId::new(self.m.blocks.len() as u32);
        self.m.blocks.push(Block::default());
        self.m.functions[fid.index()].blocks.push(bb);
        bb
    }

    fn wire(&mut self, from: BlockId, to: BlockId) {
        let edge = Edge {
            from,
            kind: EdgeKind::Normal,
        };
        if !self.m.blocks[to.index()].preds.contains(&edge) {
            self.m.blocks[to.index()].preds.push(edge);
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

    fn print_val(&mut self, bb: BlockId, val: ValueId, line: u32) {
        let p_sym = self.m.sym.intern("print");
        let fn_v = self.emit_val(
            bb,
            Op::TryGetGlobal {
                name: p_sym,
                default: None,
            },
            line,
        );
        let _ = self.emit_val(
            bb,
            Op::Call {
                callee: fn_v,
                this: None,
                args: vec![val],
                kind: CallKind::Direct,
            },
            line,
        );
    }
}

fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("workspace root")
        .to_path_buf()
}

fn make_temp_hbc(tag: &str) -> PathBuf {
    let id = NEXT_TMP_ID.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    std::env::temp_dir().join(format!("erek_ra4b_{pid}_{tag}_{id}.hbc"))
}

fn lower_and_roundtrip(module: &Module, opts: &LowerOptions) -> (Vec<u8>, HbcFile) {
    let rep_in = verify_module(module);
    assert!(rep_in.is_ok(), "input verify failed: {:?}", rep_in.errors);
    let (bytes, _) = lower_to_hbc_v99_with_options(module, opts).expect("lower_to_hbc_v99");
    let dec = HbcFile::decode_with_options(&bytes, DecodeOptions::strict()).expect("decode strict");
    assert_eq!(dec.version, HbcVersion::V99);
    let lifted = lift_hbc(&dec).expect("lift_hbc");
    let rep_out = verify_module(&lifted);
    assert!(
        rep_out.is_ok(),
        "re-lifted verify failed: {:?}",
        rep_out.errors
    );
    (bytes, dec)
}
fn run_v99_hermes(bytes: &[u8], tag: &str) -> Option<String> {
    let bin = workspace_root().join("exports/hermes-cli/v99/hermes");
    if !bin.exists() {
        return None;
    }
    let tmp = make_temp_hbc(tag);
    fs::write(&tmp, bytes).expect("write temp hbc");
    let out = Command::new(&bin)
        .arg("-b")
        .arg(&tmp)
        .output()
        .expect("spawn v99/hermes");
    let _ = fs::remove_file(&tmp);
    assert!(
        out.status.success(),
        "v99/hermes failed on {tag}: status={:?} stderr={}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    Some(String::from_utf8_lossy(&out.stdout).into_owned())
}

fn run_v99_hbcdump_pretty(bytes: &[u8], tag: &str) -> Option<String> {
    let bin = workspace_root().join("exports/hermes-cli/v99/hbcdump");
    if !bin.exists() {
        return None;
    }
    let tmp = make_temp_hbc(tag);
    fs::write(&tmp, bytes).expect("write temp hbc");
    let out = Command::new(&bin)
        .arg("-pretty-disassemble")
        .arg("-c")
        .arg("disassemble;quit")
        .arg(&tmp)
        .output()
        .expect("spawn v99/hbcdump");
    let _ = fs::remove_file(&tmp);
    assert!(
        out.status.success(),
        "v99/hbcdump failed on {tag}: status={:?} stderr={}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    Some(String::from_utf8_lossy(&out.stdout).into_owned())
}

#[test]
fn h1_regexp_nested_proto_and_computed_fn_preserve_locals_v99() {
    let mut b = MiniIr::new();
    let (_gfid, gbb, _) = b.add_func_abi(
        "global",
        FuncRole::ModuleInit,
        FunctionKind::Function,
        FrameAbi::HERMES_DEFAULT,
        0,
    );
    let (anon_fid, anon_bb, _) = b.add_func_abi(
        "",
        FuncRole::Normal,
        FunctionKind::Function,
        FrameAbi::HERMES_DEFAULT,
        0,
    );
    let one_a = b.const_val(anon_bb, Const::Int32(1));
    b.emit_void(anon_bb, Op::Return { value: Some(one_a) }, 2);

    let (wfid, wbb, wp) = b.add_func_abi(
        "worker",
        FuncRole::Normal,
        FunctionKind::Function,
        FrameAbi::HERMES_DEFAULT,
        4,
    );
    let zero_w = b.const_val(wbb, Const::Int32(0));
    let local_a = b.emit_val(
        wbb,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: wp[1],
            rhs: zero_w,
        },
        3,
    );
    let local_b = b.emit_val(
        wbb,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: wp[2],
            rhs: zero_w,
        },
        3,
    );
    let local_c = b.emit_val(
        wbb,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: wp[3],
            rhs: zero_w,
        },
        3,
    );
    let local_d = b.emit_val(
        wbb,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: wp[4],
            rhs: zero_w,
        },
        3,
    );

    // (a) Slow-path (`i` + `+`) and fast-path `Op::AllocRegExp`.
    let pat_slow = b.m.sym.intern("a+b");
    let _re_slow = b.emit_val(
        wbb,
        Op::AllocRegExp {
            pattern: pat_slow,
            flags: 3,
        },
        4,
    );
    let pat_fast = b.m.sym.intern("abc");
    let _re_fast = b.emit_val(
        wbb,
        Op::AllocRegExp {
            pattern: pat_fast,
            flags: 1,
        },
        4,
    );

    // (b) Nested `Const::ObjectLiteral` `{ outer: { __proto__: { p: 55 }, val: 7 } }`.
    let k_p = b.m.consts.intern(Const::String(b.m.sym.intern("p")));
    let v_55 = b.m.consts.intern(Const::Int32(55));
    let proto_cid = b.m.consts.intern(Const::ObjectLiteral {
        keys: vec![k_p],
        values: vec![v_55],
    });
    let k_proto =
        b.m.consts
            .intern(Const::String(b.m.sym.intern("__proto__")));
    let k_val = b.m.consts.intern(Const::String(b.m.sym.intern("val")));
    let v_7 = b.m.consts.intern(Const::Int32(7));
    let inner_cid = b.m.consts.intern(Const::ObjectLiteral {
        keys: vec![k_proto, k_val],
        values: vec![proto_cid, v_7],
    });
    let k_outer_sym = b.m.sym.intern("outer");
    let k_outer = b.m.consts.intern(Const::String(k_outer_sym));
    let root_cid = b.m.consts.intern(Const::ObjectLiteral {
        keys: vec![k_outer],
        values: vec![inner_cid],
    });
    let nested_obj = b.emit_val(wbb, Op::AllocObject { shape: root_cid }, 5);

    // (c) `Op::StoreOwnPropDyn` (`OwnPropWithNameSet`, `argc: 4`) + non-const `Op::StoreOwnPropIdx`.
    let ninety_nine = b.const_val(wbb, Const::Int32(99));
    let dyn_idx = b.emit_val(
        wbb,
        Op::BinaryOp {
            op: BinOp::Sub,
            lhs: local_a,
            rhs: ninety_nine,
        },
        6,
    );
    let fn_def = b.emit_val(
        wbb,
        Op::DefineFunc {
            body: anon_fid,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        6,
    );
    let fn_cls = b.emit_val(wbb, Op::AllocClosure { func: fn_def }, 6);
    b.emit_void(
        wbb,
        Op::StoreOwnPropDyn {
            object: nested_obj,
            key: dyn_idx,
            value: fn_cls,
            kind: OwnStoreKind::OwnPropWithNameSet,
        },
        6,
    );
    b.emit_void(
        wbb,
        Op::StoreOwnPropIdx {
            object: nested_obj,
            index: dyn_idx,
            value: fn_cls,
            kind: OwnStoreKind::OwnProp,
        },
        6,
    );
    let ab = b.emit_val(
        wbb,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: local_a,
            rhs: local_b,
        },
        7,
    );
    let abc = b.emit_val(
        wbb,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: ab,
            rhs: local_c,
        },
        7,
    );
    let total = b.emit_val(
        wbb,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: abc,
            rhs: local_d,
        },
        7,
    );
    let outer_obj = b.emit_val(
        wbb,
        Op::LoadProp {
            object: nested_obj,
            name: k_outer_sym,
        },
        7,
    );
    let p_sym = b.m.sym.intern("p");
    let proto_p = b.emit_val(
        wbb,
        Op::LoadProp {
            object: outer_obj,
            name: p_sym,
        },
        7,
    );
    b.print_val(wbb, total, 8);
    b.print_val(wbb, proto_p, 8);
    b.emit_void(wbb, Op::Return { value: Some(total) }, 8);

    let w_def = b.emit_val(
        gbb,
        Op::DefineFunc {
            body: wfid,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 4,
        },
        9,
    );
    let w_cls = b.emit_val(gbb, Op::AllocClosure { func: w_def }, 9);
    let c100 = b.const_val(gbb, Const::Int32(100));
    let c200 = b.const_val(gbb, Const::Int32(200));
    let c300 = b.const_val(gbb, Const::Int32(300));
    let c400 = b.const_val(gbb, Const::Int32(400));
    let res = b.emit_val(
        gbb,
        Op::Call {
            callee: w_cls,
            this: None,
            args: vec![c100, c200, c300, c400],
            kind: CallKind::Direct,
        },
        9,
    );
    b.emit_void(gbb, Op::Return { value: Some(res) }, 9);

    let (bytes, dec) = lower_and_roundtrip(&b.m, &LowerOptions::default());
    // `worker` holds at least `r0..r5` + 4 live locals (`>= 10` local regs) + `4 + 7 = 11` call tail.
    assert!(
        dec.functions[wfid.index()].frame_size >= 21,
        "expected worker frame_size >= 21 (locals + 11 call tail), got {}",
        dec.functions[wfid.index()].frame_size
    );
    if let Some(stdout) = run_v99_hermes(&bytes, "h1_frame_tail") {
        assert_eq!(stdout.trim(), "1000\n55");
    }
}
#[test]
fn h2_v1_debug_info_source_mapping_url_id_zero_v99() {
    let mut b = MiniIr::new();
    let (gfid, gbb, _) = b.add_func_abi(
        "global",
        FuncRole::ModuleInit,
        FunctionKind::Function,
        FrameAbi::HERMES_DEFAULT,
        0,
    );
    let (hfid, hbb, _) = b.add_func_abi(
        "helper",
        FuncRole::Normal,
        FunctionKind::Function,
        FrameAbi::HERMES_DEFAULT,
        0,
    );
    b.m.functions[gfid.index()].debug = Some(DebugData {
        source_file: Some(b.m.sym.intern("alpha.js")),
        ..DebugData::default()
    });
    b.m.functions[hfid.index()].debug = Some(DebugData {
        source_file: Some(b.m.sym.intern("beta.js")),
        ..DebugData::default()
    });

    let v77 = b.const_val(hbb, Const::Int32(77));
    b.emit_void(hbb, Op::Return { value: Some(v77) }, 4);

    let h_def = b.emit_val(
        gbb,
        Op::DefineFunc {
            body: hfid,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        10,
    );
    let h_cls = b.emit_val(gbb, Op::AllocClosure { func: h_def }, 10);
    let out = b.emit_val(
        gbb,
        Op::Call {
            callee: h_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        11,
    );
    b.print_val(gbb, out, 12);
    b.emit_void(gbb, Op::Return { value: Some(out) }, 12);

    let (bytes, dec) = lower_and_roundtrip(
        &b.m,
        &LowerOptions {
            emit_debug_info: true,
        },
    );
    let dbg = dec.debug_info.as_ref().expect("debug info present");
    assert_eq!(dbg.file_regions.len(), 2);
    for reg in &dbg.file_regions {
        assert_eq!(
            reg.source_mapping_url_id,
            DEBUG_V1_INVALID_SOURCE_MAPPING_URL_ID
        );
        assert_eq!(reg.source_mapping_url_id, 0);
    }
    if let Some(dis) = run_v99_hbcdump_pretty(&bytes, "h2_debug_info") {
        assert!(dis.contains("Function<global>"), "dis:\n{dis}");
    }
    if let Some(stdout) = run_v99_hermes(&bytes, "h2_debug_info") {
        assert_eq!(stdout.trim(), "77");
    }
}
#[test]
fn h3_object_literal_method_and_accessor_capture_lex_env_v99() {
    let mut b = MiniIr::new();
    let (_gfid, gbb, _) = b.add_func_abi(
        "global",
        FuncRole::ModuleInit,
        FunctionKind::Function,
        FrameAbi::HERMES_DEFAULT,
        0,
    );
    let (m_fid, m_bb, _) = b.add_func_abi(
        "m",
        FuncRole::Normal,
        FunctionKind::Function,
        FrameAbi::HERMES_DEFAULT,
        0,
    );
    let (g_fid, g_bb, _) = b.add_func_abi(
        "g",
        FuncRole::Normal,
        FunctionKind::Getter,
        FrameAbi::HERMES_DEFAULT,
        0,
    );

    let cap_m = b.emit_val(
        m_bb,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
        2,
    );
    b.emit_void(m_bb, Op::Return { value: Some(cap_m) }, 2);

    let cap_g = b.emit_val(
        g_bb,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
        3,
    );
    let five = b.const_val(g_bb, Const::Int32(5));
    let g_sum = b.emit_val(
        g_bb,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: cap_g,
            rhs: five,
        },
        3,
    );
    b.emit_void(g_bb, Op::Return { value: Some(g_sum) }, 3);

    // Push lexical env (`captured = 37`) via `EnvBase::Current` in `global`, build `{ m, get g }`.
    let _ = b.emit_val(
        gbb,
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 1,
            kind: LexEnvKind::Plain,
        },
        4,
    );
    let v37 = b.const_val(gbb, Const::Int32(37));
    b.emit_void(
        gbb,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            value: v37,
            kind: LexEnvKind::Plain,
        },
        4,
    );
    let k_m_sym = b.m.sym.intern("m");
    let k_g_sym = b.m.sym.intern("g");
    let k_m = b.m.consts.intern(Const::String(k_m_sym));
    let k_g = b.m.consts.intern(Const::String(k_g_sym));
    let v_m = b.m.consts.intern(Const::MethodRef {
        func: m_fid,
        kind: LitMethodKind::Method,
    });
    let v_g = b.m.consts.intern(Const::MethodRef {
        func: g_fid,
        kind: LitMethodKind::Getter,
    });
    let shape = b.m.consts.intern(Const::ObjectLiteral {
        keys: vec![k_m, k_g],
        values: vec![v_m, v_g],
    });
    let obj = b.emit_val(gbb, Op::AllocObject { shape }, 5);
    b.emit_void(gbb, Op::PopLexEnv, 5);
    let m_fn = b.emit_val(
        gbb,
        Op::LoadProp {
            object: obj,
            name: k_m_sym,
        },
        6,
    );
    let r_m = b.emit_val(
        gbb,
        Op::Call {
            callee: m_fn,
            this: Some(obj),
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        6,
    );
    let r_g = b.emit_val(
        gbb,
        Op::LoadProp {
            object: obj,
            name: k_g_sym,
        },
        6,
    );
    let sum = b.emit_val(
        gbb,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: r_m,
            rhs: r_g,
        },
        7,
    );
    b.print_val(gbb, sum, 7);
    b.emit_void(gbb, Op::Return { value: Some(sum) }, 7);

    let (bytes, _) = lower_and_roundtrip(&b.m, &LowerOptions::default());
    if let Some(stdout) = run_v99_hermes(&bytes, "h3_obj_lit_lex") {
        assert_eq!(stdout.trim(), "79");
    }
}

#[test]
fn h4_three_level_class_hierarchy_super_ctor_and_methods_plus_fail_closed_v99() {
    let mut b = MiniIr::new();
    let (_gfid, gbb, _) = b.add_func_abi(
        "global",
        FuncRole::ModuleInit,
        FunctionKind::Function,
        FrameAbi::HERMES_DEFAULT,
        0,
    );

    let sym_a = b.m.sym.intern("a");
    let sym_b = b.m.sym.intern("b");
    let sym_c = b.m.sym.intern("c");
    let sym_m = b.m.sym.intern("m");
    let sym_sm = b.m.sym.intern("sm");
    let sym_tag = b.m.sym.intern("tag");

    // `class A` (`ABC_DEFAULT`: `params[0] = func, params[1] = new.target, params[2] = this`).
    let (a_ctor, ac_bb, ac_p) = b.add_func_abi(
        "A",
        FuncRole::Normal,
        FunctionKind::Constructor,
        FrameAbi::DYNAMIC_DEFAULT,
        0,
    );
    let c1 = b.const_val(ac_bb, Const::Int32(1));
    b.emit_void(
        ac_bb,
        Op::StoreProp {
            object: ac_p[2],
            name: sym_a,
            value: c1,
        },
        2,
    );
    b.emit_void(ac_bb, Op::Return { value: None }, 2);

    let (a_m, am_bb, _) = b.add_func_abi(
        "A_m",
        FuncRole::Normal,
        FunctionKind::Function,
        FrameAbi::DYNAMIC_DEFAULT,
        0,
    );
    let c10 = b.const_val(am_bb, Const::Int32(10));
    b.emit_void(am_bb, Op::Return { value: Some(c10) }, 3);

    let (a_sm, asm_bb, _) = b.add_func_abi(
        "A_sm",
        FuncRole::Normal,
        FunctionKind::Function,
        FrameAbi::DYNAMIC_DEFAULT,
        0,
    );
    let c1_s = b.const_val(asm_bb, Const::Int32(1));
    b.emit_void(asm_bb, Op::Return { value: Some(c1_s) }, 4);
    // `class B extends A`: `super()` via `params[0]`, `super.m() + 20`, `static super.sm() + 2`.
    let (b_ctor, bc_bb, bc_p) = b.add_func_abi(
        "B",
        FuncRole::Normal,
        FunctionKind::Constructor,
        FrameAbi::DYNAMIC_DEFAULT,
        0,
    );
    b.emit_void(
        bc_bb,
        Op::ThrowIfSuperNotCalled {
            value: bc_p[2],
            kind: SuperCheck::Rebind,
        },
        5,
    );
    let b_this = b.emit_val(
        bc_bb,
        Op::Call {
            callee: bc_p[0],
            this: None,
            args: Vec::new(),
            kind: CallKind::Super,
        },
        5,
    );
    let c2 = b.const_val(bc_bb, Const::Int32(2));
    b.emit_void(
        bc_bb,
        Op::StoreProp {
            object: b_this,
            name: sym_b,
            value: c2,
        },
        5,
    );
    b.emit_void(
        bc_bb,
        Op::Return {
            value: Some(b_this),
        },
        5,
    );

    let (b_m, bm_bb, bm_p) = b.add_func_abi(
        "B_m",
        FuncRole::Normal,
        FunctionKind::Function,
        FrameAbi::DYNAMIC_DEFAULT,
        0,
    );
    let sup_am = b.emit_val(
        bm_bb,
        Op::LoadSuper {
            key: SuperKey::Name(sym_m),
            this_value: bm_p[2],
        },
        6,
    );
    let r_am = b.emit_val(
        bm_bb,
        Op::Call {
            callee: sup_am,
            this: Some(bm_p[2]),
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        6,
    );
    let c20 = b.const_val(bm_bb, Const::Int32(20));
    let r_bm = b.emit_val(
        bm_bb,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: r_am,
            rhs: c20,
        },
        6,
    );
    b.emit_void(bm_bb, Op::Return { value: Some(r_bm) }, 6);

    let (b_sm, bsm_bb, bsm_p) = b.add_func_abi(
        "B_sm",
        FuncRole::Normal,
        FunctionKind::Function,
        FrameAbi::DYNAMIC_DEFAULT,
        0,
    );
    let sup_asm = b.emit_val(
        bsm_bb,
        Op::LoadSuper {
            key: SuperKey::Name(sym_sm),
            this_value: bsm_p[2],
        },
        7,
    );
    let r_asm = b.emit_val(
        bsm_bb,
        Op::Call {
            callee: sup_asm,
            this: Some(bsm_p[2]),
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        7,
    );
    let c2_s = b.const_val(bsm_bb, Const::Int32(2));
    let r_bsm = b.emit_val(
        bsm_bb,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: r_asm,
            rhs: c2_s,
        },
        7,
    );
    b.emit_void(bsm_bb, Op::Return { value: Some(r_bsm) }, 7);
    // `class C extends B`: `super()` via `params[0]`, `super.tag = 99`, `super.m() + 30`, `static super.sm() + 4`.
    let (c_ctor, cc_bb, cc_p) = b.add_func_abi(
        "C",
        FuncRole::Normal,
        FunctionKind::Constructor,
        FrameAbi::DYNAMIC_DEFAULT,
        0,
    );
    b.emit_void(
        cc_bb,
        Op::ThrowIfSuperNotCalled {
            value: cc_p[2],
            kind: SuperCheck::Rebind,
        },
        8,
    );
    let c_this = b.emit_val(
        cc_bb,
        Op::Call {
            callee: cc_p[0],
            this: None,
            args: Vec::new(),
            kind: CallKind::Super,
        },
        8,
    );
    let c3 = b.const_val(cc_bb, Const::Int32(3));
    b.emit_void(
        cc_bb,
        Op::StoreProp {
            object: c_this,
            name: sym_c,
            value: c3,
        },
        8,
    );
    b.emit_void(
        cc_bb,
        Op::Return {
            value: Some(c_this),
        },
        8,
    );

    let (c_m, cm_bb, cm_p) = b.add_func_abi(
        "C_m",
        FuncRole::Normal,
        FunctionKind::Function,
        FrameAbi::DYNAMIC_DEFAULT,
        0,
    );
    let c99 = b.const_val(cm_bb, Const::Int32(99));
    b.emit_void(
        cm_bb,
        Op::StoreSuper {
            key: SuperKey::Name(sym_tag),
            this_value: cm_p[2],
            value: c99,
        },
        9,
    );
    let sup_bm = b.emit_val(
        cm_bb,
        Op::LoadSuper {
            key: SuperKey::Name(sym_m),
            this_value: cm_p[2],
        },
        9,
    );
    let r_bm_call = b.emit_val(
        cm_bb,
        Op::Call {
            callee: sup_bm,
            this: Some(cm_p[2]),
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        9,
    );
    let c30 = b.const_val(cm_bb, Const::Int32(30));
    let r_cm = b.emit_val(
        cm_bb,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: r_bm_call,
            rhs: c30,
        },
        9,
    );
    b.emit_void(cm_bb, Op::Return { value: Some(r_cm) }, 9);

    let (c_sm, csm_bb, csm_p) = b.add_func_abi(
        "C_sm",
        FuncRole::Normal,
        FunctionKind::Function,
        FrameAbi::DYNAMIC_DEFAULT,
        0,
    );
    let sup_bsm = b.emit_val(
        csm_bb,
        Op::LoadSuper {
            key: SuperKey::Name(sym_sm),
            this_value: csm_p[2],
        },
        10,
    );
    let r_bsm_call = b.emit_val(
        csm_bb,
        Op::Call {
            callee: sup_bsm,
            this: Some(csm_p[2]),
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        10,
    );
    let c4_s = b.const_val(csm_bb, Const::Int32(4));
    let r_csm = b.emit_val(
        csm_bb,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: r_bsm_call,
            rhs: c4_s,
        },
        10,
    );
    b.emit_void(csm_bb, Op::Return { value: Some(r_csm) }, 10);
    // Recursive `fact(n)` using `Op::LoadFunction`: `n <= 1 ? 1 : n * fact(n - 1)`.
    let (fact_fid, f_entry, fp) = b.add_func_abi(
        "fact",
        FuncRole::Normal,
        FunctionKind::Function,
        FrameAbi::HERMES_DEFAULT,
        1,
    );
    let f_base = b.add_block(fact_fid);
    let f_rec = b.add_block(fact_fid);
    let one_f = b.const_val(f_entry, Const::Int32(1));
    let is_le = b.emit_val(
        f_entry,
        Op::Compare {
            op: CmpOp::LessEq,
            lhs: fp[1],
            rhs: one_f,
        },
        11,
    );
    b.wire(f_entry, f_base);
    b.wire(f_entry, f_rec);
    b.emit_void(
        f_entry,
        Op::CondBranch {
            cond: is_le,
            true_dest: f_base,
            false_dest: f_rec,
        },
        11,
    );
    b.emit_void(f_base, Op::Return { value: Some(one_f) }, 11);
    let self_fn = b.emit_val(f_rec, Op::LoadFunction, 12);
    let n_sub_1 = b.emit_val(
        f_rec,
        Op::BinaryOp {
            op: BinOp::Sub,
            lhs: fp[1],
            rhs: one_f,
        },
        12,
    );
    let sub_fact = b.emit_val(
        f_rec,
        Op::Call {
            callee: self_fn,
            this: None,
            args: vec![n_sub_1],
            kind: CallKind::Direct,
        },
        12,
    );
    let prod = b.emit_val(
        f_rec,
        Op::BinaryOp {
            op: BinOp::Mul,
            lhs: fp[1],
            rhs: sub_fact,
        },
        12,
    );
    b.emit_void(f_rec, Op::Return { value: Some(prod) }, 12);

    // Emit `DefineClass` for `A`, `B`, `C` in `global`.
    let make_cls_members = |b: &mut MiniIr, m_fid: FuncId, sm_fid: FuncId| {
        let km = b.m.consts.intern(Const::String(sym_m));
        let ksm = b.m.consts.intern(Const::String(sym_sm));
        let vm = b.m.consts.intern(Const::method_ref(m_fid));
        let vsm = b.m.consts.intern(Const::method_ref(sm_fid));
        b.m.consts
            .intern(Const::ArrayLiteral(vec![km, vm, ksm, vsm]))
    };
    let attrs = vec![
        MemberAttrs {
            is_static: false,
            kind: FunctionKind::Function,
        },
        MemberAttrs {
            is_static: true,
            kind: FunctionKind::Function,
        },
    ];
    let a_mem = make_cls_members(&mut b, a_m, a_sm);
    let cls_a = b.emit_val(
        gbb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: a_ctor,
            heritage: None,
            members: a_mem,
            count: 2,
            member_attrs: attrs.clone(),
        })),
        13,
    );

    let b_mem = make_cls_members(&mut b, b_m, b_sm);
    let cls_b = b.emit_val(
        gbb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: b_ctor,
            heritage: Some(cls_a),
            members: b_mem,
            count: 2,
            member_attrs: attrs.clone(),
        })),
        14,
    );
    let c_mem = make_cls_members(&mut b, c_m, c_sm);
    let cls_c = b.emit_val(
        gbb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: c_ctor,
            heritage: Some(cls_b),
            members: c_mem,
            count: 2,
            member_attrs: attrs,
        })),
        15,
    );
    let c_inst = b.emit_val(
        gbb,
        Op::Call {
            callee: cls_c,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        16,
    );
    let va = b.emit_val(
        gbb,
        Op::LoadProp {
            object: c_inst,
            name: sym_a,
        },
        17,
    );
    let vb = b.emit_val(
        gbb,
        Op::LoadProp {
            object: c_inst,
            name: sym_b,
        },
        17,
    );
    let vc = b.emit_val(
        gbb,
        Op::LoadProp {
            object: c_inst,
            name: sym_c,
        },
        17,
    );
    let vab = b.emit_val(
        gbb,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: va,
            rhs: vb,
        },
        17,
    );
    let vabc = b.emit_val(
        gbb,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: vab,
            rhs: vc,
        },
        17,
    );
    b.print_val(gbb, vabc, 17);

    let m_fn = b.emit_val(
        gbb,
        Op::LoadProp {
            object: c_inst,
            name: sym_m,
        },
        18,
    );
    let m_res = b.emit_val(
        gbb,
        Op::Call {
            callee: m_fn,
            this: Some(c_inst),
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        18,
    );
    b.print_val(gbb, m_res, 18);

    let vtag = b.emit_val(
        gbb,
        Op::LoadProp {
            object: c_inst,
            name: sym_tag,
        },
        19,
    );
    b.print_val(gbb, vtag, 19);

    let sm_fn = b.emit_val(
        gbb,
        Op::LoadProp {
            object: cls_c,
            name: sym_sm,
        },
        20,
    );
    let sm_res = b.emit_val(
        gbb,
        Op::Call {
            callee: sm_fn,
            this: Some(cls_c),
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        20,
    );
    b.print_val(gbb, sm_res, 20);

    let fact_def = b.emit_val(
        gbb,
        Op::DefineFunc {
            body: fact_fid,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        21,
    );
    let fact_cls = b.emit_val(gbb, Op::AllocClosure { func: fact_def }, 21);
    let n5 = b.const_val(gbb, Const::Int32(5));
    let f5 = b.emit_val(
        gbb,
        Op::Call {
            callee: fact_cls,
            this: None,
            args: vec![n5],
            kind: CallKind::Direct,
        },
        21,
    );
    b.print_val(gbb, f5, 21);
    b.emit_void(gbb, Op::Return { value: Some(f5) }, 22);

    let (bytes, _) = lower_and_roundtrip(&b.m, &LowerOptions::default());
    if let Some(stdout) = run_v99_hermes(&bytes, "h4_3level") {
        assert_eq!(stdout.trim(), "6\n60\n99\n7\n120");
    }
}

#[test]
fn h4_fail_closed_unbound_super_and_load_function() {
    // 1) Orphan `Op::LoadSuper` in `global`.
    {
        let mut b = MiniIr::new();
        let (_gfid, gbb, gp) = b.add_func_abi(
            "global",
            FuncRole::ModuleInit,
            FunctionKind::Function,
            FrameAbi::HERMES_DEFAULT,
            0,
        );
        let k = b.m.sym.intern("x");
        let v = b.emit_val(
            gbb,
            Op::LoadSuper {
                key: SuperKey::Name(k),
                this_value: gp[0],
            },
            1,
        );
        b.emit_void(gbb, Op::Return { value: Some(v) }, 1);
        assert!(verify_module(&b.m).is_ok());
        assert!(matches!(
            lower_to_hbc_v99(&b.m),
            Err(LowerError::UnsupportedInstruction { .. })
        ));
    }

    // 2) Orphan `Op::LoadSuper` in a plain non-method `DefineFunc` closure.
    {
        let mut b = MiniIr::new();
        let (_gfid, gbb, _) = b.add_func_abi(
            "global",
            FuncRole::ModuleInit,
            FunctionKind::Function,
            FrameAbi::HERMES_DEFAULT,
            0,
        );
        let (fn_id, fbb, fp) = b.add_func_abi(
            "plain_fn",
            FuncRole::Normal,
            FunctionKind::Function,
            FrameAbi::HERMES_DEFAULT,
            0,
        );
        let k = b.m.sym.intern("x");
        let sv = b.emit_val(
            fbb,
            Op::LoadSuper {
                key: SuperKey::Name(k),
                this_value: fp[0],
            },
            2,
        );
        b.emit_void(fbb, Op::Return { value: Some(sv) }, 2);
        let fdef = b.emit_val(
            gbb,
            Op::DefineFunc {
                body: fn_id,
                env: EnvBase::Current,
                captures: Vec::new(),
                length: 0,
            },
            3,
        );
        b.emit_void(gbb, Op::Return { value: Some(fdef) }, 3);
        assert!(verify_module(&b.m).is_ok());
        assert!(matches!(
            lower_to_hbc_v99(&b.m),
            Err(LowerError::UnsupportedInstruction { .. })
        ));
    }

    // 3) Orphan *used* `Op::LoadFunction` in `global`.
    {
        let mut b = MiniIr::new();
        let (_gfid, gbb, _) = b.add_func_abi(
            "global",
            FuncRole::ModuleInit,
            FunctionKind::Function,
            FrameAbi::HERMES_DEFAULT,
            0,
        );
        let lf = b.emit_val(gbb, Op::LoadFunction, 1);
        b.emit_void(gbb, Op::Return { value: Some(lf) }, 1);
        assert!(verify_module(&b.m).is_ok());
        assert!(matches!(
            lower_to_hbc_v99(&b.m),
            Err(LowerError::UnsupportedInstruction { .. })
        ));
    }

    // 4) `Op::Call { callee: undef, kind: CallKind::Super, .. }`.
    {
        let mut b = MiniIr::new();
        let (_gfid, gbb, _) = b.add_func_abi(
            "global",
            FuncRole::ModuleInit,
            FunctionKind::Function,
            FrameAbi::HERMES_DEFAULT,
            0,
        );
        let undef = b.const_val(gbb, Const::Undefined);
        let res = b.emit_val(
            gbb,
            Op::Call {
                callee: undef,
                this: None,
                args: Vec::new(),
                kind: CallKind::Super,
            },
            1,
        );
        b.emit_void(gbb, Op::Return { value: Some(res) }, 1);
        assert!(verify_module(&b.m).is_ok());
        assert!(matches!(
            lower_to_hbc_v99(&b.m),
            Err(LowerError::UnsupportedInstruction { .. })
        ));
    }
}
