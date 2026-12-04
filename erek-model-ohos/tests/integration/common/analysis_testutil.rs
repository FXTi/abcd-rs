#![allow(
    dead_code,
    reason = "shared analysis test builder utilities included across multiple test binaries"
)]
//! Hand-built module scaffolding for unit tests (mirrors the
//! `erek-ir::verify` test builders; no production builder exists).
//!
//! Every helper keeps the IR invariants the verifier checks: blocks get
//! terminators, results are wired to `ValueDef::Inst`, and CFG edges are
//! recorded on the successor side (`link` / `add_try`).

use erek_ir::consts::Const;
use erek_ir::function::{Block, Catch, FunctionData, Inst, TryRegion, Value};
use erek_ir::module::{ClassData, FuncRole, FunctionKind};
use erek_ir::op::BinOp;
use erek_ir::ty::Ty;
use erek_ir::{
    BlockId, ClassId, ConstId, Edge, EdgeKind, FuncId, InstId, Module, Op, Sym, ValueDef, ValueId,
};

/// A module with one empty class record (the function home).
pub fn mk_module() -> Module {
    let mut m = Module::new();
    let name = m.sym.intern("Ltest;");
    m.classes.push(ClassData::new(name, name));
    m
}

/// A fresh function with one (entry) block, wired into class 0.
pub fn add_func(m: &mut Module) -> FuncId {
    add_func_named(m, "f")
}

/// A fresh named function with one (entry) block, wired into class 0.
pub fn add_func_named(m: &mut Module, name: &str) -> FuncId {
    let role = match name {
        "func_main_0" => FuncRole::ModuleInit,
        "<cctor>" => FuncRole::ClassStaticInit,
        _ => FuncRole::Normal,
    };
    let name = m.sym.intern(name);
    let id = FuncId::new(m.functions.len() as u32);
    let mut fd = FunctionData::new(ClassId::new(0), name, FunctionKind::Function);
    fd.role = role;
    m.functions.push(fd);
    m.classes[0].methods.push(id);
    add_block(m, id); // entry
    id
}

/// A fresh empty block appended to `f`.
pub fn add_block(m: &mut Module, f: FuncId) -> BlockId {
    let id = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    m.func_mut(f).unwrap().blocks.push(id);
    id
}

/// Append an instruction without wiring a result.
pub fn push_inst(m: &mut Module, b: BlockId, op: Op) -> InstId {
    let id = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op,
        result: None,
        block: b,
        loc: None,
    });
    m.block_mut(b).unwrap().insts.push(id);
    id
}

/// Append an op that produces a value; returns the result value.
pub fn emit(m: &mut Module, b: BlockId, op: Op) -> ValueId {
    assert!(op.has_result());
    let inst = push_inst(m, b, op);
    let val = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::Inst(inst),
        ty: Ty::Any,
    });
    m.inst_mut(inst).unwrap().result = Some(val);
    val
}

/// Append an op that produces no value; returns the instruction.
pub fn emit_void(m: &mut Module, b: BlockId, op: Op) -> InstId {
    assert!(!op.has_result());
    push_inst(m, b, op)
}

/// Append a parameter value (`params[0]` = `this` by convention).
pub fn add_param(m: &mut Module, f: FuncId, idx: u16) -> ValueId {
    let val = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::Param(idx),
        ty: Ty::Any,
    });
    m.func_mut(f).unwrap().params.push(val);
    val
}

/// Append the exception-parameter value delivered at a handler entry.
pub fn add_exception_param(m: &mut Module, handler: BlockId) -> ValueId {
    let val = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::ExceptionParam(handler),
        ty: Ty::Any,
    });
    val
}

/// Record a Normal edge (on the successor side, as the IR stores them).
pub fn link(m: &mut Module, from: BlockId, to: BlockId) {
    m.block_mut(to).unwrap().preds.push(Edge {
        from,
        kind: EdgeKind::Normal,
    });
}

/// Record an Exceptional edge.
pub fn link_exc(m: &mut Module, from: BlockId, to: BlockId) {
    m.block_mut(to).unwrap().preds.push(Edge {
        from,
        kind: EdgeKind::Exceptional,
    });
}

/// Add a try region protecting `protected` with a single catch-all handler.
pub fn add_try(m: &mut Module, f: FuncId, protected: Vec<BlockId>, handler: BlockId, exc: ValueId) {
    for &p in &protected {
        link_exc(m, p, handler);
    }
    m.func_mut(f).unwrap().try_regions.push(TryRegion {
        protected,
        catches: vec![Catch {
            handler,
            exception: exc,
            type_class: None,
        }],
    });
}

/// The entry block of `f`.
pub fn entry_of(m: &Module, f: FuncId) -> BlockId {
    m.func(f).unwrap().blocks[0]
}

/// `lhs + rhs`.
pub fn add(m: &mut Module, b: BlockId, l: ValueId, r: ValueId) -> ValueId {
    emit(
        m,
        b,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: l,
            rhs: r,
        },
    )
}

/// A number literal load.
pub fn load_number(m: &mut Module, b: BlockId, x: f64) -> ValueId {
    let c = m.consts.push(Const::number(x));
    emit(m, b, Op::LoadConst(c))
}

/// A string literal load; returns the value.
pub fn load_string(m: &mut Module, b: BlockId, s: &str) -> ValueId {
    let sym = m.sym.intern(s);
    let c = m.consts.push(Const::String(sym));
    emit(m, b, Op::LoadConst(c))
}

/// A `Const::MethodRef` load (function value as a pooled constant).
pub fn load_method_ref(m: &mut Module, b: BlockId, func: FuncId) -> ValueId {
    let c = m.consts.push(Const::method_ref(func));
    emit(m, b, Op::LoadConst(c))
}

/// Intern a name.
pub fn intern(m: &mut Module, s: &str) -> Sym {
    m.sym.intern(s)
}

/// An `AllocObject` site.
pub fn alloc_object(m: &mut Module, b: BlockId) -> ValueId {
    let shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    emit(m, b, Op::AllocObject { shape })
}

/// An `AllocArray` site (empty array).
pub fn alloc_array(m: &mut Module, b: BlockId) -> ValueId {
    emit(m, b, Op::AllocArray { shape: None })
}

/// Attach an [`erek_ir::EsModule`] record to an existing `ClassId` on `m`.
pub fn set_class_es_module(m: &mut Module, cid: ClassId, esm: erek_ir::EsModule) {
    let name = m.classes[cid.index()].name;
    m.classes[cid.index()].role = erek_ir::ClassRole::ModuleRecord;
    if let Some(mrid) = m.classes[cid.index()].module_record {
        m.module_records[mrid.index()].kind = erek_ir::ModuleRecordKind::Esm(esm);
    } else {
        let _ = m.add_module_record(erek_ir::ModuleRecord {
            name,
            owner_class: Some(cid),
            entry_func: None,
            kind: erek_ir::ModuleRecordKind::Esm(esm),
        });
    }
}

/// A `Const::Undefined` value (entry-defined).
pub fn const_undefined(m: &mut Module) -> ValueId {
    let c: ConstId = m.consts.push(Const::Undefined);
    let val = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::Const(c),
        ty: Ty::Any,
    });
    val
}
