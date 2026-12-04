//! Shared IR arena and CFG builder helpers for `erek-ir` integration tests.

use erek_ir::{
    Block, BlockId, Catch, ClassData, ClassId, Edge, EdgeKind, FuncId, FunctionData, FunctionKind,
    Inst, InstId, Module, Op, TryRegion, Ty, Value, ValueDef, ValueId,
};

pub(crate) fn mk_module() -> Module {
    let mut m = Module::new();
    let desc = m.sym.intern("Ltest;");
    m.classes.push(ClassData::new(desc, desc));
    m
}

pub(crate) fn add_func(m: &mut Module) -> FuncId {
    let name = m.sym.intern("f");
    let id = FuncId::new(m.functions.len() as u32);
    m.functions.push(FunctionData::new(
        ClassId::new(0),
        name,
        FunctionKind::Function,
    ));
    m.classes[0].methods.push(id);
    add_block(m, id);
    id
}

pub(crate) fn add_block(m: &mut Module, f: FuncId) -> BlockId {
    let id = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    m.func_mut(f).unwrap().blocks.push(id);
    id
}

pub(crate) fn emit(m: &mut Module, b: BlockId, op: Op, ty: Ty) -> ValueId {
    assert!(op.has_result());
    let inst = InstId::new(m.insts.len() as u32);
    let val = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::Inst(inst),
        ty,
    });
    m.insts.push(Inst {
        op,
        result: Some(val),
        block: b,
        loc: None,
    });
    m.block_mut(b).unwrap().insts.push(inst);
    val
}

pub(crate) fn emit_void(m: &mut Module, b: BlockId, op: Op) -> InstId {
    assert!(!op.has_result());
    let inst = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op,
        result: None,
        block: b,
        loc: None,
    });
    m.block_mut(b).unwrap().insts.push(inst);
    inst
}

pub(crate) fn add_param(m: &mut Module, f: FuncId, idx: u16, ty: Ty) -> ValueId {
    let val = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::Param(idx),
        ty,
    });
    m.func_mut(f).unwrap().params.push(val);
    val
}

pub(crate) fn add_exc_param(m: &mut Module, h: BlockId) -> ValueId {
    let val = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::ExceptionParam(h),
        ty: Ty::Any,
    });
    val
}

pub(crate) fn link(m: &mut Module, from: BlockId, to: BlockId, kind: EdgeKind) {
    m.block_mut(to).unwrap().preds.push(Edge { from, kind });
}

pub(crate) fn add_try(
    m: &mut Module,
    f: FuncId,
    protected: Vec<BlockId>,
    handler: BlockId,
    exc: ValueId,
) {
    for &p in &protected {
        link(m, p, handler, EdgeKind::Exceptional);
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
