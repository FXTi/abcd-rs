//! Shared IR helpers for Wave 11 OHOS lifecycle & `PickerUIExtensionAbility` tests.

use super::*;

pub(crate) fn add_fn_in(
    m: &mut Module,
    cid: ClassId,
    name: &str,
    kind: FunctionKind,
    n_params: usize,
) -> (FuncId, BlockId) {
    let sym = m.sym.intern(name);
    let fid = FuncId::new(m.functions.len() as u32);
    let mut fd = FunctionData::new(cid, sym, kind);
    fd.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
    if name == "func_main_0" {
        fd.role = FuncRole::ModuleInit;
        if let Some(mrid) = m.classes[cid.index()].module_record
            && let Some(rec) = m.module_record_mut(mrid)
        {
            rec.entry_func = Some(fid);
        }
    } else if name == "<cctor>" {
        fd.role = FuncRole::ClassStaticInit;
    } else if name == "__erek_ohos_harness__" {
        fd.role = FuncRole::SyntheticHarness;
    }
    for i in 0..n_params {
        let pv = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::Param(i as u16),
            ty: Ty::Any,
        });
        fd.params.push(pv);
    }
    let bid = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    fd.blocks.push(bid);
    m.functions.push(fd);
    m.classes[cid.index()].methods.push(fid);
    (fid, bid)
}

pub(crate) fn add_block(m: &mut Module, fid: FuncId) -> BlockId {
    let bid = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    m.functions[fid.index()].blocks.push(bid);
    bid
}

pub(crate) fn link_normal(m: &mut Module, from: BlockId, to: BlockId) {
    m.blocks[to.index()].preds.push(Edge {
        from,
        kind: EdgeKind::Normal,
    });
}

pub(crate) fn push_op(m: &mut Module, bid: BlockId, op: Op, has_res: bool) -> (InstId, ValueId) {
    let iid = InstId::new(m.insts.len() as u32);
    let res = if has_res {
        let v = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::Inst(iid),
            ty: Ty::Any,
        });
        Some(v)
    } else {
        None
    };
    m.insts.push(Inst {
        op,
        result: res,
        block: bid,
        loc: None,
    });
    m.blocks[bid.index()].insts.push(iid);
    (iid, res.unwrap_or(ValueId::new(0)))
}

pub(crate) fn load_const(m: &mut Module, bid: BlockId, cid: ConstId) -> ValueId {
    push_op(m, bid, Op::LoadConst(cid), true).1
}

pub(crate) fn get_global(m: &mut Module, bid: BlockId, name: Sym) -> ValueId {
    push_op(
        m,
        bid,
        Op::TryGetGlobal {
            name,
            default: None,
        },
        true,
    )
    .1
}

pub(crate) fn load_prop(m: &mut Module, bid: BlockId, object: ValueId, name: Sym) -> ValueId {
    push_op(m, bid, Op::LoadProp { object, name }, true).1
}

pub(crate) fn store_prop(
    m: &mut Module,
    bid: BlockId,
    object: ValueId,
    name: Sym,
    value: ValueId,
) -> InstId {
    push_op(
        m,
        bid,
        Op::StoreProp {
            object,
            name,
            value,
        },
        false,
    )
    .0
}

pub(crate) fn call_method(
    m: &mut Module,
    bid: BlockId,
    recv: ValueId,
    method: Sym,
    args: Vec<ValueId>,
    has_res: bool,
) -> (InstId, ValueId) {
    let callee = load_prop(m, bid, recv, method);
    push_op(
        m,
        bid,
        Op::Call {
            callee,
            this: Some(recv),
            args,
            kind: CallKind::Dynamic,
        },
        has_res,
    )
}

pub(crate) fn call_sink(m: &mut Module, bid: BlockId, sink_sym: Sym, arg: ValueId) {
    let f = get_global(m, bid, sink_sym);
    let _ = push_op(
        m,
        bid,
        Op::Call {
            callee: f,
            this: None,
            args: vec![arg],
            kind: CallKind::Direct,
        },
        false,
    );
}

pub(crate) fn ret_none(m: &mut Module, bid: BlockId) {
    let _ = push_op(m, bid, Op::Return { value: None }, false);
}
