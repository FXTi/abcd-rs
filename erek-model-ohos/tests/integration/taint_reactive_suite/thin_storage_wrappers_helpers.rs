//! Shared scaffolding for thin `StorageUtil` wrapper specialization tests.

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
        fd.role = erek_ir::FuncRole::ModuleInit;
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

pub(crate) fn push_op(m: &mut Module, bid: BlockId, op: Op, with_res: bool) -> (InstId, ValueId) {
    let iid = InstId::new(m.insts.len() as u32);
    let rv = if with_res {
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
        result: rv,
        block: bid,
        loc: None,
    });
    m.blocks[bid.index()].insts.push(iid);
    (iid, rv.unwrap_or(ValueId::new(0)))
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

pub(crate) fn load_const(m: &mut Module, bid: BlockId, cid: ConstId) -> ValueId {
    push_op(m, bid, Op::LoadConst(cid), true).1
}

pub(crate) fn load_prop(m: &mut Module, bid: BlockId, object: ValueId, name: Sym) -> ValueId {
    push_op(m, bid, Op::LoadProp { object, name }, true).1
}

pub(crate) fn store_prop(m: &mut Module, bid: BlockId, object: ValueId, name: Sym, value: ValueId) {
    let _ = push_op(
        m,
        bid,
        Op::StoreProp {
            object,
            name,
            value,
        },
        false,
    );
}

pub(crate) fn call_sink(m: &mut Module, bid: BlockId, sink_sym: Sym, arg: ValueId) {
    let callee = get_global(m, bid, sink_sym);
    let _ = push_op(
        m,
        bid,
        Op::Call {
            callee,
            this: None,
            args: vec![arg],
            kind: CallKind::Direct,
        },
        false,
    );
}

pub(crate) fn call_method(
    m: &mut Module,
    bid: BlockId,
    recv: ValueId,
    method: Sym,
    args: Vec<ValueId>,
    with_res: bool,
) -> ValueId {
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
        with_res,
    )
    .1
}

pub(crate) fn ret_none(m: &mut Module, bid: BlockId) {
    let _ = push_op(m, bid, Op::Return { value: None }, false);
}

pub(crate) fn build_storage_or_consume_view(
    m: &mut Module,
    cid: ClassId,
    prefix: &str,
    is_consume: bool,
    make_key: impl FnOnce(&mut Module, BlockId) -> ValueId,
    sink_sym: Sym,
) -> (FuncId, ConstId) {
    let s_val = m.sym.intern("val");
    let s_bval = m.sym.intern("__val");
    let s_get = m.sym.intern("get");
    let s_create_link = m.sym.intern("createStorageLink");
    let s_init_consume = m.sym.intern("initializeConsume");
    let s_rerender = m.sym.intern("rerender");
    let s_empty = m.sym.intern("");
    let c_empty_str = m.consts.push(Const::String(s_empty));
    let c_undef = m.consts.push(Const::Undefined);

    let (f_ctor, b_ctor) = add_fn_in(
        m,
        cid,
        &format!("{prefix}_ctor"),
        FunctionKind::Constructor,
        3,
    );
    let p_ctor_this = m.functions[f_ctor.index()].params[2];
    let v_key = make_key(m, b_ctor);
    let v_wrapper = if is_consume {
        let v_u = load_const(m, b_ctor, c_undef);
        call_method(
            m,
            b_ctor,
            p_ctor_this,
            s_init_consume,
            vec![v_u, v_key],
            true,
        )
    } else {
        let v_init = load_const(m, b_ctor, c_empty_str);
        call_method(
            m,
            b_ctor,
            p_ctor_this,
            s_create_link,
            vec![v_key, v_init],
            true,
        )
    };
    store_prop(m, b_ctor, p_ctor_this, s_bval, v_wrapper);
    let _ = push_op(
        m,
        b_ctor,
        Op::Return {
            value: Some(p_ctor_this),
        },
        false,
    );

    let (f_getter, b_get) = add_fn_in(
        m,
        cid,
        &format!("{prefix}_get_val"),
        FunctionKind::Getter,
        3,
    );
    let p_get_this = m.functions[f_getter.index()].params[2];
    let v_bw = load_prop(m, b_get, p_get_this, s_bval);
    let v_got = call_method(m, b_get, v_bw, s_get, Vec::new(), true);
    let _ = push_op(m, b_get, Op::Return { value: Some(v_got) }, false);

    let (f_rerender, b_rr) = add_fn_in(
        m,
        cid,
        &format!("{prefix}_rerender"),
        FunctionKind::Function,
        3,
    );
    let p_rr_this = m.functions[f_rerender.index()].params[2];
    let v_read = load_prop(m, b_rr, p_rr_this, s_val);
    call_sink(m, b_rr, sink_sym, v_read);
    ret_none(m, b_rr);

    let c_val_n = m.consts.push(Const::String(s_val));
    let c_val_g = m.consts.push(Const::MethodRef {
        func: f_getter,
        kind: LitMethodKind::Getter,
    });
    let c_rr_n = m.consts.push(Const::String(s_rerender));
    let c_rr_m = m.consts.push(Const::method_ref(f_rerender));
    let c_cnt2 = m.consts.push(Const::Int32(2));
    let members = m
        .consts
        .push_array(vec![c_val_n, c_val_g, c_rr_n, c_rr_m, c_cnt2]);
    (f_ctor, members)
}

pub(crate) fn build_storage_util_methods(
    m: &mut Module,
    cid: ClassId,
) -> (FuncId, FuncId, ConstId) {
    let s_app_storage = m.sym.intern("AppStorage");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let c_undef = m.consts.push(Const::Undefined);

    let (f_util_ctor, b_uctor) = add_fn_in(m, cid, "StorageUtil", FunctionKind::Constructor, 3);
    let p_uc_this = m.functions[f_util_ctor.index()].params[2];
    let _ = push_op(
        m,
        b_uctor,
        Op::Return {
            value: Some(p_uc_this),
        },
        false,
    );

    // `static setOrCreate(key, val) { AppStorage.setOrCreate(key, val); }`
    let (f_soc, b_soc) = add_fn_in(m, cid, "StorageUtil_setOrCreate", FunctionKind::Function, 5);
    let p_soc_key = m.functions[f_soc.index()].params[3];
    let p_soc_val = m.functions[f_soc.index()].params[4];
    let v_as_w = get_global(m, b_soc, s_app_storage);
    let _ = call_method(
        m,
        b_soc,
        v_as_w,
        s_set_or_create,
        vec![p_soc_key, p_soc_val],
        false,
    );
    ret_none(m, b_soc);

    // `static get(key, defaultVal) { const r = AppStorage.get(key); return r !== undefined ? r : defaultVal; }`
    let (f_get, b_get_entry) = add_fn_in(m, cid, "StorageUtil_get", FunctionKind::Function, 5);
    let p_get_key = m.functions[f_get.index()].params[3];
    let p_get_def = m.functions[f_get.index()].params[4];
    let b_ret_got = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    let b_ret_def = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    let b_join = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    m.functions[f_get.index()]
        .blocks
        .extend([b_ret_got, b_ret_def, b_join]);

    let v_as_r = get_global(m, b_get_entry, s_app_storage);
    let v_got = call_method(m, b_get_entry, v_as_r, s_get, vec![p_get_key], true);
    let v_undef = load_const(m, b_get_entry, c_undef);
    let (_, v_cmp) = push_op(
        m,
        b_get_entry,
        Op::Compare {
            op: erek_ir::op::CmpOp::StrictNotEq,
            lhs: v_got,
            rhs: v_undef,
        },
        true,
    );
    let _ = push_op(
        m,
        b_get_entry,
        Op::CondBranch {
            cond: v_cmp,
            true_dest: b_ret_got,
            false_dest: b_ret_def,
        },
        false,
    );
    m.blocks[b_ret_got.index()].preds = vec![Edge {
        from: b_get_entry,
        kind: EdgeKind::Normal,
    }];
    m.blocks[b_ret_def.index()].preds = vec![Edge {
        from: b_get_entry,
        kind: EdgeKind::Normal,
    }];
    m.blocks[b_join.index()].preds = vec![
        Edge {
            from: b_ret_got,
            kind: EdgeKind::Normal,
        },
        Edge {
            from: b_ret_def,
            kind: EdgeKind::Normal,
        },
    ];
    let _ = push_op(m, b_ret_got, Op::Branch { dest: b_join }, false);
    let _ = push_op(m, b_ret_def, Op::Branch { dest: b_join }, false);
    let (_, v_ret_phi) = push_op(
        m,
        b_join,
        Op::Phi {
            entries: vec![
                (
                    Edge {
                        from: b_ret_got,
                        kind: EdgeKind::Normal,
                    },
                    v_got,
                ),
                (
                    Edge {
                        from: b_ret_def,
                        kind: EdgeKind::Normal,
                    },
                    p_get_def,
                ),
            ],
        },
        true,
    );
    let _ = push_op(
        m,
        b_join,
        Op::Return {
            value: Some(v_ret_phi),
        },
        false,
    );

    let c_soc_n = m.consts.push(Const::String(s_set_or_create));
    let c_soc_m = m.consts.push(Const::method_ref(f_soc));
    let c_get_n = m.consts.push(Const::String(s_get));
    let c_get_m = m.consts.push(Const::method_ref(f_get));
    let c_cnt0 = m.consts.push(Const::Int32(0));
    let util_members = m
        .consts
        .push_array(vec![c_soc_n, c_soc_m, c_get_n, c_get_m, c_cnt0]);
    (f_util_ctor, f_soc, util_members)
}

pub(crate) fn add_block(m: &mut Module, fid: FuncId) -> BlockId {
    let bid = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    m.functions[fid.index()].blocks.push(bid);
    bid
}

pub(crate) fn link_edge(m: &mut Module, from: BlockId, to: BlockId, kind: EdgeKind) {
    m.blocks[to.index()].preds.push(Edge { from, kind });
}
