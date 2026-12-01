use erek_analysis::dataflow::heap::{FieldChain, FieldKey, Rung0AliasOracle};
use erek_analysis::dataflow::ifds::IfdsProblem;
use erek_ir::{CallKind, Const, Edge, EdgeKind, ValueDef};

use super::*;
use crate::fact::{TaintBase, TaintFact, UNCAUGHT_EXCEPTION_VALUE};
use erek_ir::function::{Block, FunctionData, Inst, Value};
use erek_ir::module::{ClassData, FunctionKind, Modifiers};
use erek_ir::ty::Ty;

#[test]
fn func_bitset_and_lazy_liveness_and_global_reader_index_work_across_boundaries() {
    let mut bs = FuncBitSet::new(131);
    for &idx in &[0usize, 1, 63, 64, 65, 127, 128, 130] {
        assert!(!bs.get(idx));
        assert!(bs.set(idx));
        assert!(!bs.set(idx));
        assert!(bs.get(idx));
    }
    assert!(!bs.get(62));
    assert!(!bs.get(500));

    let all = FuncBitSet::new_all_set(66);
    assert!(all.get(0) && all.get(63) && all.get(65));
    assert!(!all.get(66) && !all.get(127) && !all.get(200));

    // Build >65 functions so `GlobalReaderIndex` and `LocalLiveness` exercise
    // multi-word `FuncBitSet` cones and both `Dense` and `Sparse` `InstLocMap`s.
    let mut m = Module::new();
    let d_glob = m.sym.intern("L_GLOBAL;");
    let n_glob = m.sym.intern("_GLOBAL");
    let cid = ClassId::new(0);
    m.classes.push(ClassData::new(d_glob, n_glob));

    let mut fids = Vec::new();
    for i in 0..70 {
        let name = format!("f_{i}");
        let sym = m.sym.intern(&name);
        let fid = FuncId::new(m.functions.len() as u32);
        let mut fd = FunctionData::new(cid, sym, FunctionKind::Function);
        fd.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
        let bid = BlockId::new(m.blocks.len() as u32);
        m.blocks.push(Block::default());
        fd.blocks.push(bid);
        m.functions.push(fd);
        m.classes[0].methods.push(fid);
        fids.push((fid, bid));
    }

    // `f_0`: first instruction at InstId(0); we will append another instruction to `f_0`
    // after populating `f_1..f_69` so `f_0` exercises `InstLocMap::Sparse`!
    let g_sym = m.sym.intern("SHARED_G");
    let v0 = ValueId::new(m.values.len() as u32);
    let i0 = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::TryGetGlobal {
            name: g_sym,
            default: None,
        },
        result: Some(v0),
        block: fids[0].1,
        loc: None,
    });
    m.values.push(Value {
        def: ValueDef::Inst(i0),
        ty: Ty::Any,
    });
    m.blocks[fids[0].1.index()].insts.push(i0);

    for &(_, bid) in &fids[1..68] {
        let ri = InstId::new(m.insts.len() as u32);
        m.insts.push(Inst {
            op: Op::Return { value: None },
            result: None,
            block: bid,
            loc: None,
        });
        m.blocks[bid.index()].insts.push(ri);
    }

    // `f_68`: reads `globalThis.SHARED_G`.
    let go_v = ValueId::new(m.values.len() as u32);
    let go_i = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::LoadGlobalObject,
        result: Some(go_v),
        block: fids[68].1,
        loc: None,
    });
    m.values.push(Value {
        def: ValueDef::Inst(go_i),
        ty: Ty::Any,
    });
    m.blocks[fids[68].1.index()].insts.push(go_i);
    let gp_v = ValueId::new(m.values.len() as u32);
    let gp_i = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::LoadProp {
            object: go_v,
            name: g_sym,
        },
        result: Some(gp_v),
        block: fids[68].1,
        loc: None,
    });
    m.values.push(Value {
        def: ValueDef::Inst(gp_i),
        ty: Ty::Any,
    });
    m.blocks[fids[68].1.index()].insts.push(gp_i);
    let r68 = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::Return { value: Some(gp_v) },
        result: None,
        block: fids[68].1,
        loc: None,
    });
    m.blocks[fids[68].1.index()].insts.push(r68);

    // `f_69`: dynamic global reader (`globalThis[idx]`).
    let go2_v = ValueId::new(m.values.len() as u32);
    let go2_i = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::LoadGlobalObject,
        result: Some(go2_v),
        block: fids[69].1,
        loc: None,
    });
    m.values.push(Value {
        def: ValueDef::Inst(go2_i),
        ty: Ty::Any,
    });
    m.blocks[fids[69].1.index()].insts.push(go2_i);
    let idx_cid = m.consts.push(Const::Int32(0));
    let idx_v = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::Const(idx_cid),
        ty: Ty::Any,
    });
    let dyn_v = ValueId::new(m.values.len() as u32);
    let dyn_i = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::LoadPropIdx {
            object: go2_v,
            index: idx_v,
        },
        result: Some(dyn_v),
        block: fids[69].1,
        loc: None,
    });
    m.values.push(Value {
        def: ValueDef::Inst(dyn_i),
        ty: Ty::Any,
    });
    m.blocks[fids[69].1.index()].insts.push(dyn_i);
    let r69 = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::Return { value: Some(dyn_v) },
        result: None,
        block: fids[69].1,
        loc: None,
    });
    m.blocks[fids[69].1.index()].insts.push(r69);

    // Append trailing `Return(v0)` to `f_0` so `f_0`'s instructions span `0..>70` (`Sparse`).
    let r0 = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::Return { value: Some(v0) },
        result: None,
        block: fids[0].1,
        loc: None,
    });
    m.blocks[fids[0].1.index()].insts.push(r0);

    let other_sym = m.sym.intern("OTHER_G");
    let links = ModuleLinkTable::build(&m);
    let cg = CallGraph::build_with_links(&m, &links);
    let reg = SummaryRegistry::new();
    let cfg = TaintConfig::default();
    let prob = TaintProblem::new_with_links(
        &m,
        links.clone(),
        &cg,
        Oracle::Rung0(Rung0AliasOracle::new(&m)),
        &reg,
        &cfg,
    );

    assert!(prob.can_callee_read_global(g_sym, fids[0].0));
    assert!(prob.can_callee_read_global(g_sym, fids[68].0));
    assert!(prob.can_callee_read_global(g_sym, fids[69].0));
    assert!(!prob.can_callee_read_global(g_sym, fids[10].0));
    // Dynamic global reader (`f_69`) can read `other_sym`, while `f_0` and `f_68` cannot.
    assert!(prob.can_callee_read_global(other_sym, fids[69].0));
    assert!(!prob.can_callee_read_global(other_sym, fids[0].0));
    assert!(!prob.can_callee_read_global(other_sym, fids[68].0));

    // Lazy `LocalLiveness`: zero functions built prior to first query!
    assert!(prob.liveness.funcs.borrow().iter().all(Option::is_none));
    assert!(prob.liveness.is_live_at(
        &m,
        links.block_func_slice(),
        prob.coroutine_idx.await_resume_map(),
        r0,
        v0,
    ));
    assert!(prob.liveness.funcs.borrow()[0].is_some());
    assert!(
        prob.liveness.funcs.borrow()[1..]
            .iter()
            .all(Option::is_none)
    );
}

#[test]
fn normal_vs_exceptional_exit_and_harness_heap_isolation_regressions() {
    use erek_analysis::dataflow::pta::{PtaConfig, Rung2AliasOracle, analyze_with_links_and_roots};
    use erek_ir::function::{Catch, Edge, EdgeKind, TryRegion};
    use erek_ir::module::{EsModule, ExportDecl};

    let mut m = Module::new();
    let d_glob = m.sym.intern("L_GLOBAL;");
    let n_glob = m.sym.intern("_GLOBAL");
    let cid_host = ClassId::new(0);
    m.classes.push(ClassData::new(d_glob, n_glob));

    let d_a = m.sym.intern("La;");
    let n_a = m.sym.intern("a");
    let cid_a = ClassId::new(1);
    let mut cls_a = ClassData::new(d_a, n_a);
    let exp_sym = m.sym.intern("sharedBox");
    cls_a.es_module = Some(EsModule {
        imports: Vec::new(),
        exports: vec![ExportDecl::Local {
            local_name: exp_sym,
            export_name: exp_sym,
        }],
        module_requests: Vec::new(),
    });
    m.classes.push(cls_a);

    let d_b = m.sym.intern("Lb;");
    let n_b = m.sym.intern("b");
    let cid_b = ClassId::new(2);
    let mut cls_b = ClassData::new(d_b, n_b);
    cls_b.es_module = Some(EsModule::default());
    m.classes.push(cls_b);

    // `callee_a` in `cid_a`: allocates a purely local object `loc_obj`, has both
    // a normal `Op::Return` exit and an `Op::Throw` exit.
    let fn_a_sym = m.sym.intern("calleeA");
    let fid_a = FuncId::new(m.functions.len() as u32);
    let mut fd_a = FunctionData::new(cid_a, fn_a_sym, FunctionKind::Function);
    fd_a.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
    let ba_ret = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    let ba_thr = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    fd_a.blocks.extend([ba_ret, ba_thr]);
    m.functions.push(fd_a);
    m.classes[cid_a.index()].methods.push(fid_a);

    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let v_loc_obj = ValueId::new(m.values.len() as u32);
    let iid_loc_alloc = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::AllocObject { shape: empty_shape },
        result: Some(v_loc_obj),
        block: ba_ret,
        loc: None,
    });
    m.values.push(Value {
        def: ValueDef::Inst(iid_loc_alloc),
        ty: Ty::Any,
    });
    let v_pure_loc = ValueId::new(m.values.len() as u32);
    let iid_pure_loc = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::AllocObject { shape: empty_shape },
        result: Some(v_pure_loc),
        block: ba_ret,
        loc: None,
    });
    m.values.push(Value {
        def: ValueDef::Inst(iid_pure_loc),
        ty: Ty::Any,
    });
    let iid_store_mod_a = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::StoreModuleVar {
            index: 0,
            value: v_loc_obj,
        },
        result: None,
        block: ba_ret,
        loc: None,
    });
    let v_load_mod_a = ValueId::new(m.values.len() as u32);
    let iid_load_mod_a = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::LoadModuleVar {
            index: 0,
            kind: erek_ir::ModuleVarKind::Local,
        },
        result: Some(v_load_mod_a),
        block: ba_ret,
        loc: None,
    });
    m.values.push(Value {
        def: ValueDef::Inst(iid_load_mod_a),
        ty: Ty::Any,
    });
    let iid_ret_a = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::Return { value: None },
        result: None,
        block: ba_ret,
        loc: None,
    });
    m.blocks[ba_ret.index()].insts.extend([
        iid_loc_alloc,
        iid_pure_loc,
        iid_store_mod_a,
        iid_load_mod_a,
        iid_ret_a,
    ]);

    let iid_thr_a = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::Throw { value: v_loc_obj },
        result: None,
        block: ba_thr,
        loc: None,
    });
    m.blocks[ba_thr.index()].insts.push(iid_thr_a);

    // `callee_b` in `cid_b`: unrelated component method that does NOT import `cid_a`.
    let fn_b_sym = m.sym.intern("calleeB");
    let fid_b = FuncId::new(m.functions.len() as u32);
    let mut fd_b = FunctionData::new(cid_b, fn_b_sym, FunctionKind::Function);
    fd_b.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
    let bb_entry = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    fd_b.blocks.push(bb_entry);
    m.functions.push(fd_b);
    m.classes[cid_b.index()].methods.push(fid_b);
    let iid_ret_b = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::Return { value: None },
        result: None,
        block: bb_entry,
        loc: None,
    });
    m.blocks[bb_entry.index()].insts.push(iid_ret_b);

    // `caller_try` in `cid_a`: calls `callee_a` inside `try { ... } catch (e) { ... }`.
    let fn_caller_sym = m.sym.intern("callerTry");
    let fid_caller = FuncId::new(m.functions.len() as u32);
    let mut fd_caller = FunctionData::new(cid_a, fn_caller_sym, FunctionKind::Function);
    fd_caller.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
    let bc_try = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    let bc_norm = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    let bc_catch = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    let v_exc = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::ExceptionParam(bc_catch),
        ty: Ty::Any,
    });
    fd_caller.try_regions.push(TryRegion {
        protected: vec![bc_try],
        catches: vec![Catch {
            type_class: None,
            handler: bc_catch,
            exception: v_exc,
        }],
    });
    fd_caller.blocks.extend([bc_try, bc_norm, bc_catch]);
    m.functions.push(fd_caller);
    m.classes[cid_a.index()].methods.push(fid_caller);

    let c_ref_a = m.consts.push(Const::MethodRef {
        func: fid_a,
        kind: erek_ir::LitMethodKind::Method,
    });
    let v_ref_a = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::Const(c_ref_a),
        ty: Ty::Any,
    });
    let iid_call_try = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::Call {
            callee: v_ref_a,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        result: None,
        block: bc_try,
        loc: None,
    });
    let iid_br_norm = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::Branch { dest: bc_norm },
        result: None,
        block: bc_try,
        loc: None,
    });
    m.blocks[bc_try.index()]
        .insts
        .extend([iid_call_try, iid_br_norm]);
    m.blocks[bc_norm.index()].preds.push(Edge {
        from: bc_try,
        kind: EdgeKind::Normal,
    });
    m.blocks[bc_catch.index()].preds.push(Edge {
        from: bc_try,
        kind: EdgeKind::Exceptional,
    });

    let v_read_g = ValueId::new(m.values.len() as u32);
    let iid_rs_norm = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::TryGetGlobal {
            name: exp_sym,
            default: None,
        },
        result: Some(v_read_g),
        block: bc_norm,
        loc: None,
    });
    m.values.push(Value {
        def: ValueDef::Inst(iid_rs_norm),
        ty: Ty::Any,
    });
    let iid_ret_norm = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::Return {
            value: Some(v_read_g),
        },
        result: None,
        block: bc_norm,
        loc: None,
    });
    m.blocks[bc_norm.index()]
        .insts
        .extend([iid_rs_norm, iid_ret_norm]);

    let iid_rs_catch = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::Return { value: Some(v_exc) },
        result: None,
        block: bc_catch,
        loc: None,
    });
    m.blocks[bc_catch.index()].insts.push(iid_rs_catch);

    // `mid_uncaught` in `cid_a`: unprotected intermediate frame calling `fid_a`,
    // invoked inside `fid_top`'s `try` block so `mid_uncaught` IS in `uncaught_observer_cone`.
    let fn_mid_sym = m.sym.intern("midUncaught");
    let fid_mid = FuncId::new(m.functions.len() as u32);
    let mut fd_mid = FunctionData::new(cid_a, fn_mid_sym, FunctionKind::Function);
    fd_mid.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
    let bm_entry = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    fd_mid.blocks.push(bm_entry);
    m.functions.push(fd_mid);
    m.classes[cid_a.index()].methods.push(fid_mid);
    let iid_call_mid = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::Call {
            callee: v_ref_a,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        result: None,
        block: bm_entry,
        loc: None,
    });
    let iid_ret_mid = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::Return { value: None },
        result: None,
        block: bm_entry,
        loc: None,
    });
    m.blocks[bm_entry.index()]
        .insts
        .extend([iid_call_mid, iid_ret_mid]);

    // `top_catch` in `cid_a`: calls `fid_mid` inside `try { fid_mid(); } catch (e) { ... }`
    // and dereferences exported `ModuleVar(0)` (`v_loc_obj`) in the catch handler.
    let fn_top_sym = m.sym.intern("topCatch");
    let fid_top = FuncId::new(m.functions.len() as u32);
    let mut fd_top = FunctionData::new(cid_a, fn_top_sym, FunctionKind::Function);
    fd_top.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
    let bt_try = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    let bt_catch = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    let vt_exc = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::ExceptionParam(bt_catch),
        ty: Ty::Any,
    });
    fd_top.try_regions.push(TryRegion {
        protected: vec![bt_try],
        catches: vec![Catch {
            type_class: None,
            handler: bt_catch,
            exception: vt_exc,
        }],
    });
    fd_top.blocks.extend([bt_try, bt_catch]);
    m.functions.push(fd_top);
    m.classes[cid_a.index()].methods.push(fid_top);
    let c_ref_mid = m.consts.push(Const::MethodRef {
        func: fid_mid,
        kind: erek_ir::LitMethodKind::Method,
    });
    let v_ref_mid = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::Const(c_ref_mid),
        ty: Ty::Any,
    });
    let iid_call_top = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::Call {
            callee: v_ref_mid,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        result: None,
        block: bt_try,
        loc: None,
    });
    let iid_ret_top_try = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::Return { value: None },
        result: None,
        block: bt_try,
        loc: None,
    });
    m.blocks[bt_try.index()]
        .insts
        .extend([iid_call_top, iid_ret_top_try]);
    m.blocks[bt_catch.index()].preds.push(Edge {
        from: bt_try,
        kind: EdgeKind::Exceptional,
    });
    let vt_mod = ValueId::new(m.values.len() as u32);
    let iid_t_mod = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::LoadModuleVar {
            index: 0,
            kind: erek_ir::ModuleVarKind::Local,
        },
        result: Some(vt_mod),
        block: bt_catch,
        loc: None,
    });
    m.values.push(Value {
        def: ValueDef::Inst(iid_t_mod),
        ty: Ty::Any,
    });
    let vt_prop = ValueId::new(m.values.len() as u32);
    let iid_t_prop = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::LoadProp {
            object: vt_mod,
            name: exp_sym,
        },
        result: Some(vt_prop),
        block: bt_catch,
        loc: None,
    });
    m.values.push(Value {
        def: ValueDef::Inst(iid_t_prop),
        ty: Ty::Any,
    });
    let iid_t_ret = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::Return {
            value: Some(vt_prop),
        },
        result: None,
        block: bt_catch,
        loc: None,
    });
    m.blocks[bt_catch.index()]
        .insts
        .extend([iid_t_mod, iid_t_prop, iid_t_ret]);

    // Synthetic `__erek_ohos_harness__` calling `fid_a`, `fid_b`, `fid_caller`, and `fid_top`.
    let h_sym = m.sym.intern("__erek_ohos_harness__");
    let h_fid = FuncId::new(m.functions.len() as u32);
    let mut fd_h = FunctionData::new(cid_host, h_sym, FunctionKind::Function);
    fd_h.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
    let bh = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    fd_h.blocks.push(bh);
    m.functions.push(fd_h);
    m.classes[cid_host.index()].methods.push(h_fid);

    let c_ref_b = m.consts.push(Const::MethodRef {
        func: fid_b,
        kind: erek_ir::LitMethodKind::Method,
    });
    let v_ref_b = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::Const(c_ref_b),
        ty: Ty::Any,
    });
    let c_ref_caller = m.consts.push(Const::MethodRef {
        func: fid_caller,
        kind: erek_ir::LitMethodKind::Method,
    });
    let v_ref_caller = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::Const(c_ref_caller),
        ty: Ty::Any,
    });
    let c_ref_top = m.consts.push(Const::MethodRef {
        func: fid_top,
        kind: erek_ir::LitMethodKind::Method,
    });
    let v_ref_top = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::Const(c_ref_top),
        ty: Ty::Any,
    });
    let iid_h_call_a = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::Call {
            callee: v_ref_a,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        result: None,
        block: bh,
        loc: None,
    });
    let iid_h_call_b = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::Call {
            callee: v_ref_b,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        result: None,
        block: bh,
        loc: None,
    });
    let iid_h_call_caller = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::Call {
            callee: v_ref_caller,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        result: None,
        block: bh,
        loc: None,
    });
    let iid_h_call_top = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::Call {
            callee: v_ref_top,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        result: None,
        block: bh,
        loc: None,
    });
    let iid_h_ret = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op: Op::Return { value: None },
        result: None,
        block: bh,
        loc: None,
    });
    m.blocks[bh.index()].insts.extend([
        iid_h_call_a,
        iid_h_call_b,
        iid_h_call_caller,
        iid_h_call_top,
        iid_h_ret,
    ]);

    let dead_sym = m.sym.intern("unreadGlobalSym");
    let links = ModuleLinkTable::build_with_harness(&m, Some(h_fid));
    let base_cg = CallGraph::build_with_links(&m, &links);
    let pta_cfg = PtaConfig {
        harness_func: Some(h_fid),
        ..PtaConfig::default()
    };
    let (cg, tables, stats) =
        analyze_with_links_and_roots(&m, &links, &base_cg, &pta_cfg, None).into_parts();
    let reg = SummaryRegistry::new();
    let cfg = TaintConfig::default();
    let prob = TaintProblem::new_with_harness(
        &m,
        links,
        &cg,
        Oracle::rung2(Rung2AliasOracle::new(&m, tables, stats)),
        &reg,
        &cfg,
        Some(h_fid),
    );

    let dead_fact = Fact::of(TaintFact {
        base: TaintBase::Global(dead_sym),
        fields: FieldChain::new(),
    });
    let g_fact = Fact::of(TaintFact {
        base: TaintBase::Global(exp_sym),
        fields: FieldChain::new(),
    });
    let heap_fact = Fact::of(TaintFact {
        base: TaintBase::Heap(crate::fact::HeapKey::strong(iid_loc_alloc)),
        fields: FieldChain::new(),
    });

    // 1. `call_uncaught_exit_flow`:
    //    (a) When the caller (`fid_mid`) has a catching caller ancestor (`fid_top`),
    //        normal `Op::Return` emits nothing, whereas `Op::Throw` propagates state + `UNCAUGHT_EXCEPTION_VALUE`.
    //    (b) When the caller (`fid_caller`) has zero catching caller ancestors (called only by `h_fid`),
    //        uncaught unwinding out of `fid_caller` is soundly pruned (`out.is_empty()`).
    let mut out = Vec::new();
    prob.call_uncaught_exit_flow(&m, iid_call_mid, fid_a, iid_ret_a, &g_fact, &mut out);
    assert!(
        out.is_empty(),
        "normal Op::Return must never trigger call_uncaught_exit_flow: {out:?}"
    );
    prob.call_uncaught_exit_flow(&m, iid_call_mid, fid_a, iid_thr_a, &heap_fact, &mut out);
    assert!(out.contains(&heap_fact));
    assert!(out.contains(&Fact::of(TaintFact::local(UNCAUGHT_EXCEPTION_VALUE))));

    out.clear();
    prob.call_uncaught_exit_flow(&m, iid_call_try, fid_a, iid_thr_a, &heap_fact, &mut out);
    assert!(
        out.is_empty(),
        "uncaught unwind out of caller with zero catching ancestors must be pruned: {out:?}"
    );

    // 2. `return_flow`: normal `Op::Return` state facts route only to `iid_rs_norm`,
    //    and `Op::Throw` state facts route only to `iid_rs_catch`.
    out.clear();
    prob.return_flow(
        &m,
        Some(iid_call_try),
        fid_a,
        iid_ret_a,
        Some(iid_rs_catch),
        &g_fact,
        &mut out,
    );
    assert!(
        out.is_empty(),
        "Op::Return state must not route to catch handler: {out:?}"
    );
    prob.return_flow(
        &m,
        Some(iid_call_try),
        fid_a,
        iid_ret_a,
        Some(iid_rs_norm),
        &g_fact,
        &mut out,
    );
    assert_eq!(out, vec![g_fact.clone()]);

    out.clear();
    prob.return_flow(
        &m,
        Some(iid_call_try),
        fid_a,
        iid_ret_a,
        Some(iid_rs_norm),
        &dead_fact,
        &mut out,
    );
    assert!(
        out.is_empty(),
        "unread state fact must be pruned across return_flow: {out:?}"
    );

    out.clear();
    prob.return_flow(
        &m,
        Some(iid_call_try),
        fid_a,
        iid_thr_a,
        Some(iid_rs_norm),
        &g_fact,
        &mut out,
    );
    assert!(
        out.is_empty(),
        "Op::Throw state must not route to normal continuation: {out:?}"
    );
    prob.return_flow(
        &m,
        Some(iid_call_try),
        fid_a,
        iid_thr_a,
        Some(iid_rs_catch),
        &g_fact,
        &mut out,
    );
    assert_eq!(out, vec![g_fact]);

    // 3. Cross-harness heap isolation: exported `iid_loc_alloc` in `cid_a` can exit and
    //    re-enter `fid_a` across harness, MUST NOT enter unrelated `fid_b` (`cid_b`), and
    //    unexported local `iid_pure_loc` MUST NOT even exit into harness.
    let Fact::Taint(ref tf_heap) = heap_fact else {
        panic!("expected taint fact");
    };
    let tf_pure = TaintFact {
        base: TaintBase::Heap(crate::fact::HeapKey::strong(iid_pure_loc)),
        fields: FieldChain::new(),
    };
    assert!(prob.allow_state_across_harness(iid_h_call_a, fid_a, tf_heap, false));
    assert!(prob.allow_state_across_harness(iid_h_call_a, fid_a, tf_heap, true));
    assert!(!prob.allow_state_across_harness(iid_h_call_b, fid_b, tf_heap, true));
    assert!(!prob.allow_state_across_harness(iid_h_call_a, fid_a, &tf_pure, false));
    assert!(!prob.allow_state_across_harness(iid_h_call_a, fid_a, &tf_pure, true));
}

#[test]
fn classify_dyn_prop_key_rejects_string_concat_and_non_numeric_phi_seeds() {
    let mut m = Module::new();
    let d_glob = m.sym.intern("L_GLOBAL;");
    let n_glob = m.sym.intern("_GLOBAL");
    let cid = ClassId::new(0);
    m.classes.push(ClassData::new(d_glob, n_glob));
    let fname = m.sym.intern("func_main_0");
    let mut fd = FunctionData::new(cid, fname, FunctionKind::Function);
    fd.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);

    let b_entry = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    let b_loop_str = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    let b_loop_num = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    fd.blocks = vec![b_entry, b_loop_str, b_loop_num];
    m.functions.push(fd);

    let push_val_inst = |m: &mut Module, b: BlockId, op: Op| -> ValueId {
        let iid = InstId::new(m.insts.len() as u32);
        let vid = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::Inst(iid),
            ty: Ty::Any,
        });
        m.insts.push(Inst {
            op,
            result: Some(vid),
            block: b,
            loc: None,
        });
        m.blocks[b.index()].insts.push(iid);
        vid
    };

    let s_pref = m.sym.intern("prefix");
    let c_pref = m.consts.intern(Const::String(s_pref));
    let c_zero = m.consts.intern(Const::Int32(0));
    let c_one = m.consts.intern(Const::Int32(1));

    let v_pref = push_val_inst(&mut m, b_entry, Op::LoadConst(c_pref));
    let v_zero = push_val_inst(&mut m, b_entry, Op::LoadConst(c_zero));
    let v_one = push_val_inst(&mut m, b_entry, Op::LoadConst(c_one));

    // 1. `"prefix" + 1` evaluates to `"prefix1"` (string concatenation), NOT a numeric index.
    let v_str_concat = push_val_inst(
        &mut m,
        b_entry,
        Op::BinaryOp {
            op: erek_ir::BinOp::Add,
            left: v_pref,
            right: v_one,
        },
    );
    assert_eq!(
        classify_dyn_prop_key(&m, v_str_concat),
        FieldKey::AnyDynamic
    );

    // 2. `k = phi("prefix", k + 1)` has a string initial seed -> `FieldKey::AnyDynamic`.
    let phi_str_iid = InstId::new(m.insts.len() as u32);
    let v_phi_str = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::Inst(phi_str_iid),
        ty: Ty::Any,
    });
    m.insts.push(Inst {
        op: Op::Phi {
            entries: Vec::new(),
        },
        result: Some(v_phi_str),
        block: b_loop_str,
        loc: None,
    });
    m.blocks[b_loop_str.index()].insts.push(phi_str_iid);
    let v_str_step = push_val_inst(
        &mut m,
        b_loop_str,
        Op::BinaryOp {
            op: erek_ir::BinOp::Add,
            left: v_phi_str,
            right: v_one,
        },
    );
    m.insts[phi_str_iid.index()].op = Op::Phi {
        entries: vec![
            (
                Edge {
                    from: b_entry,
                    kind: EdgeKind::Normal,
                },
                v_pref,
            ),
            (
                Edge {
                    from: b_loop_str,
                    kind: EdgeKind::Normal,
                },
                v_str_step,
            ),
        ],
    };
    assert_eq!(classify_dyn_prop_key(&m, v_phi_str), FieldKey::AnyDynamic);

    // 3. `i = phi(0, i + 1)` has numeric seed and numeric step -> `FieldKey::AnyIndex`.
    let phi_num_iid = InstId::new(m.insts.len() as u32);
    let v_phi_num = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::Inst(phi_num_iid),
        ty: Ty::Any,
    });
    m.insts.push(Inst {
        op: Op::Phi {
            entries: Vec::new(),
        },
        result: Some(v_phi_num),
        block: b_loop_num,
        loc: None,
    });
    m.blocks[b_loop_num.index()].insts.push(phi_num_iid);
    let v_num_step = push_val_inst(
        &mut m,
        b_loop_num,
        Op::BinaryOp {
            op: erek_ir::BinOp::Add,
            left: v_phi_num,
            right: v_one,
        },
    );
    m.insts[phi_num_iid.index()].op = Op::Phi {
        entries: vec![
            (
                Edge {
                    from: b_entry,
                    kind: EdgeKind::Normal,
                },
                v_zero,
            ),
            (
                Edge {
                    from: b_loop_num,
                    kind: EdgeKind::Normal,
                },
                v_num_step,
            ),
        ],
    };
    assert_eq!(classify_dyn_prop_key(&m, v_phi_num), FieldKey::AnyIndex);
}

#[test]
fn propagate_summary_elem_readers_handles_cycles_diamonds_and_hubs_linearly() {
    use super::transfer::propagate_summary_elem_readers;

    let mut edges: HashMap<InstId, Box<[InstId]>> = HashMap::new();
    let mut by_site: HashMap<InstId, Vec<FuncId>> = HashMap::new();

    // 1. Upstream feeder `s4 -> s0`, 3-cycle `s0 -> s1 -> s2 -> s0`, diamond tail
    // `s1 -> s3` & `s2 -> s3`, plus reader-free island `s90 -> s91`.
    let (s0, s1, s2, s3, s4) = (
        InstId::new(10),
        InstId::new(11),
        InstId::new(12),
        InstId::new(13),
        InstId::new(14),
    );
    let (s90, s91) = (InstId::new(90), InstId::new(91));
    edges.insert(s4, Box::new([s0]));
    edges.insert(s0, Box::new([s1]));
    edges.insert(s1, Box::new([s2, s3]));
    edges.insert(s2, Box::new([s0, s3]));
    edges.insert(s90, Box::new([s91]));

    by_site.insert(s4, vec![FuncId::new(40), FuncId::new(40)]);
    by_site.insert(s0, vec![FuncId::new(10)]);
    by_site.insert(s2, vec![FuncId::new(20)]);
    by_site.insert(s3, vec![FuncId::new(30)]);

    // 2. Dense 500-in x 2-cycle-hub x 500-out biclique stress subgraph:
    // `in_k -> hub_a <-> hub_b -> out_k` with overlapping reader sets.
    let hub_a = InstId::new(1_000);
    let hub_b = InstId::new(1_001);
    let mut hub_outs = Vec::with_capacity(500);
    for k in 0..500u32 {
        let in_s = InstId::new(2_000 + k);
        let out_s = InstId::new(3_000 + k);
        edges.insert(in_s, Box::new([hub_a]));
        hub_outs.push(out_s);
        by_site.insert(in_s, vec![FuncId::new(100 + (k % 32)), FuncId::new(50)]);
    }
    edges.insert(hub_a, Box::new([hub_b]));
    let mut hub_b_targets = vec![hub_a];
    hub_b_targets.extend_from_slice(&hub_outs);
    hub_b_targets.sort_unstable();
    edges.insert(hub_b, hub_b_targets.into_boxed_slice());
    by_site.insert(hub_a, vec![FuncId::new(999)]);

    propagate_summary_elem_readers(&edges, &mut by_site);

    assert_eq!(by_site.get(&s4), Some(&vec![FuncId::new(40)]));
    let expected_cycle = vec![FuncId::new(10), FuncId::new(20), FuncId::new(40)];
    assert_eq!(by_site.get(&s0), Some(&expected_cycle));
    assert_eq!(by_site.get(&s1), Some(&expected_cycle));
    assert_eq!(by_site.get(&s2), Some(&expected_cycle));
    assert_eq!(
        by_site.get(&s3),
        Some(&vec![
            FuncId::new(10),
            FuncId::new(20),
            FuncId::new(30),
            FuncId::new(40),
        ])
    );
    assert!(!by_site.contains_key(&s90));
    assert!(!by_site.contains_key(&s91));

    let mut expected_hub: Vec<FuncId> = vec![FuncId::new(50), FuncId::new(999)];
    for r in 0..32u32 {
        expected_hub.push(FuncId::new(100 + r));
    }
    expected_hub.sort_unstable();
    assert_eq!(by_site.get(&hub_a), Some(&expected_hub));
    assert_eq!(by_site.get(&hub_b), Some(&expected_hub));
    for &out_s in &hub_outs {
        assert_eq!(by_site.get(&out_s), Some(&expected_hub));
    }
}

#[test]
fn heap_fact_reader_cone_matches_uncached_predicate_across_multi_component_module() {
    use erek_analysis::dataflow::ifds::FactId;
    use erek_analysis::dataflow::pta::{PtaConfig, Rung2AliasOracle, analyze_with_links_and_roots};
    use erek_ir::module::{EsModule, ExportDecl};

    let mut m = Module::new();
    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let tok_sym = m.sym.intern("token");
    let other_sym = m.sym.intern("other");
    let synth_sym = super::lex_env::lex_slot_sym(0);

    let add_record = |m: &mut Module, desc: &str, name: &str| -> ClassId {
        let d = m.sym.intern(desc);
        let n = m.sym.intern(name);
        let cid = ClassId::new(m.classes.len() as u32);
        let mut cls = ClassData::new(d, n);
        let exp = m.sym.intern("shared");
        cls.es_module = Some(EsModule {
            imports: Vec::new(),
            exports: vec![ExportDecl::Local {
                local_name: exp,
                export_name: exp,
            }],
            module_requests: Vec::new(),
        });
        m.classes.push(cls);
        cid
    };
    let cid_a = add_record(&mut m, "LcompA;", "compA");
    let cid_b = add_record(&mut m, "LcompB;", "compB");

    let add_fn = |m: &mut Module, cid: ClassId, name: &str, n_params: usize| -> (FuncId, BlockId) {
        let sym = m.sym.intern(name);
        let fid = FuncId::new(m.functions.len() as u32);
        let mut fd = FunctionData::new(cid, sym, FunctionKind::Function);
        fd.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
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
    };
    let push_inst = |m: &mut Module, bid: BlockId, op: Op, with_res: bool| -> (InstId, ValueId) {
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
    };

    // 1. `producer_a` (`cid_a`): allocates escaping `s_esc`, local `s_local`, `s_env`, `s_rest`.
    let (fid_prod, b_prod) = add_fn(&mut m, cid_a, "producerA", 1);
    let (s_esc, v_esc) = push_inst(&mut m, b_prod, Op::AllocObject { shape: empty_shape }, true);
    let (s_local, _v_local) =
        push_inst(&mut m, b_prod, Op::AllocObject { shape: empty_shape }, true);
    let (s_env, _) = push_inst(
        &mut m,
        b_prod,
        Op::NewLexEnv {
            num_vars: 2,
            kind: erek_ir::LexEnvKind::Plain,
        },
        false,
    );
    let (s_rest, _v_rest) = push_inst(&mut m, b_prod, Op::CopyRestArgs { start_index: 0 }, true);
    let _ = push_inst(
        &mut m,
        b_prod,
        Op::StoreGlobal {
            name: tok_sym,
            value: v_esc,
        },
        false,
    );
    let _ = push_inst(&mut m, b_prod, Op::Return { value: Some(v_esc) }, false);

    // 2. `reader_named` (`cid_a`): reads `g.token` on unknown global receiver.
    let (_fid_rn, b_rn) = add_fn(&mut m, cid_a, "readerNamed", 0);
    let (_, vg) = push_inst(
        &mut m,
        b_rn,
        Op::TryGetGlobal {
            name: tok_sym,
            default: None,
        },
        true,
    );
    let (_, vp) = push_inst(
        &mut m,
        b_rn,
        Op::LoadProp {
            object: vg,
            name: tok_sym,
        },
        true,
    );
    let _ = push_inst(&mut m, b_rn, Op::Return { value: Some(vp) }, false);

    // 3. `reader_idx_b` (`cid_b`): dynamic index read + `GetLexVar` in `cid_b`.
    let (_fid_ib, b_ib) = add_fn(&mut m, cid_b, "readerIdxB", 1);
    let p_ib = m.functions[_fid_ib.index()].params[0];
    let c0 = m.consts.push(Const::Int32(0));
    let (_, v0) = push_inst(&mut m, b_ib, Op::LoadConst(c0), true);
    let (_, vi) = push_inst(
        &mut m,
        b_ib,
        Op::LoadPropIdx {
            object: p_ib,
            index: v0,
        },
        true,
    );
    let (_, vl) = push_inst(
        &mut m,
        b_ib,
        Op::GetLexVar {
            level: 0,
            slot: 0,
            kind: erek_ir::LexEnvKind::Plain,
        },
        true,
    );
    let _ = push_inst(&mut m, b_ib, Op::Return { value: Some(vi) }, false);
    let _ = vl;

    // 4. `caller_sink` (`cid_a`): calls `producerA` and passes result to configured sink `print`.
    let (_fid_cs, b_cs) = add_fn(&mut m, cid_a, "callerSink", 0);
    let cref = m.consts.push(Const::MethodRef {
        func: fid_prod,
        kind: erek_ir::LitMethodKind::Method,
    });
    let v_cref = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::Const(cref),
        ty: Ty::Any,
    });
    m.functions[_fid_cs.index()].frame_init_consts.push(v_cref);
    let (_, v_prod_res) = push_inst(
        &mut m,
        b_cs,
        Op::Call {
            callee: v_cref,
            this: None,
            args: vec![v_cref],
            kind: CallKind::Direct,
        },
        true,
    );
    let print_sym = m.sym.intern("print");
    let (_, v_print) = push_inst(
        &mut m,
        b_cs,
        Op::TryGetGlobal {
            name: print_sym,
            default: None,
        },
        true,
    );
    let _ = push_inst(
        &mut m,
        b_cs,
        Op::Call {
            callee: v_print,
            this: None,
            args: vec![v_prod_res],
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push_inst(&mut m, b_cs, Op::Return { value: None }, false);

    // 5. `silent_b` (`cid_b`): pure empty return.
    let (_, b_sb) = add_fn(&mut m, cid_b, "silentB", 0);
    let _ = push_inst(&mut m, b_sb, Op::Return { value: None }, false);

    let links = ModuleLinkTable::build(&m);
    let base_cg = CallGraph::build_with_links(&m, &links);
    let (cg, tables, stats) =
        analyze_with_links_and_roots(&m, &links, &base_cg, &PtaConfig::default(), None)
            .into_parts();
    let oracle = Oracle::rung2(Rung2AliasOracle::new(&m, tables, stats));
    let reg = SummaryRegistry::new();
    let cfg = TaintConfig {
        sinks: vec![crate::driver::SinkSpec::Call {
            name: "print".to_owned(),
        }],
        ..TaintConfig::default()
    };
    let prob = TaintProblem::new_with_links(&m, links, &cg, oracle, &reg, &cfg);

    let heap_keys = [
        crate::fact::HeapKey::strong(s_esc),
        crate::fact::HeapKey::strong(s_local),
        crate::fact::HeapKey::strong(s_rest),
        crate::fact::HeapKey::strong(s_env),
        crate::fact::HeapKey::weak(s_esc),
        crate::fact::HeapKey::weak(s_env),
    ];
    let chains = [
        FieldChain::new(),
        FieldChain::new().pushed(FieldKey::Named(tok_sym), 5),
        FieldChain::new().pushed(FieldKey::Named(other_sym), 5),
        FieldChain::new().pushed(FieldKey::Named(synth_sym), 5),
        FieldChain::new().pushed(FieldKey::AnyIndex, 5),
        FieldChain::new().pushed(FieldKey::AnyDynamic, 5),
    ];

    let mut next_fid = 1u32;
    for &hk in &heap_keys {
        for fields in &chains {
            let tf = TaintFact {
                base: TaintBase::Heap(hk),
                fields: fields.clone(),
            };
            let fid_id = FactId(next_fid);
            next_fid += 1;
            let cone = prob.heap_fact_reader_cone(fid_id, &tf, hk);
            for fi in 0..m.functions.len() {
                let callee = FuncId::new(fi as u32);
                let expected = prob.allow_nonempty_heap_into_callee_uncached(callee, &tf, hk);
                assert_eq!(
                    cone.get(fi),
                    expected,
                    "reader cone mismatch at func {fi} for {tf:?}"
                );
            }
        }
    }
}

#[test]
fn dead_unreachable_functions_do_not_poison_cones_and_arkui_date_summaries_hold() {
    use erek_analysis::dataflow::pta::{PtaConfig, Rung2AliasOracle, analyze_with_links_and_roots};
    use erek_ir::ModuleVarKind;
    use erek_ir::module::{EsModule, ExportDecl, ImportDecl, ModuleRequest};

    let mut m = Module::new();
    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let exp_sym = m.sym.intern("sharedBox");
    let secret_prop = m.sym.intern("secretProp");
    let src_sym = m.sym.intern("LIVE_SRC");
    let sink_sym = m.sym.intern("print");
    let a_req = m.sym.intern("./recA");

    let d_a = m.sym.intern("LrecA;");
    let mut cls_a = ClassData::new(d_a, d_a);
    cls_a.es_module = Some(EsModule {
        imports: Vec::new(),
        exports: vec![ExportDecl::Local {
            local_name: exp_sym,
            export_name: exp_sym,
        }],
        module_requests: Vec::new(),
    });
    let cid_a = ClassId::new(0);
    m.classes.push(cls_a);

    let d_b = m.sym.intern("LrecB;");
    let mut cls_b = ClassData::new(d_b, d_b);
    cls_b.es_module = Some(EsModule {
        module_requests: vec![ModuleRequest {
            specifier: a_req,
            lazy: false,
        }],
        imports: vec![ImportDecl::Regular {
            module_request: a_req,
            import_name: exp_sym,
            local_name: exp_sym,
        }],
        exports: Vec::new(),
    });
    let cid_b = ClassId::new(1);
    m.classes.push(cls_b);

    let add_fn = |m: &mut Module, cid: ClassId, name: &str, n_params: usize| -> (FuncId, BlockId) {
        let sym = m.sym.intern(name);
        let fid = FuncId::new(m.functions.len() as u32);
        let mut fd = FunctionData::new(cid, sym, FunctionKind::Function);
        fd.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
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
    };
    let push_inst = |m: &mut Module, bid: BlockId, op: Op, with_res: bool| -> (InstId, ValueId) {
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
    };

    // 1. Live `func_main_0` in `cid_a`: allocates `sharedBox`, stores to `ModuleVar(0)`,
    //    taints `sharedBox.secretProp = LIVE_SRC`, and calls `Column.pop()`, `If.branchId(0)`, `Date.now()`.
    let (fid_main_a, b_ma) = add_fn(&mut m, cid_a, "func_main_0", 0);
    let (s_shared_box, v_box) =
        push_inst(&mut m, b_ma, Op::AllocObject { shape: empty_shape }, true);
    let _ = push_inst(
        &mut m,
        b_ma,
        Op::StoreModuleVar {
            index: 0,
            value: v_box,
        },
        false,
    );
    let (_, v_src) = push_inst(
        &mut m,
        b_ma,
        Op::TryGetGlobal {
            name: src_sym,
            default: None,
        },
        true,
    );
    let _ = push_inst(
        &mut m,
        b_ma,
        Op::StoreProp {
            object: v_box,
            name: secret_prop,
            value: v_src,
        },
        false,
    );

    let s_col = m.sym.intern("Column");
    let s_pop = m.sym.intern("pop");
    let s_if = m.sym.intern("If");
    let s_branch = m.sym.intern("branchId");
    let s_date = m.sym.intern("Date");
    let s_now = m.sym.intern("now");

    let (_, v_col) = push_inst(
        &mut m,
        b_ma,
        Op::TryGetGlobal {
            name: s_col,
            default: None,
        },
        true,
    );
    let (_, v_col_pop) = push_inst(
        &mut m,
        b_ma,
        Op::LoadProp {
            object: v_col,
            name: s_pop,
        },
        true,
    );
    let (iid_col_pop, _) = push_inst(
        &mut m,
        b_ma,
        Op::Call {
            callee: v_col_pop,
            this: Some(v_col),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
        false,
    );

    let (_, v_if) = push_inst(
        &mut m,
        b_ma,
        Op::TryGetGlobal {
            name: s_if,
            default: None,
        },
        true,
    );
    let (_, v_if_br) = push_inst(
        &mut m,
        b_ma,
        Op::LoadProp {
            object: v_if,
            name: s_branch,
        },
        true,
    );
    let c0 = m.consts.push(Const::Int32(0));
    let (_, v_zero) = push_inst(&mut m, b_ma, Op::LoadConst(c0), true);
    let (iid_if_const, _) = push_inst(
        &mut m,
        b_ma,
        Op::Call {
            callee: v_if_br,
            this: Some(v_if),
            args: vec![v_zero],
            kind: CallKind::Dynamic,
        },
        false,
    );
    let (s_other_obj, v_other_obj) =
        push_inst(&mut m, b_ma, Op::AllocObject { shape: empty_shape }, true);
    let (iid_if_obj, _) = push_inst(
        &mut m,
        b_ma,
        Op::Call {
            callee: v_if_br,
            this: Some(v_if),
            args: vec![v_other_obj],
            kind: CallKind::Dynamic,
        },
        false,
    );

    let (_, v_date) = push_inst(
        &mut m,
        b_ma,
        Op::TryGetGlobal {
            name: s_date,
            default: None,
        },
        true,
    );
    let (_, v_date_now_fn) = push_inst(
        &mut m,
        b_ma,
        Op::LoadProp {
            object: v_date,
            name: s_now,
        },
        true,
    );
    let (iid_date_now, v_date_now_res) = push_inst(
        &mut m,
        b_ma,
        Op::Call {
            callee: v_date_now_fn,
            this: Some(v_date),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
        true,
    );
    let _ = push_inst(&mut m, b_ma, Op::Return { value: None }, false);

    // 2. Dead unreachable function `deadFn` in `cid_b` (unscanned by demand-driven PTA!):
    //    executes `LoadModuleVar` of `cid_a::sharedBox` AND `LoadPropDyn` on unknown param + key!
    let (fid_dead, b_dead) = add_fn(&mut m, cid_b, "deadUnreachableFn", 2);
    let p_obj = m.functions[fid_dead.index()].params[0];
    let p_key = m.functions[fid_dead.index()].params[1];
    let _ = push_inst(
        &mut m,
        b_dead,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
        true,
    );
    let (_, v_dyn) = push_inst(
        &mut m,
        b_dead,
        Op::LoadPropDyn {
            object: p_obj,
            key: p_key,
        },
        true,
    );
    let _ = push_inst(&mut m, b_dead, Op::Return { value: Some(v_dyn) }, false);

    let links = ModuleLinkTable::build(&m);
    let base_cg = CallGraph::build_with_links(&m, &links);
    // Demand-driven PTA rooted ONLY at `fid_main_a` so `fid_dead` is unscanned (`has_unknown == true`).
    let (cg, tables, stats) = analyze_with_links_and_roots(
        &m,
        &links,
        &base_cg,
        &PtaConfig::default(),
        Some(&[fid_main_a]),
    )
    .into_parts();
    assert!(stats.root_sliced);
    let oracle = Oracle::rung2(Rung2AliasOracle::new(&m, tables, stats));
    let reg = SummaryRegistry::with_builtins();
    let cfg = TaintConfig {
        sources: vec![crate::driver::SourceSpec::GlobalLoad {
            name: "LIVE_SRC".to_owned(),
        }],
        sinks: vec![crate::driver::SinkSpec::Call {
            name: "print".to_owned(),
        }],
        ..TaintConfig::default()
    };
    let prob = TaintProblem::new_with_links(&m, links, &cg, oracle, &reg, &cfg);
    let _ = sink_sym;

    assert!(prob.active_funcs.get(fid_main_a.index()));
    assert!(
        !prob.active_funcs.get(fid_dead.index()),
        "unreachable deadFn must be excluded from active_funcs"
    );
    assert!(
        !prob.site_may_reach_unknown(s_shared_box),
        "deadFn LoadModuleVar + If.branchId(0) + Column.pop() must NOT escape sharedBox"
    );
    assert!(
        prob.site_may_reach_unknown(s_other_obj),
        "If.branchId(userObj) with heap argument must still treat userObj as escaping"
    );
    prob.ensure_prop_touch_index();
    assert!(
        prob.prop_touch_index
            .borrow()
            .as_ref()
            .is_some_and(|idx| idx.unk_named_wild_funcs.is_empty()),
        "deadFn LoadPropDyn must NOT poison unk_named_wild_funcs"
    );
    assert!(TaintProblem::is_primitive_or_fresh_summary("Date.now"));
    assert_eq!(prob.fresh_result_site(v_date_now_res), Some(iid_date_now));
    assert!(prob.is_known_non_escaping_void_call(
        fid_main_a,
        iid_col_pop,
        m.inst(iid_col_pop).unwrap(),
    ));
    assert!(prob.is_known_non_escaping_void_call(
        fid_main_a,
        iid_if_const,
        m.inst(iid_if_const).unwrap(),
    ));
    assert!(!prob.is_known_non_escaping_void_call(
        fid_main_a,
        iid_if_obj,
        m.inst(iid_if_obj).unwrap(),
    ));
}
