use erek_analysis::dataflow::heap::{FieldChain, FieldKey};
use erek_analysis::dataflow::ifds::FactId;
use erek_analysis::dataflow::pta::{PtaConfig, Rung2AliasOracle, analyze_with_links_and_roots};
use erek_ir::function::{Block, FunctionData, Inst, Value};
use erek_ir::module::{
    ClassData, ClassRole, EsModule, ExportDecl, FuncRole, FunctionKind, Modifiers, ModuleRecord,
    ModuleRecordKind,
};
use erek_ir::op::{EnvBase, ModuleVarKind, UnOp};
use erek_ir::ty::Ty;
use erek_ir::{CallKind, Const, DefineClassData, Edge, EdgeKind, LexEnvKind, ValueDef};

use super::lex_env::lex_slot_sym;
use super::*;
use crate::fact::{TaintBase, TaintFact};

#[test]
fn ordinal73_lex_scope_idx_cones_and_dyn_key_precision() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lord73;");
    let s_mod_idx = m.sym.intern("MOD_IDX");
    let s_helper_exp = m.sym.intern("helperCall");
    let mut cls = ClassData::new(d_rec, d_rec);
    cls.role = ClassRole::ModuleRecord;
    let cid = ClassId::new(0);
    m.classes.push(cls);
    m.add_module_record(ModuleRecord {
        name: d_rec,
        owner_class: Some(cid),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule {
            module_requests: Vec::new(),
            imports: Vec::new(),
            exports: vec![
                ExportDecl::Local {
                    local_name: s_mod_idx,
                    export_name: s_mod_idx,
                },
                ExportDecl::Local {
                    local_name: s_helper_exp,
                    export_name: s_helper_exp,
                },
            ],
        }),
    });

    let add_fn_kind =
        |m: &mut Module, name: &str, kind: FunctionKind, n_params: usize| -> (FuncId, BlockId) {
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

    let s_src = m.sym.intern("LIVE_SRC");
    let s_bundle = m.sym.intern("bundleName");
    let s_zero_prop = m.sym.intern("0");
    let s_exact_key = m.sym.intern("exactKey");
    let s_start_idx = m.sym.intern("startIndex");
    let s_esc_idx = m.sym.intern("escIndex");
    let s_esc_glob = m.sym.intern("escapedInst");
    let s_promise = m.sym.intern("Promise");
    let s_resolve = m.sym.intern("resolve");
    let s_then = m.sym.intern("then");
    let s_math = m.sym.intern("Math");
    let s_max = m.sym.intern("max");
    let s_date = m.sym.intern("Date");
    let s_now = m.sym.intern("now");
    let empty_arr = m.consts.push(Const::ArrayLiteral(Vec::new()));

    // 1. `helper_call(cb)`: invokes `cb()` directly (exported via ModuleVar slot 1).
    let (fid_helper, b_helper) = add_fn_kind(&mut m, "helperCall", FunctionKind::Function, 4);
    let p_h_cb = m.functions[fid_helper.index()].params[3];
    let _ = push_inst(
        &mut m,
        b_helper,
        Op::Call {
            callee: p_h_cb,
            this: None,
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
        true,
    );
    let _ = push_inst(&mut m, b_helper, Op::Return { value: None }, false);

    // 2. `cb_ok` (lexical child of `owner_ok`) and `owner_ok` (non-outliving `NewLexEnv`).
    let (fid_cb_ok, b_cb_ok) = add_fn_kind(&mut m, "cbOk", FunctionKind::Arrow, 4);
    let (_, v_cb_read) = push_inst(
        &mut m,
        b_cb_ok,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 1,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let _ = push_inst(
        &mut m,
        b_cb_ok,
        Op::Return {
            value: Some(v_cb_read),
        },
        false,
    );

    let (fid_owner_ok, b_own_ok) = add_fn_kind(&mut m, "ownerOk", FunctionKind::Function, 3);
    let (s_env_ok, _) = push_inst(
        &mut m,
        b_own_ok,
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 2,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let (_, v_live_ok) = push_inst(
        &mut m,
        b_own_ok,
        Op::TryGetGlobal {
            name: s_src,
            default: None,
        },
        true,
    );
    let _ = push_inst(
        &mut m,
        b_own_ok,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 1,
            value: v_live_ok,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let (_, v_cb_ok) = push_inst(
        &mut m,
        b_own_ok,
        Op::DefineFunc {
            body: fid_cb_ok,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let (_, v_prom_g) = push_inst(
        &mut m,
        b_own_ok,
        Op::TryGetGlobal {
            name: s_promise,
            default: None,
        },
        true,
    );
    let (_, v_res_fn) = push_inst(
        &mut m,
        b_own_ok,
        Op::LoadProp {
            object: v_prom_g,
            name: s_resolve,
        },
        true,
    );
    let c_zero = m.consts.push(Const::Int32(0));
    let (_, v_c0_own) = push_inst(&mut m, b_own_ok, Op::LoadConst(c_zero), true);
    let (_, v_prom) = push_inst(
        &mut m,
        b_own_ok,
        Op::Call {
            callee: v_res_fn,
            this: Some(v_prom_g),
            args: vec![v_c0_own],
            kind: CallKind::Dynamic,
        },
        true,
    );
    let (_, v_then_fn) = push_inst(
        &mut m,
        b_own_ok,
        Op::LoadProp {
            object: v_prom,
            name: s_then,
        },
        true,
    );
    let _ = push_inst(
        &mut m,
        b_own_ok,
        Op::Call {
            callee: v_then_fn,
            this: Some(v_prom),
            args: vec![v_cb_ok],
            kind: CallKind::Dynamic,
        },
        true,
    );
    let (_, v_help_fn) = push_inst(
        &mut m,
        b_own_ok,
        Op::LoadModuleVar {
            index: 1,
            kind: ModuleVarKind::Local,
        },
        true,
    );
    let _ = push_inst(
        &mut m,
        b_own_ok,
        Op::Call {
            callee: v_help_fn,
            this: None,
            args: vec![v_cb_ok],
            kind: CallKind::Dynamic,
        },
        true,
    );
    let _ = push_inst(&mut m, b_own_ok, Op::Return { value: None }, false);

    // 3. `sib_imp`: sibling in same `ClassId` (NOT nested in `owner_ok`) with imprecise `GetLexVar`.
    let (fid_sib_imp, b_sib_imp) = add_fn_kind(&mut m, "sibImprecise", FunctionKind::Function, 3);
    let (_, v_imp) = push_inst(
        &mut m,
        b_sib_imp,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 5,
            slot: 1,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let _ = push_inst(&mut m, b_sib_imp, Op::Return { value: Some(v_imp) }, false);

    // 4. `owner_esc` + `cb_esc`: returns closure out of `owner_esc` -> `owner_local_env_call_scope == None`.
    let (fid_cb_esc, b_cb_esc) = add_fn_kind(&mut m, "cbEsc", FunctionKind::Arrow, 3);
    let _ = push_inst(&mut m, b_cb_esc, Op::Return { value: None }, false);
    let (fid_owner_esc, b_own_esc) = add_fn_kind(&mut m, "ownerEsc", FunctionKind::Function, 3);
    let (_, v_cb_esc) = push_inst(
        &mut m,
        b_own_esc,
        Op::DefineFunc {
            body: fid_cb_esc,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let _ = push_inst(
        &mut m,
        b_own_esc,
        Op::Return {
            value: Some(v_cb_esc),
        },
        false,
    );

    // 5. `f_idx_only` (`LoadPropIdx` + `StorePropIdx` + `GetIterator` + `ArraySpread` + `LoadPropDyn(AnyIndex)`)
    //    vs `f_dyn_wild` (`LoadPropDyn(AnyDynamic)`).
    let (fid_idx_only, b_idx_only) = add_fn_kind(&mut m, "fIdxOnly", FunctionKind::Function, 4);
    let p_arr = m.functions[fid_idx_only.index()].params[3];
    let (_, v_idx_k) = push_inst(&mut m, b_idx_only, Op::LoadConst(c_zero), true);
    let _ = push_inst(
        &mut m,
        b_idx_only,
        Op::LoadPropIdx {
            object: p_arr,
            index: v_idx_k,
        },
        true,
    );
    let _ = push_inst(
        &mut m,
        b_idx_only,
        Op::StorePropIdx {
            object: p_arr,
            index: v_idx_k,
            value: v_idx_k,
        },
        false,
    );
    let _ = push_inst(&mut m, b_idx_only, Op::GetIterator { obj: p_arr }, true);
    let (_, v_local_arr) = push_inst(
        &mut m,
        b_idx_only,
        Op::AllocArray {
            shape: Some(empty_arr),
        },
        true,
    );
    let _ = push_inst(
        &mut m,
        b_idx_only,
        Op::ArraySpread {
            dst: v_local_arr,
            index: v_idx_k,
            src: p_arr,
        },
        true,
    );
    let _ = push_inst(
        &mut m,
        b_idx_only,
        Op::LoadPropDyn {
            object: p_arr,
            key: v_idx_k,
        },
        true,
    );
    let _ = push_inst(&mut m, b_idx_only, Op::Return { value: None }, false);

    let (fid_dyn_wild, b_dyn_wild) = add_fn_kind(&mut m, "fDynWild", FunctionKind::Function, 5);
    let p_w_obj = m.functions[fid_dyn_wild.index()].params[3];
    let p_w_key = m.functions[fid_dyn_wild.index()].params[4];
    let _ = push_inst(
        &mut m,
        b_dyn_wild,
        Op::LoadPropDyn {
            object: p_w_obj,
            key: p_w_key,
        },
        true,
    );
    let _ = push_inst(&mut m, b_dyn_wild, Op::Return { value: None }, false);

    // 6. `SealedPager` (host-sealed class, `this.startIndex = 0`) vs `EscapedPager` (`globalThis.escapedInst`).
    let (fid_sealed_ctor, b_sc) = add_fn_kind(&mut m, "SealedPager", FunctionKind::Constructor, 3);
    let p_sc_this = m.functions[fid_sealed_ctor.index()].params[2];
    let (_, v_sc_0) = push_inst(&mut m, b_sc, Op::LoadConst(c_zero), true);
    let _ = push_inst(
        &mut m,
        b_sc,
        Op::StoreProp {
            object: p_sc_this,
            name: s_start_idx,
            value: v_sc_0,
        },
        false,
    );
    let _ = push_inst(&mut m, b_sc, Op::Return { value: None }, false);

    let (fid_esc_ctor, b_ec) = add_fn_kind(&mut m, "EscapedPager", FunctionKind::Constructor, 3);
    let p_ec_this = m.functions[fid_esc_ctor.index()].params[2];
    let (_, v_ec_0) = push_inst(&mut m, b_ec, Op::LoadConst(c_zero), true);
    let _ = push_inst(
        &mut m,
        b_ec,
        Op::StoreProp {
            object: p_ec_this,
            name: s_esc_idx,
            value: v_ec_0,
        },
        false,
    );
    let _ = push_inst(&mut m, b_ec, Op::Return { value: None }, false);

    // 7. `dyn_key_reader`: nested inside `func_main_0` so it reads `func_main_0`'s `NewLexEnv`
    //    slots + `LoadModuleVar` + `Math.max` + `Date.now` + `SealedPager.startIndex` induction Phi + `EscapedPager.escIndex`.
    let (fid_dk, b_dk_entry) = add_fn_kind(&mut m, "dynKeyReader", FunctionKind::Function, 5);
    let b_dk_loop = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    m.functions[fid_dk.index()].blocks.push(b_dk_loop);
    let p_sealed = m.functions[fid_dk.index()].params[3];
    let p_escaped = m.functions[fid_dk.index()].params[4];

    let s_idx_n = m.sym.intern("IDX");
    let (_, v_tdz_lex_num) = push_inst(
        &mut m,
        b_dk_entry,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let _ = push_inst(
        &mut m,
        b_dk_entry,
        Op::ThrowUndefinedIfHoleWithName {
            value: v_tdz_lex_num,
            name: s_idx_n,
        },
        false,
    );

    let (_, v_tdz_lex_str) = push_inst(
        &mut m,
        b_dk_entry,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 1,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let _ = push_inst(
        &mut m,
        b_dk_entry,
        Op::ThrowUndefinedIfHoleWithName {
            value: v_tdz_lex_str,
            name: s_exact_key,
        },
        false,
    );

    let (_, v_uninit_var) = push_inst(
        &mut m,
        b_dk_entry,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 2,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let _ = push_inst(
        &mut m,
        b_dk_entry,
        Op::ThrowUndefinedIfHoleWithName {
            value: v_uninit_var,
            name: s_idx_n,
        },
        false,
    );

    let (_, v_tdz_mod_num) = push_inst(
        &mut m,
        b_dk_entry,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::Local,
        },
        true,
    );
    let _ = push_inst(
        &mut m,
        b_dk_entry,
        Op::ThrowUndefinedIfHoleWithName {
            value: v_tdz_mod_num,
            name: s_mod_idx,
        },
        false,
    );

    let (_, v_math_g) = push_inst(
        &mut m,
        b_dk_entry,
        Op::TryGetGlobal {
            name: s_math,
            default: None,
        },
        true,
    );
    let (_, v_max_fn) = push_inst(
        &mut m,
        b_dk_entry,
        Op::LoadProp {
            object: v_math_g,
            name: s_max,
        },
        true,
    );
    let (_, v_math_max) = push_inst(
        &mut m,
        b_dk_entry,
        Op::Call {
            callee: v_max_fn,
            this: Some(v_math_g),
            args: vec![v_tdz_lex_num],
            kind: CallKind::Dynamic,
        },
        true,
    );

    let (_, v_date_g) = push_inst(
        &mut m,
        b_dk_entry,
        Op::TryGetGlobal {
            name: s_date,
            default: None,
        },
        true,
    );
    let (_, v_now_fn) = push_inst(
        &mut m,
        b_dk_entry,
        Op::LoadProp {
            object: v_date_g,
            name: s_now,
        },
        true,
    );
    let (_, v_date_now) = push_inst(
        &mut m,
        b_dk_entry,
        Op::Call {
            callee: v_now_fn,
            this: Some(v_date_g),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
        true,
    );

    let (_, v_sealed_start) = push_inst(
        &mut m,
        b_dk_entry,
        Op::LoadProp {
            object: p_sealed,
            name: s_start_idx,
        },
        true,
    );
    let (_, v_esc_prop) = push_inst(
        &mut m,
        b_dk_entry,
        Op::LoadProp {
            object: p_escaped,
            name: s_esc_idx,
        },
        true,
    );
    let _ = push_inst(&mut m, b_dk_entry, Op::Branch { dest: b_dk_loop }, false);
    let e_entry_to_loop = Edge {
        from: b_dk_entry,
        kind: EdgeKind::Normal,
    };
    let e_loop_to_loop = Edge {
        from: b_dk_loop,
        kind: EdgeKind::Normal,
    };
    m.blocks[b_dk_loop.index()].preds.push(e_entry_to_loop);
    m.blocks[b_dk_loop.index()].preds.push(e_loop_to_loop);

    // Loop induction Phi `i = Phi((e_entry_to_loop, v_sealed_start), (e_loop_to_loop, v_inc))`.
    let phi_iid = InstId::new(m.insts.len() as u32);
    let v_phi = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::Inst(phi_iid),
        ty: Ty::Any,
    });
    m.insts.push(Inst {
        op: Op::Phi {
            entries: Vec::new(),
        },
        result: Some(v_phi),
        block: b_dk_loop,
        loc: None,
    });
    m.blocks[b_dk_loop.index()].insts.push(phi_iid);
    let (_, v_inc) = push_inst(
        &mut m,
        b_dk_loop,
        Op::UnaryOp {
            op: UnOp::Inc,
            operand: v_phi,
        },
        true,
    );
    m.insts[phi_iid.index()].op = Op::Phi {
        entries: vec![(e_entry_to_loop, v_sealed_start), (e_loop_to_loop, v_inc)],
    };
    let _ = push_inst(
        &mut m,
        b_dk_loop,
        Op::CondBranch {
            cond: v_inc,
            true_dest: b_dk_loop,
            false_dest: b_dk_loop,
        },
        false,
    );

    // 8. `func_main_0`: sets up module lex env (`slot 0 = 2`, `slot 1 = "exactKey"`,
    //    `slot 2 = Undefined` then `2`), `ModuleVar(0 = 5, 1 = helper_call)`, instantiates
    //    `SealedPager` (kept local) and `EscapedPager` (stored to `globalThis.escapedInst`),
    //    and invokes all active functions so `active_funcs` covers them.
    let (_fid_main, b_main) = add_fn_kind(&mut m, "func_main_0", FunctionKind::Function, 3);
    let _ = push_inst(
        &mut m,
        b_main,
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 3,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let c_two = m.consts.push(Const::Int32(2));
    let c_five = m.consts.push(Const::Int32(5));
    let c_exact = m.consts.push(Const::String(s_exact_key));
    let c_undef = m.consts.push(Const::Undefined);
    let (_, v_two) = push_inst(&mut m, b_main, Op::LoadConst(c_two), true);
    let (_, v_five) = push_inst(&mut m, b_main, Op::LoadConst(c_five), true);
    let (_, v_exact) = push_inst(&mut m, b_main, Op::LoadConst(c_exact), true);
    let (_, v_undef) = push_inst(&mut m, b_main, Op::LoadConst(c_undef), true);
    let _ = push_inst(
        &mut m,
        b_main,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            value: v_two,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let _ = push_inst(
        &mut m,
        b_main,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 1,
            value: v_exact,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let _ = push_inst(
        &mut m,
        b_main,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 2,
            value: v_undef,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let _ = push_inst(
        &mut m,
        b_main,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 2,
            value: v_two,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let _ = push_inst(
        &mut m,
        b_main,
        Op::StoreModuleVar {
            index: 0,
            value: v_five,
        },
        false,
    );
    let c_mref_help = m.consts.push(Const::method_ref(fid_helper));
    let (_, v_mref_help) = push_inst(&mut m, b_main, Op::LoadConst(c_mref_help), true);
    let _ = push_inst(
        &mut m,
        b_main,
        Op::StoreModuleVar {
            index: 1,
            value: v_mref_help,
        },
        false,
    );

    let empty_members = m.consts.push_array(vec![c_zero]);
    let (_, v_sc_cls) = push_inst(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: fid_sealed_ctor,
            heritage: None,
            members: empty_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
        true,
    );
    let (_, v_sc_inst) = push_inst(
        &mut m,
        b_main,
        Op::Call {
            callee: v_sc_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let (_, v_ec_cls) = push_inst(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: fid_esc_ctor,
            heritage: None,
            members: empty_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
        true,
    );
    let (_, v_ec_inst) = push_inst(
        &mut m,
        b_main,
        Op::Call {
            callee: v_ec_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let _ = push_inst(
        &mut m,
        b_main,
        Op::StoreGlobal {
            name: s_esc_glob,
            value: v_ec_inst,
        },
        false,
    );

    let (_, v_dk_fn) = push_inst(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: fid_dk,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 2,
        },
        true,
    );
    let _ = push_inst(
        &mut m,
        b_main,
        Op::Call {
            callee: v_dk_fn,
            this: None,
            args: vec![v_sc_inst, v_ec_inst],
            kind: CallKind::Direct,
        },
        true,
    );
    let (_, v_live_m) = push_inst(
        &mut m,
        b_main,
        Op::TryGetGlobal {
            name: s_src,
            default: None,
        },
        true,
    );
    for callee_fid in [
        fid_owner_ok,
        fid_sib_imp,
        fid_owner_esc,
        fid_idx_only,
        fid_dyn_wild,
    ] {
        let cm = m.consts.push(Const::method_ref(callee_fid));
        let (_, vf) = push_inst(&mut m, b_main, Op::LoadConst(cm), true);
        let _ = push_inst(
            &mut m,
            b_main,
            Op::Call {
                callee: vf,
                this: None,
                args: vec![v_live_m, v_live_m],
                kind: CallKind::Direct,
            },
            true,
        );
    }
    let _ = push_inst(&mut m, b_main, Op::Return { value: None }, false);

    let links = ModuleLinkTable::build(&m);
    let base_cg = CallGraph::build_with_links(&m, &links);
    let (cg, tables, stats) =
        analyze_with_links_and_roots(&m, &links, &base_cg, &PtaConfig::default(), None)
            .into_parts();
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

    // 1. Item 1 assertions: lexical-descendant filtering & non-outliving local `NewLexEnv`.
    let desc_ok = prob.lexical_descendants_of(fid_owner_ok);
    assert!(desc_ok.get(fid_cb_ok.index()));
    assert!(!desc_ok.get(fid_sib_imp.index()));
    assert!(!prob.func_directly_reads_env_site(fid_sib_imp, s_env_ok, Some(1)));
    assert!(!prob.func_directly_reads_env_site(fid_sib_imp, s_env_ok, None));

    let scope = prob
        .owner_local_env_call_scope(fid_owner_ok)
        .expect("owner_ok NewLexEnv must be proven non-outliving");
    assert!(scope.get(fid_cb_ok.index()));
    assert!(scope.get(fid_helper.index()));
    assert!(!scope.get(fid_sib_imp.index()));
    assert!(prob.owner_local_env_call_scope(fid_owner_esc).is_none());

    let env_fact = TaintFact {
        base: TaintBase::Heap(crate::fact::HeapKey::strong(s_env_ok)),
        fields: FieldChain::new().pushed(FieldKey::Named(lex_slot_sym(1)), 5),
    };
    assert!(prob.state_leave_owner_blocks(fid_owner_ok, FactId(0), &env_fact));
    assert!(!prob.site_can_exit_to_harness(s_env_ok));
    assert!(prob.can_callee_read_env_site(s_env_ok, Some(1), fid_helper));
    assert!(prob.can_callee_read_env_site(s_env_ok, Some(1), fid_cb_ok));
    assert!(!prob.can_callee_read_env_site(s_env_ok, Some(1), fid_sib_imp));

    // 2. Item 2 assertions: `idx_read_funcs` / `idx_funcs` vs `dyn_read_funcs` / `dyn_funcs`.
    assert!(!prob.can_callee_read_prop(s_bundle, fid_idx_only));
    assert!(!prob.can_callee_touch_prop(s_bundle, fid_idx_only));
    assert!(prob.can_callee_read_prop(s_zero_prop, fid_idx_only));
    assert!(prob.can_callee_touch_prop(s_zero_prop, fid_idx_only));
    assert!(prob.can_callee_read_prop(s_bundle, fid_dyn_wild));

    // 3. Item 3 assertions: `classify_dyn_prop_key_precise`.
    assert_eq!(
        prob.classify_dyn_prop_key_precise(v_tdz_lex_num),
        FieldKey::AnyIndex
    );
    assert_eq!(
        prob.classify_dyn_prop_key_precise(v_tdz_lex_str),
        FieldKey::Named(s_exact_key)
    );
    assert_eq!(
        prob.classify_dyn_prop_key_precise(v_uninit_var),
        FieldKey::AnyDynamic,
        "uninitialized `var` with PutLexVar(Undefined) must remain AnyDynamic"
    );
    assert_eq!(
        prob.classify_dyn_prop_key_precise(v_tdz_mod_num),
        FieldKey::AnyIndex
    );
    assert_eq!(
        prob.classify_dyn_prop_key_precise(v_math_max),
        FieldKey::AnyIndex
    );
    assert_eq!(
        prob.classify_dyn_prop_key_precise(v_date_now),
        FieldKey::AnyIndex
    );
    assert_eq!(
        prob.classify_dyn_prop_key_precise(v_phi),
        FieldKey::AnyIndex,
        "host-sealed SealedPager.startIndex induction Phi must classify as AnyIndex"
    );
    assert_eq!(
        prob.classify_dyn_prop_key_precise(v_esc_prop),
        FieldKey::AnyDynamic,
        "host-escaped EscapedPager.escIndex must remain AnyDynamic"
    );
}

#[test]
fn lazy_foreach_create_and_pop_end_to_end_without_escaping_view_or_datasource() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Llazy_fe;");
    let cid = ClassId::new(0);
    let mut c0 = ClassData::new(d_rec, d_rec);
    c0.role = ClassRole::ModuleRecord;
    m.classes.push(c0);
    m.add_module_record(ModuleRecord {
        name: d_rec,
        owner_class: Some(cid),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule {
            module_requests: Vec::new(),
            imports: Vec::new(),
            exports: Vec::new(),
        }),
    });
    let d_peer = m.sym.intern("Llazy_peer;");
    let cid1 = ClassId::new(1);
    let mut c1 = ClassData::new(d_peer, d_peer);
    c1.role = ClassRole::ModuleRecord;
    m.classes.push(c1);
    m.add_module_record(ModuleRecord {
        name: d_peer,
        owner_class: Some(cid1),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule {
            module_requests: Vec::new(),
            imports: Vec::new(),
            exports: Vec::new(),
        }),
    });

    let add_fn_kind =
        |m: &mut Module, name: &str, kind: FunctionKind, n_params: usize| -> (FuncId, BlockId) {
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

    let s_secret = m.sym.intern("SECRET_SRC");
    let s_sink = m.sym.intern("sink_item");
    let s_items = m.sym.intern("items");
    let s_ds_prop = m.sym.intern("dataSource");
    let s_get_data = m.sym.intern("getData");
    let s_render = m.sym.intern("initialRender");
    let s_lazy = m.sym.intern("VirtualRepeat");
    let s_view_v2 = m.sym.intern("BaseView");
    let s_col = m.sym.intern("Column");
    let s_create = m.sym.intern("create");
    let s_pop = m.sym.intern("pop");
    let s_id1 = m.sym.intern("1");
    let empty_arr = m.consts.push(Const::ArrayLiteral(Vec::new()));
    let c0 = m.consts.push(Const::Int32(0));
    let c_id1 = m.consts.push(Const::String(s_id1));

    // `AlbumDataSource`: `ctor` stores `this.items = [SECRET_SRC]`; `getData(idx)` returns `this.items[idx]`.
    let (ds_ctor, b_ds_c) = add_fn_kind(&mut m, "AlbumDataSource", FunctionKind::Constructor, 3);
    let p_ds_this = m.functions[ds_ctor.index()].params[2];
    let (_, v_arr) = push_inst(
        &mut m,
        b_ds_c,
        Op::AllocArray {
            shape: Some(empty_arr),
        },
        true,
    );
    let (_, v_sec) = push_inst(
        &mut m,
        b_ds_c,
        Op::TryGetGlobal {
            name: s_secret,
            default: None,
        },
        true,
    );
    let (_, v_idx0) = push_inst(&mut m, b_ds_c, Op::LoadConst(c0), true);
    let _ = push_inst(
        &mut m,
        b_ds_c,
        Op::StorePropIdx {
            object: v_arr,
            index: v_idx0,
            value: v_sec,
        },
        false,
    );
    let _ = push_inst(
        &mut m,
        b_ds_c,
        Op::StoreProp {
            object: p_ds_this,
            name: s_items,
            value: v_arr,
        },
        false,
    );
    let _ = push_inst(&mut m, b_ds_c, Op::Return { value: None }, false);

    let (ds_get, b_ds_g) = add_fn_kind(&mut m, "getData", FunctionKind::Function, 4);
    let p_g_this = m.functions[ds_get.index()].params[2];
    let p_g_idx = m.functions[ds_get.index()].params[3];
    let (_, v_g_arr) = push_inst(
        &mut m,
        b_ds_g,
        Op::LoadProp {
            object: p_g_this,
            name: s_items,
        },
        true,
    );
    let (_, v_g_item) = push_inst(
        &mut m,
        b_ds_g,
        Op::LoadPropDyn {
            object: v_g_arr,
            key: p_g_idx,
        },
        true,
    );
    let _ = push_inst(
        &mut m,
        b_ds_g,
        Op::Return {
            value: Some(v_g_item),
        },
        false,
    );

    // `itemGen(item, index)` -> `sink_item(item)`; `keyGen(item, index)` -> `"1"`.
    let (f_item_gen, b_ig) = add_fn_kind(&mut m, "itemGen", FunctionKind::Arrow, 5);
    let p_ig_item = m.functions[f_item_gen.index()].params[3];
    let (_, v_sink_fn) = push_inst(
        &mut m,
        b_ig,
        Op::TryGetGlobal {
            name: s_sink,
            default: None,
        },
        true,
    );
    let _ = push_inst(
        &mut m,
        b_ig,
        Op::Call {
            callee: v_sink_fn,
            this: None,
            args: vec![p_ig_item],
            kind: CallKind::Direct,
        },
        true,
    );
    let _ = push_inst(&mut m, b_ig, Op::Return { value: None }, false);

    let (f_key_gen, b_kg) = add_fn_kind(&mut m, "keyGen", FunctionKind::Arrow, 5);
    let (_, v_kg_ret) = push_inst(&mut m, b_kg, Op::LoadConst(c_id1), true);
    let _ = push_inst(
        &mut m,
        b_kg,
        Op::Return {
            value: Some(v_kg_ret),
        },
        false,
    );

    // `AlbumGridView`: `ctor` initializes `this.dataSource = new AlbumDataSource()`, and
    // `initialRender` calls `VirtualRepeat.create`, `Column.pop()`, `VirtualRepeat.pop()`.
    let (v_ctor, b_vc) = add_fn_kind(&mut m, "AlbumGridView", FunctionKind::Constructor, 3);
    let p_vc_this = m.functions[v_ctor.index()].params[2];
    let (_, v_vc_ds_cls) = push_inst(
        &mut m,
        b_vc,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let (s_ds_inst, v_ds_inst) = push_inst(
        &mut m,
        b_vc,
        Op::Call {
            callee: v_vc_ds_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let _ = push_inst(
        &mut m,
        b_vc,
        Op::StoreProp {
            object: p_vc_this,
            name: s_ds_prop,
            value: v_ds_inst,
        },
        false,
    );
    let _ = push_inst(&mut m, b_vc, Op::Return { value: None }, false);

    let (v_render, b_vr) = add_fn_kind(&mut m, "initialRender", FunctionKind::Function, 3);
    let p_vr_this = m.functions[v_render.index()].params[2];
    let (_, v_ds_load) = push_inst(
        &mut m,
        b_vr,
        Op::LoadProp {
            object: p_vr_this,
            name: s_ds_prop,
        },
        true,
    );
    let (_, v_ig_fn) = push_inst(
        &mut m,
        b_vr,
        Op::DefineFunc {
            body: f_item_gen,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 2,
        },
        true,
    );
    let (_, v_kg_fn) = push_inst(
        &mut m,
        b_vr,
        Op::DefineFunc {
            body: f_key_gen,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 2,
        },
        true,
    );
    let (_, v_id1) = push_inst(&mut m, b_vr, Op::LoadConst(c_id1), true);
    let (_, v_lazy_g) = push_inst(
        &mut m,
        b_vr,
        Op::TryGetGlobal {
            name: s_lazy,
            default: None,
        },
        true,
    );
    let (_, v_lazy_cr) = push_inst(
        &mut m,
        b_vr,
        Op::LoadProp {
            object: v_lazy_g,
            name: s_create,
        },
        true,
    );
    let (lazy_cr_iid, v_lazy_cr_res) = push_inst(
        &mut m,
        b_vr,
        Op::Call {
            callee: v_lazy_cr,
            this: Some(v_lazy_g),
            args: vec![v_id1, p_vr_this, v_ds_load, v_ig_fn, v_kg_fn],
            kind: CallKind::Dynamic,
        },
        true,
    );
    // Intervening `Column.pop()` exercises `LocalLiveness` retention of `VirtualRepeat.create` result up to `VirtualRepeat.pop()`.
    let (_, v_col_g) = push_inst(
        &mut m,
        b_vr,
        Op::TryGetGlobal {
            name: s_col,
            default: None,
        },
        true,
    );
    let (_, v_col_pop) = push_inst(
        &mut m,
        b_vr,
        Op::LoadProp {
            object: v_col_g,
            name: s_pop,
        },
        true,
    );
    let (col_pop_iid, _) = push_inst(
        &mut m,
        b_vr,
        Op::Call {
            callee: v_col_pop,
            this: Some(v_col_g),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
        false,
    );
    let (_, v_lazy_pop) = push_inst(
        &mut m,
        b_vr,
        Op::LoadProp {
            object: v_lazy_g,
            name: s_pop,
        },
        true,
    );
    let (lazy_pop_iid, _) = push_inst(
        &mut m,
        b_vr,
        Op::Call {
            callee: v_lazy_pop,
            this: Some(v_lazy_g),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
        false,
    );
    let _ = push_inst(&mut m, b_vr, Op::Return { value: None }, false);

    // `func_main_0`: defines `AlbumDataSource` in module lexical slot 0, instantiates
    // `view = new AlbumGridView()`, and calls `BaseView.create(view)` + `view.initialRender()`.
    let (_fid_main, b_main) = add_fn_kind(&mut m, "func_main_0", FunctionKind::Function, 3);
    let _ = push_inst(
        &mut m,
        b_main,
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 1,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let c_gd_n = m.consts.push(Const::String(s_get_data));
    let c_gd_r = m.consts.push(Const::method_ref(ds_get));
    let c_aff = m.consts.push(Const::Int32(2));
    let c_cnt1 = m.consts.push(Const::Int32(1));
    let ds_members = m.consts.push_array(vec![c_gd_n, c_gd_r, c_aff, c_cnt1]);
    let (_, v_ds_cls) = push_inst(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: ds_ctor,
            heritage: None,
            members: ds_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
        true,
    );
    let _ = push_inst(
        &mut m,
        b_main,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            value: v_ds_cls,
            kind: LexEnvKind::Plain,
        },
        false,
    );

    let (_, v_v2_g) = push_inst(
        &mut m,
        b_main,
        Op::TryGetGlobal {
            name: s_view_v2,
            default: None,
        },
        true,
    );
    let c_vr_n = m.consts.push(Const::String(s_render));
    let c_vr_r = m.consts.push(Const::method_ref(v_render));
    let v_members = m.consts.push_array(vec![c_vr_n, c_vr_r, c_aff, c_cnt1]);
    let (_, v_view_cls) = push_inst(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: v_ctor,
            heritage: Some(v_v2_g),
            members: v_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
        true,
    );
    let (s_view_inst, v_view_inst) = push_inst(
        &mut m,
        b_main,
        Op::Call {
            callee: v_view_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let (_, v_v2_cr) = push_inst(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_v2_g,
            name: s_create,
        },
        true,
    );
    let _ = push_inst(
        &mut m,
        b_main,
        Op::Call {
            callee: v_v2_cr,
            this: Some(v_v2_g),
            args: vec![v_view_inst],
            kind: CallKind::Dynamic,
        },
        false,
    );
    let (_, v_ren_fn) = push_inst(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_view_inst,
            name: s_render,
        },
        true,
    );
    let _ = push_inst(
        &mut m,
        b_main,
        Op::Call {
            callee: v_ren_fn,
            this: Some(v_view_inst),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
        true,
    );
    let _ = push_inst(&mut m, b_main, Op::Return { value: None }, false);

    let model = crate::platform::test_support::TestHostModel::new()
        .with_reactive_model(move |_m, _links, rm| {
            rm.data_source_method_syms = Box::new([(
                s_get_data,
                erek_analysis::callgraph::reactive::DataSourceMethodKind::GetData,
            )]);
            rm.data_source_calls.insert(
                lazy_cr_iid,
                erek_analysis::callgraph::reactive::DataSourceIterCall {
                    data_source: v_ds_load,
                    generators: Box::new([v_ig_fn, v_kg_fn]),
                },
            );
            rm.bookkeeping_calls.insert(col_pop_iid);
            rm.bookkeeping_calls.insert(lazy_pop_iid);
        })
        .with_view_edges(move |_ctx, idx, gap_edges| {
            idx.lazy_creates.insert(
                lazy_cr_iid,
                crate::reactive::LazyIterCreateInfo {
                    data_source: v_ds_load,
                    get_data_funcs: vec![ds_get],
                    unpaired_gen_funcs: Vec::new(),
                    get_data_ret_sites: erek_analysis::dataflow::heap::AllocSiteSet::new(),
                    paired_pop: Some(lazy_pop_iid),
                    bridge_val: Some(v_lazy_cr_res),
                },
            );
            idx.lazy_pops.insert(
                lazy_pop_iid,
                crate::reactive::LazyIterPopInfo {
                    bridge_val: v_lazy_cr_res,
                    data_source: v_ds_load,
                    has_resolved_get_data: true,
                    gen_funcs: vec![f_item_gen, f_key_gen],
                },
            );
            idx.bookkeeping_noop_calls.insert(col_pop_iid);
            gap_edges.entry(lazy_cr_iid).or_default().push(ds_get);
            gap_edges
                .entry(lazy_pop_iid)
                .or_default()
                .extend([f_item_gen, f_key_gen]);
        })
        .into_arc();

    let cfg = TaintConfig {
        sources: vec![crate::driver::SourceSpec::GlobalLoad {
            name: "SECRET_SRC".to_owned(),
        }],
        sinks: vec![crate::driver::SinkSpec::Call {
            name: "sink_item".to_owned(),
        }],
        platform_model: Some(model),
        ..TaintConfig::default()
    };
    let prep = crate::driver::PreparedModule::borrowed(&m, &cfg);
    let rep = crate::driver::run_taint_prepared(&prep, &cfg);
    assert_eq!(rep.alias_rung_used, 2);
    assert_eq!(
        rep.hits.len(),
        1,
        "VirtualRepeat.create + VirtualRepeat.pop must propagate getData -> itemGen sink: {:?}",
        rep.hits
    );
    assert_eq!(rep.hits[0].sink, "sink_item");

    let aug = prep.module();
    let harness_fid = prep
        .harness()
        .and_then(|h| h.func)
        .expect("BaseView harness");
    let links = prep.links().clone();
    let prop_stores = ClassPropStores::build(aug);
    let base_cg = CallGraph::build_with_reactive(aug, &links, prep.reactive_model());
    let pta_cfg = PtaConfig {
        reactive_model: Some(std::sync::Arc::clone(prep.reactive_model())),
        harness_func: Some(harness_fid),
        ..PtaConfig::default()
    };
    let (cg, tables, stats) =
        analyze_with_links_and_roots(aug, &links, &base_cg, &pta_cfg, None).into_parts();
    let oracle = Oracle::rung2(Rung2AliasOracle::new(aug, tables, stats));
    let mut reg = SummaryRegistry::with_builtins();
    for (name, arity, s) in cfg.platform_model.as_ref().unwrap().framework_summaries() {
        reg.register(name, arity, s);
    }
    let prob = TaintProblem::new_with_indexed_and_reactive(
        aug,
        std::borrow::Cow::Owned(links),
        prop_stores,
        &cg,
        oracle,
        &reg,
        &cfg,
        Some(harness_fid),
        Some(std::sync::Arc::clone(prep.reactive_model())),
    );
    assert!(
        !prob.site_may_reach_unknown(s_view_inst),
        "BaseView.create + VirtualRepeat.create must not mark parentView as escaped"
    );
    assert!(
        !prob.site_may_reach_unknown(s_ds_inst),
        "VirtualRepeat.create must not mark dataSource as escaped"
    );
}

#[test]
fn context_animate_to_spawns_cb_and_onfinish_without_leaking_local_lex_env() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lanim;");
    let cid = ClassId::new(0);
    m.classes.push(ClassData::new(d_rec, d_rec));

    let add_fn_kind =
        |m: &mut Module, name: &str, kind: FunctionKind, n_params: usize| -> (FuncId, BlockId) {
            let sym = m.sym.intern(name);
            let fid = FuncId::new(m.functions.len() as u32);
            let mut fd = FunctionData::new(cid, sym, kind);
            fd.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
            if name == "func_main_0" {
                fd.role = FuncRole::ModuleInit;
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

    let s_secret = m.sym.intern("SECRET_SRC");
    let s_ctx = m.sym.intern("Context");
    let s_anim = m.sym.intern("animateTo");
    let s_onfinish = m.sym.intern("onFinish");
    let s_sink_cb = m.sym.intern("sink_anim_cb");
    let s_sink_fin = m.sym.intern("sink_anim_finish");
    let empty_obj = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    let (f_cb, b_cb) = add_fn_kind(&mut m, "animCb", FunctionKind::Arrow, 3);
    let (_, v_cb_cap) = push_inst(
        &mut m,
        b_cb,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 1,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let (_, v_scb) = push_inst(
        &mut m,
        b_cb,
        Op::TryGetGlobal {
            name: s_sink_cb,
            default: None,
        },
        true,
    );
    let _ = push_inst(
        &mut m,
        b_cb,
        Op::Call {
            callee: v_scb,
            this: None,
            args: vec![v_cb_cap],
            kind: CallKind::Direct,
        },
        true,
    );
    let _ = push_inst(&mut m, b_cb, Op::Return { value: None }, false);

    let (f_fin, b_fin) = add_fn_kind(&mut m, "animOnFinish", FunctionKind::Arrow, 3);
    let (_, v_fin_cap) = push_inst(
        &mut m,
        b_fin,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 1,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let (_, v_sfin) = push_inst(
        &mut m,
        b_fin,
        Op::TryGetGlobal {
            name: s_sink_fin,
            default: None,
        },
        true,
    );
    let _ = push_inst(
        &mut m,
        b_fin,
        Op::Call {
            callee: v_sfin,
            this: None,
            args: vec![v_fin_cap],
            kind: CallKind::Direct,
        },
        true,
    );
    let _ = push_inst(&mut m, b_fin, Op::Return { value: None }, false);

    let (fid_run, b_run) = add_fn_kind(&mut m, "runAnim", FunctionKind::Function, 3);
    let (s_env, _) = push_inst(
        &mut m,
        b_run,
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 2,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let (_, v_sec) = push_inst(
        &mut m,
        b_run,
        Op::TryGetGlobal {
            name: s_secret,
            default: None,
        },
        true,
    );
    let _ = push_inst(
        &mut m,
        b_run,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 1,
            value: v_sec,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let (s_param, v_param) = push_inst(&mut m, b_run, Op::AllocObject { shape: empty_obj }, true);
    let (_, v_fin_fn) = push_inst(
        &mut m,
        b_run,
        Op::DefineFunc {
            body: f_fin,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let _ = push_inst(
        &mut m,
        b_run,
        Op::StoreProp {
            object: v_param,
            name: s_onfinish,
            value: v_fin_fn,
        },
        false,
    );
    let (_, v_cb_fn) = push_inst(
        &mut m,
        b_run,
        Op::DefineFunc {
            body: f_cb,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let (_, v_ctx_g) = push_inst(
        &mut m,
        b_run,
        Op::TryGetGlobal {
            name: s_ctx,
            default: None,
        },
        true,
    );
    let (_, v_anim_fn) = push_inst(
        &mut m,
        b_run,
        Op::LoadProp {
            object: v_ctx_g,
            name: s_anim,
        },
        true,
    );
    let (anim_call_iid, _) = push_inst(
        &mut m,
        b_run,
        Op::Call {
            callee: v_anim_fn,
            this: Some(v_ctx_g),
            args: vec![v_param, v_cb_fn],
            kind: CallKind::Dynamic,
        },
        false,
    );
    let _ = push_inst(&mut m, b_run, Op::Return { value: None }, false);

    let (_fid_main, b_main) = add_fn_kind(&mut m, "func_main_0", FunctionKind::Function, 3);
    let c_run = m.consts.push(Const::method_ref(fid_run));
    let (_, v_run) = push_inst(&mut m, b_main, Op::LoadConst(c_run), true);
    let _ = push_inst(
        &mut m,
        b_main,
        Op::Call {
            callee: v_run,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        true,
    );
    let _ = push_inst(&mut m, b_main, Op::Return { value: None }, false);

    #[derive(Debug)]
    struct AnimRules;
    impl crate::platform::PlatformNameRules for AnimRules {
        fn is_non_storing_ui_callee(&self, name: &str) -> bool {
            name == "Context.animateTo"
        }
    }

    let anim_summary = crate::summary::Summary::new("Context.animateTo")
        .spawn_callback(1)
        .gap_prop_callback(0, "onFinish")
        .exclusive();
    let model = crate::platform::test_support::TestHostModel::new()
        .with_name_rules(std::sync::Arc::new(AnimRules))
        .with_summary("Context.animateTo", Some(2), anim_summary.clone())
        .with_reactive_model(move |_m, _links, rm| {
            rm.on_finish_syms = Box::new([s_onfinish]);
            rm.animate_to_calls
                .insert(anim_call_iid, (v_param, v_cb_fn));
        })
        .with_view_edges(move |ctx, idx, _gaps| {
            let mut cbs = vec![f_cb];
            for fn_id in
                ctx.resolve_local_object_prop_callbacks(fid_run, v_param, "onFinish", anim_call_iid)
            {
                if !cbs.contains(&fn_id) {
                    cbs.push(fn_id);
                }
            }
            idx.animate_to_calls.insert(anim_call_iid, cbs);
        })
        .into_arc();

    let cfg = TaintConfig {
        sources: vec![crate::driver::SourceSpec::GlobalLoad {
            name: "SECRET_SRC".to_owned(),
        }],
        sinks: vec![
            crate::driver::SinkSpec::Call {
                name: "sink_anim_cb".to_owned(),
            },
            crate::driver::SinkSpec::Call {
                name: "sink_anim_finish".to_owned(),
            },
        ],
        platform_model: Some(model),
        ..TaintConfig::default()
    };
    let rep = crate::run_taint(&m, &cfg);
    assert!(rep.hits.iter().any(|h| h.sink == "sink_anim_cb"));
    assert!(rep.hits.iter().any(|h| h.sink == "sink_anim_finish"));

    let links = ModuleLinkTable::build(&m);
    let rm = std::sync::Arc::new(
        cfg.platform_model
            .as_ref()
            .unwrap()
            .build_reactive_model(&m, &links),
    );
    let base_cg = CallGraph::build_with_reactive(&m, &links, &rm);
    let pta_cfg = PtaConfig {
        reactive_model: Some(std::sync::Arc::clone(&rm)),
        ..PtaConfig::default()
    };
    let (cg, tables, stats) =
        analyze_with_links_and_roots(&m, &links, &base_cg, &pta_cfg, None).into_parts();
    let oracle = Oracle::rung2(Rung2AliasOracle::new(&m, tables, stats));
    let mut reg = SummaryRegistry::with_builtins();
    reg.register("Context.animateTo", Some(2), anim_summary);
    let prob = TaintProblem::new_with_indexed_and_reactive(
        &m,
        std::borrow::Cow::Owned(links),
        ClassPropStores::build(&m),
        &cg,
        oracle,
        &reg,
        &cfg,
        None,
        Some(rm),
    );

    let scope = prob
        .owner_local_env_call_scope(fid_run)
        .expect("Context.animateTo(param_with_onFinish, cb) must keep NewLexEnv non-outliving");
    assert!(scope.get(f_cb.index()) && scope.get(f_fin.index()));
    let env_fact = TaintFact {
        base: TaintBase::Heap(crate::fact::HeapKey::strong(s_env)),
        fields: FieldChain::new().pushed(FieldKey::Named(lex_slot_sym(1)), 5),
    };
    assert!(prob.state_leave_owner_blocks(fid_run, FactId(0), &env_fact));
    assert!(!prob.site_may_reach_unknown(s_param));
}

#[test]
fn dyn_key_per_site_prop_writes_super_init_and_4hop_params() {
    let run_case = |with_unknown_evil_write: bool| -> FieldKey {
        let mut m = Module::new();
        let d_rec = m.sym.intern("Ldyn_site;");
        let cid = ClassId::new(0);
        m.classes.push(ClassData::new(d_rec, d_rec));

        let add_fn_kind = |m: &mut Module,
                           name: &str,
                           kind: FunctionKind,
                           n_params: usize|
         -> (FuncId, BlockId) {
            let sym = m.sym.intern(name);
            let fid = FuncId::new(m.functions.len() as u32);
            let mut fd = FunctionData::new(cid, sym, kind);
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
        let push_inst =
            |m: &mut Module, bid: BlockId, op: Op, with_res: bool| -> (InstId, ValueId) {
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

        let s_start = m.sym.intern("start");
        let s_left = m.sym.intern("left");
        let s_ext = m.sym.intern("EXT_UNK_OBJ");
        let c0 = m.consts.push(Const::Int32(0));
        let c_start = m.consts.push(Const::String(s_start));
        let c_left = m.consts.push(Const::String(s_left));
        let lit_margin = m.consts.push(Const::ObjectLiteral {
            keys: vec![c_start],
            values: vec![c_left],
        });

        // Base constructor writes `this.start = 0`; subclass constructor delegates via `super()`.
        let (base_ctor, b_bc) = add_fn_kind(&mut m, "BaseAlbum", FunctionKind::Constructor, 3);
        let p_bc_this = m.functions[base_ctor.index()].params[2];
        let (_, v_b0) = push_inst(&mut m, b_bc, Op::LoadConst(c0), true);
        let _ = push_inst(
            &mut m,
            b_bc,
            Op::StoreProp {
                object: p_bc_this,
                name: s_start,
                value: v_b0,
            },
            false,
        );
        let _ = push_inst(&mut m, b_bc, Op::Return { value: None }, false);

        let (sub_ctor, b_sc) = add_fn_kind(&mut m, "SubAlbum", FunctionKind::Constructor, 3);
        let p_sc_func = m.functions[sub_ctor.index()].params[0];
        let p_sc_this = m.functions[sub_ctor.index()].params[2];
        let (_, v_sup) = push_inst(
            &mut m,
            b_sc,
            Op::Call {
                callee: p_sc_func,
                this: Some(p_sc_this),
                args: Vec::new(),
                kind: CallKind::Super,
            },
            true,
        );
        let _ = push_inst(&mut m, b_sc, Op::Return { value: Some(v_sup) }, false);

        // 4-hop closed helper chain `h1 -> h2 -> h3 -> h4` ending in `for (let i = startIndex; ; i++)`.
        let (f_h4, b_h4_e) = add_fn_kind(&mut m, "h4_loop", FunctionKind::Function, 4);
        let b_h4_l = BlockId::new(m.blocks.len() as u32);
        m.blocks.push(Block::default());
        m.functions[f_h4.index()].blocks.push(b_h4_l);
        let p_h4_start = m.functions[f_h4.index()].params[3];
        let _ = push_inst(&mut m, b_h4_e, Op::Branch { dest: b_h4_l }, false);
        let e1 = Edge {
            from: b_h4_e,
            kind: EdgeKind::Normal,
        };
        let e2 = Edge {
            from: b_h4_l,
            kind: EdgeKind::Normal,
        };
        m.blocks[b_h4_l.index()].preds.push(e1);
        m.blocks[b_h4_l.index()].preds.push(e2);
        let phi_iid = InstId::new(m.insts.len() as u32);
        let v_phi = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::Inst(phi_iid),
            ty: Ty::Any,
        });
        m.insts.push(Inst {
            op: Op::Phi {
                entries: Vec::new(),
            },
            result: Some(v_phi),
            block: b_h4_l,
            loc: None,
        });
        m.blocks[b_h4_l.index()].insts.push(phi_iid);
        let (_, v_inc) = push_inst(
            &mut m,
            b_h4_l,
            Op::UnaryOp {
                op: UnOp::Inc,
                operand: v_phi,
            },
            true,
        );
        m.insts[phi_iid.index()].op = Op::Phi {
            entries: vec![(e1, p_h4_start), (e2, v_inc)],
        };
        let _ = push_inst(
            &mut m,
            b_h4_l,
            Op::CondBranch {
                cond: v_inc,
                true_dest: b_h4_l,
                false_dest: b_h4_l,
            },
            false,
        );

        let mut next_hop = f_h4;
        for name in ["h3", "h2", "h1"] {
            let (fh, bh) = add_fn_kind(&mut m, name, FunctionKind::Function, 4);
            let p_arg = m.functions[fh.index()].params[3];
            let cm = m.consts.push(Const::method_ref(next_hop));
            let (_, v_cal) = push_inst(&mut m, bh, Op::LoadConst(cm), true);
            let _ = push_inst(
                &mut m,
                bh,
                Op::Call {
                    callee: v_cal,
                    this: None,
                    args: vec![p_arg],
                    kind: CallKind::Direct,
                },
                true,
            );
            let _ = push_inst(&mut m, bh, Op::Return { value: None }, false);
            next_hop = fh;
        }

        let (_fid_main, b_main) = add_fn_kind(&mut m, "func_main_0", FunctionKind::Function, 3);
        // 20 unrelated `{ start: "left" }` object literals + named stores on local objects.
        for _ in 0..20 {
            let (_, vo) = push_inst(&mut m, b_main, Op::AllocObject { shape: lit_margin }, true);
            let (_, vl) = push_inst(&mut m, b_main, Op::LoadConst(c_left), true);
            let _ = push_inst(
                &mut m,
                b_main,
                Op::StoreProp {
                    object: vo,
                    name: s_start,
                    value: vl,
                },
                false,
            );
        }
        if with_unknown_evil_write {
            let (_, v_unk) = push_inst(
                &mut m,
                b_main,
                Op::TryGetGlobal {
                    name: s_ext,
                    default: None,
                },
                true,
            );
            let (_, v_evil) = push_inst(&mut m, b_main, Op::LoadConst(c_left), true);
            let _ = push_inst(
                &mut m,
                b_main,
                Op::StoreProp {
                    object: v_unk,
                    name: s_start,
                    value: v_evil,
                },
                false,
            );
        }

        let empty_members = m.consts.push_array(vec![c0]);
        let (_, v_base_cls) = push_inst(
            &mut m,
            b_main,
            Op::DefineClass(Box::new(DefineClassData {
                ctor: base_ctor,
                heritage: None,
                members: empty_members,
                member_attrs: Vec::new(),
                count: 0,
            })),
            true,
        );
        let (_, v_sub_cls) = push_inst(
            &mut m,
            b_main,
            Op::DefineClass(Box::new(DefineClassData {
                ctor: sub_ctor,
                heritage: Some(v_base_cls),
                members: empty_members,
                member_attrs: Vec::new(),
                count: 0,
            })),
            true,
        );
        let (_, v_sub_inst) = push_inst(
            &mut m,
            b_main,
            Op::Call {
                callee: v_sub_cls,
                this: None,
                args: Vec::new(),
                kind: CallKind::New,
            },
            true,
        );
        let (_, v_sub_start) = push_inst(
            &mut m,
            b_main,
            Op::LoadProp {
                object: v_sub_inst,
                name: s_start,
            },
            true,
        );
        let cm_h1 = m.consts.push(Const::method_ref(next_hop));
        let (_, v_h1) = push_inst(&mut m, b_main, Op::LoadConst(cm_h1), true);
        let _ = push_inst(
            &mut m,
            b_main,
            Op::Call {
                callee: v_h1,
                this: None,
                args: vec![v_sub_start],
                kind: CallKind::Direct,
            },
            true,
        );
        let _ = push_inst(&mut m, b_main, Op::Return { value: None }, false);

        let links = ModuleLinkTable::build(&m);
        let base_cg = CallGraph::build_with_links(&m, &links);
        let (cg, tables, stats) =
            analyze_with_links_and_roots(&m, &links, &base_cg, &PtaConfig::default(), None)
                .into_parts();
        let oracle = Oracle::rung2(Rung2AliasOracle::new(&m, tables, stats));
        let reg = SummaryRegistry::with_builtins();
        let cfg = TaintConfig::default();
        let prob = TaintProblem::new_with_links(&m, links, &cg, oracle, &reg, &cfg);
        prob.classify_dyn_prop_key_precise(v_phi)
    };

    assert_eq!(
        run_case(false),
        FieldKey::AnyIndex,
        "20 unrelated {{ start: 'left' }} literals must not poison SubAlbum.start == 0 across super() + 4-hop params"
    );
    assert_eq!(
        run_case(true),
        FieldKey::AnyDynamic,
        "unknown receiver `unkObj.start = 'left'` must conservatively keep start as AnyDynamic"
    );
}

#[test]
fn owner_local_env_call_scope_traces_async_callee_sealed_put_lex_var() {
    #[derive(Clone, Copy)]
    enum Mode {
        SealedAsyncHelper,
        HelperEscapesInnerClosure,
    }

    let check_mode = |mode: Mode| {
        let mut m = Module::new();
        let d_rec = m.sym.intern("Lasync_get;");
        let s_exp = m.sym.intern("asyncGetData");
        let mut cls = ClassData::new(d_rec, d_rec);
        cls.role = ClassRole::ModuleRecord;
        let cid = ClassId::new(0);
        m.classes.push(cls);
        m.add_module_record(ModuleRecord {
            name: d_rec,
            owner_class: Some(cid),
            entry_func: None,
            kind: ModuleRecordKind::Esm(EsModule {
                module_requests: Vec::new(),
                imports: Vec::new(),
                exports: vec![ExportDecl::Local {
                    local_name: s_exp,
                    export_name: s_exp,
                }],
            }),
        });

        let add_fn_kind = |m: &mut Module,
                           name: &str,
                           kind: FunctionKind,
                           n_params: usize|
         -> (FuncId, BlockId) {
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
        };
        let push_inst =
            |m: &mut Module, bid: BlockId, op: Op, with_res: bool| -> (InstId, ValueId) {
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

        let s_secret = m.sym.intern("SECRET_SRC");
        let s_sink = m.sym.intern("sink_async_cb");
        let s_promise = m.sym.intern("Promise");
        let s_resolve = m.sym.intern("resolve");
        let s_then = m.sym.intern("then");
        let s_saved = m.sym.intern("savedInner");
        let c0 = m.consts.push(Const::Int32(0));

        // `inner_then` inside `asyncGetData`: reads `cb` from `asyncGetData`'s `NewLexEnv` slot 1 and calls `cb()`.
        let (f_inner, b_inner) = add_fn_kind(&mut m, "innerThen", FunctionKind::Arrow, 4);
        let (_, v_read_cb) = push_inst(
            &mut m,
            b_inner,
            Op::GetLexVar {
                env: EnvBase::Current,
                level: 0,
                slot: 1,
                kind: LexEnvKind::Plain,
            },
            true,
        );
        let _ = push_inst(
            &mut m,
            b_inner,
            Op::Call {
                callee: v_read_cb,
                this: None,
                args: Vec::new(),
                kind: CallKind::Dynamic,
            },
            true,
        );
        let _ = push_inst(&mut m, b_inner, Op::Return { value: None }, false);

        // `asyncGetData(cb)`: `NewLexEnv` + `PutLexVar(0, 1, cb)` + `.then(inner_then)` (or `globalThis.savedInner = inner_then`).
        let (f_get_data, b_gd) = add_fn_kind(&mut m, "asyncGetData", FunctionKind::Async, 4);
        let p_gd_cb = m.functions[f_get_data.index()].params[3];
        let _ = push_inst(
            &mut m,
            b_gd,
            Op::NewLexEnv {
                parent: EnvBase::Current,
                num_vars: 2,
                kind: LexEnvKind::Plain,
            },
            true,
        );
        let _ = push_inst(
            &mut m,
            b_gd,
            Op::PutLexVar {
                env: EnvBase::Current,
                level: 0,
                slot: 1,
                value: p_gd_cb,
                kind: LexEnvKind::Plain,
            },
            false,
        );
        let (_, v_inner_fn) = push_inst(
            &mut m,
            b_gd,
            Op::DefineFunc {
                body: f_inner,
                env: EnvBase::Current,
                captures: Vec::new(),
                length: 1,
            },
            true,
        );
        match mode {
            Mode::SealedAsyncHelper => {
                let (_, v_pg) = push_inst(
                    &mut m,
                    b_gd,
                    Op::TryGetGlobal {
                        name: s_promise,
                        default: None,
                    },
                    true,
                );
                let (_, v_rf) = push_inst(
                    &mut m,
                    b_gd,
                    Op::LoadProp {
                        object: v_pg,
                        name: s_resolve,
                    },
                    true,
                );
                let (_, vc0) = push_inst(&mut m, b_gd, Op::LoadConst(c0), true);
                let (_, vp) = push_inst(
                    &mut m,
                    b_gd,
                    Op::Call {
                        callee: v_rf,
                        this: Some(v_pg),
                        args: vec![vc0],
                        kind: CallKind::Dynamic,
                    },
                    true,
                );
                let (_, v_tf) = push_inst(
                    &mut m,
                    b_gd,
                    Op::LoadProp {
                        object: vp,
                        name: s_then,
                    },
                    true,
                );
                let _ = push_inst(
                    &mut m,
                    b_gd,
                    Op::Call {
                        callee: v_tf,
                        this: Some(vp),
                        args: vec![v_inner_fn],
                        kind: CallKind::Dynamic,
                    },
                    true,
                );
            }
            Mode::HelperEscapesInnerClosure => {
                let _ = push_inst(
                    &mut m,
                    b_gd,
                    Op::StoreGlobal {
                        name: s_saved,
                        value: v_inner_fn,
                    },
                    false,
                );
            }
        }
        let _ = push_inst(&mut m, b_gd, Op::Return { value: None }, false);

        // `cb_owner` inside `owner` (`loadData`): reads `owner`'s `NewLexEnv` slot 1 and calls `sink_async_cb`.
        let (f_cb_own, b_cbo) = add_fn_kind(&mut m, "cbOwner", FunctionKind::Arrow, 3);
        let (_, v_cap) = push_inst(
            &mut m,
            b_cbo,
            Op::GetLexVar {
                env: EnvBase::Current,
                level: 0,
                slot: 1,
                kind: LexEnvKind::Plain,
            },
            true,
        );
        let (_, v_sink) = push_inst(
            &mut m,
            b_cbo,
            Op::TryGetGlobal {
                name: s_sink,
                default: None,
            },
            true,
        );
        let _ = push_inst(
            &mut m,
            b_cbo,
            Op::Call {
                callee: v_sink,
                this: None,
                args: vec![v_cap],
                kind: CallKind::Direct,
            },
            true,
        );
        let _ = push_inst(&mut m, b_cbo, Op::Return { value: None }, false);

        let (f_owner, b_own) = add_fn_kind(&mut m, "loadData", FunctionKind::Async, 3);
        let (s_own_env, _) = push_inst(
            &mut m,
            b_own,
            Op::NewLexEnv {
                parent: EnvBase::Current,
                num_vars: 2,
                kind: LexEnvKind::Plain,
            },
            true,
        );
        let (_, v_sec) = push_inst(
            &mut m,
            b_own,
            Op::TryGetGlobal {
                name: s_secret,
                default: None,
            },
            true,
        );
        let _ = push_inst(
            &mut m,
            b_own,
            Op::PutLexVar {
                env: EnvBase::Current,
                level: 0,
                slot: 1,
                value: v_sec,
                kind: LexEnvKind::Plain,
            },
            false,
        );
        let (_, v_cbo_fn) = push_inst(
            &mut m,
            b_own,
            Op::DefineFunc {
                body: f_cb_own,
                env: EnvBase::Current,
                captures: Vec::new(),
                length: 0,
            },
            true,
        );
        let (_, v_gd_mod) = push_inst(
            &mut m,
            b_own,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::Local,
            },
            true,
        );
        let _ = push_inst(
            &mut m,
            b_own,
            Op::Call {
                callee: v_gd_mod,
                this: None,
                args: vec![v_cbo_fn],
                kind: CallKind::Dynamic,
            },
            true,
        );
        let _ = push_inst(&mut m, b_own, Op::Return { value: None }, false);

        let (_fid_main, b_main) = add_fn_kind(&mut m, "func_main_0", FunctionKind::Function, 3);
        let cm_gd = m.consts.push(Const::method_ref(f_get_data));
        let (_, v_gd_ref) = push_inst(&mut m, b_main, Op::LoadConst(cm_gd), true);
        let _ = push_inst(
            &mut m,
            b_main,
            Op::StoreModuleVar {
                index: 0,
                value: v_gd_ref,
            },
            false,
        );
        let cm_own = m.consts.push(Const::method_ref(f_owner));
        let (_, v_own_ref) = push_inst(&mut m, b_main, Op::LoadConst(cm_own), true);
        let _ = push_inst(
            &mut m,
            b_main,
            Op::Call {
                callee: v_own_ref,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
            true,
        );
        if matches!(mode, Mode::HelperEscapesInnerClosure) {
            let (_, v_saved) = push_inst(
                &mut m,
                b_main,
                Op::TryGetGlobal {
                    name: s_saved,
                    default: None,
                },
                true,
            );
            let _ = push_inst(
                &mut m,
                b_main,
                Op::Call {
                    callee: v_saved,
                    this: None,
                    args: Vec::new(),
                    kind: CallKind::Dynamic,
                },
                true,
            );
        }
        let _ = push_inst(&mut m, b_main, Op::Return { value: None }, false);

        let cfg = TaintConfig {
            sources: vec![crate::driver::SourceSpec::GlobalLoad {
                name: "SECRET_SRC".to_owned(),
            }],
            sinks: vec![crate::driver::SinkSpec::Call {
                name: "sink_async_cb".to_owned(),
            }],
            ..TaintConfig::default()
        };
        let rep = crate::run_taint(&m, &cfg);
        assert_eq!(rep.alias_rung_used, 2);
        assert!(
            rep.hits.iter().any(|h| h.sink == "sink_async_cb"),
            "sink_async_cb must fire in both sealed and escaped modes: {:?}",
            rep.hits
        );

        let links = ModuleLinkTable::build(&m);
        let base_cg = CallGraph::build_with_links(&m, &links);
        let (cg, tables, stats) =
            analyze_with_links_and_roots(&m, &links, &base_cg, &PtaConfig::default(), None)
                .into_parts();
        let oracle = Oracle::rung2(Rung2AliasOracle::new(&m, tables, stats));
        let reg = SummaryRegistry::with_builtins();
        let prob = TaintProblem::new_with_links(&m, links, &cg, oracle, &reg, &cfg);
        let env_fact = TaintFact {
            base: TaintBase::Heap(crate::fact::HeapKey::strong(s_own_env)),
            fields: FieldChain::new().pushed(FieldKey::Named(lex_slot_sym(1)), 5),
        };
        match mode {
            Mode::SealedAsyncHelper => {
                let scope = prob.owner_local_env_call_scope(f_owner).expect(
                    "sealed async getData PutLexVar must keep owner NewLexEnv non-outliving",
                );
                assert!(scope.get(f_get_data.index()));
                assert!(scope.get(f_inner.index()));
                assert!(scope.get(f_cb_own.index()));
                assert!(prob.state_leave_owner_blocks(f_owner, FactId(0), &env_fact));
            }
            Mode::HelperEscapesInnerClosure => {
                assert!(
                    prob.owner_local_env_call_scope(f_owner).is_none(),
                    "escaping inner closure from asyncGetData must invalidate owner_local_env_call_scope"
                );
                assert!(!prob.state_leave_owner_blocks(f_owner, FactId(0), &env_fact));
            }
        }
    };

    check_mode(Mode::SealedAsyncHelper);
    check_mode(Mode::HelperEscapesInnerClosure);
}
