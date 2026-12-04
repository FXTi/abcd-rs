//! Hermes V1 coroutine desugaring, lexical-frame, and multi-way switch emission tests:
//! - Hermes V1 (`v98`–`v99`) `function*`, `async function`, and `async` arrow
//!   state-machine desugaring (`hbc_v1_coro`), formal parameter `(p1, p2)` /
//!   `arguments[0..1]` binding, trailing `Unreachable` blocks, and sound bailout.
//! - Cross-switch-arm shared terminal yield-tail duplication inside `TryRegion`.
//! - Pure `Return`-island absorption across non-contiguous `TryRegion` spans.
//! - Unfolded `Op::ThrowIfNotObject` runtime `TypeError` guard preservation vs
//!   folded `for..of` guard elision.
//! - Hopped-parent / sibling `EnvBase::Value` lexical frame disambiguation,
//!   per-call child-captured unwritten `NewLexEnv` slot declarations, and
//!   placeholder object-literal own-key overwrite (`{value: x, done: true}`).
//! - `256 KiB` thread-stack safety and `N20` bit-exact determinism.

use crate::common::*;
use erek_decompile::emit::{EmitOptions, decompile_module, decompile_module_to_writer};
use erek_ir::consts::Const;
use erek_ir::module::FunctionKind;
use erek_ir::op::{CallKind, CmpOp, EnvBase, LexEnvKind, Op, OwnStoreKind, UnOp};
use erek_ir::{BlockId, FrameAbi, FuncId, Module, SwitchData, ValueId, verify_module};

fn load_str(m: &mut Module, b: BlockId, s: &str) -> ValueId {
    let sym = m.sym.intern(s);
    let cid = m.consts.intern(Const::String(sym));
    emit(m, b, Op::LoadConst(cid))
}

fn load_undef(m: &mut Module, b: BlockId) -> ValueId {
    let cid = m.consts.intern(Const::Undefined);
    emit(m, b, Op::LoadConst(cid))
}

fn emit_throw(m: &mut Module, b: BlockId, value: ValueId) {
    emit_void(m, b, Op::Throw { value });
    emit_void(m, b, Op::Unreachable);
}

fn run_on_256k_stack<F>(name: &str, f: F)
where
    F: FnOnce() + Send,
{
    std::thread::scope(|s| {
        let handle = std::thread::Builder::new()
            .name(name.to_string())
            .stack_size(256 * 1024)
            .spawn_scoped(s, f)
            .expect("spawn 256 KiB stack thread");
        handle
            .join()
            .expect("256 KiB thread must complete without stack overflow");
    });
}

fn add_hermes_func(m: &mut Module, name: &str, kind: FunctionKind) -> FuncId {
    let f = add_func_kind(m, name, kind);
    m.func_mut(f).unwrap().frame_abi = FrameAbi::HERMES_DEFAULT;
    f
}

fn emit_closure(m: &mut Module, b: BlockId, body: FuncId, env: EnvBase, length: u16) -> ValueId {
    let def = emit(
        m,
        b,
        Op::DefineFunc {
            body,
            env,
            captures: Vec::new(),
            length,
        },
    );
    emit(m, b, Op::AllocClosure { func: def })
}

fn emit_iter_result(m: &mut Module, b: BlockId, val: ValueId, done: bool) -> ValueId {
    let k_val = m.sym.intern("value");
    let k_done = m.sym.intern("done");
    let shape = const_object(
        m,
        vec![Const::String(k_val), Const::String(k_done)],
        vec![Const::Null, Const::Bool(done)],
    );
    let obj = emit(m, b, Op::AllocObject { shape });
    emit_void(
        m,
        b,
        Op::StoreOwnPropName {
            object: obj,
            name: k_val,
            value: val,
            kind: OwnStoreKind::OwnProp,
        },
    );
    obj
}

fn emit_switch(
    m: &mut Module,
    b: BlockId,
    disc: ValueId,
    cases: Vec<(f64, BlockId)>,
    default_dest: BlockId,
) {
    let mut ir_cases = Vec::with_capacity(cases.len());
    for (num, target) in cases {
        let cid = m.consts.intern(Const::Number(num.to_bits()));
        link(m, b, target);
        ir_cases.push((cid, target));
    }
    link(m, b, default_dest);
    emit_void(
        m,
        b,
        Op::Switch(Box::new(SwitchData {
            discriminant: disc,
            cases: ir_cases,
            default_dest,
        })),
    );
}

fn add_v1_coro_helpers(m: &mut Module) -> (FuncId, FuncId) {
    let cg = add_hermes_func(m, "__erek_hbc_create_generator", FunctionKind::Function);
    let cg_b = entry_of(m, cg);
    let _cg_this = add_param(m, cg);
    let cg_step = add_param(m, cg);
    emit_void(
        m,
        cg_b,
        Op::Return {
            value: Some(cg_step),
        },
    );

    let sa = add_hermes_func(m, "__erek_hbc_spawn_async", FunctionKind::Function);
    let sa_b = entry_of(m, sa);
    let _sa_this = add_param(m, sa);
    let sa_gen = add_param(m, sa);
    let _sa_t = add_param(m, sa);
    let _sa_a = add_param(m, sa);
    emit_void(
        m,
        sa_b,
        Op::Return {
            value: Some(sa_gen),
        },
    );

    (cg, sa)
}

/// Build a canonical V1 generator wrapper + `(action, value)` step state machine
/// with `n_yields` sequential suspension states (`yield 0`, `yield 1`, ..., `return`).
fn build_v1_coro_pair(
    m: &mut Module,
    cg_helper: FuncId,
    parent_env: ValueId,
    gen_name: &str,
    n_yields: usize,
    use_formal_params: bool,
) -> (FuncId, FuncId) {
    let gen_fid = add_hermes_func(m, gen_name, FunctionKind::Function);
    let step_fid = add_hermes_func(m, &format!("{gen_name}_step"), FunctionKind::Function);

    // Outer generator wrapper:
    let gb = entry_of(m, gen_fid);
    let g_this = add_param(m, gen_fid);
    let g_p1 = add_param(m, gen_fid);
    let g_entry_env = emit(
        m,
        gb,
        Op::GetEnv {
            env: EnvBase::Current,
            level: 0,
        },
    );
    // Slots: 0=this, 1=p1, 2=exec_state, 3=inner_state, 4=recv_slot, 5=is_ret, 6=err_slot
    let g_env = emit(
        m,
        gb,
        Op::NewLexEnv {
            parent: EnvBase::Value(g_entry_env),
            num_vars: 7,
            kind: LexEnvKind::Plain,
        },
    );
    for (slot, val) in [(0u16, g_this), (1u16, g_p1)] {
        emit_void(
            m,
            gb,
            Op::PutLexVar {
                env: EnvBase::Value(g_env),
                level: 0,
                slot,
                value: val,
                kind: LexEnvKind::Plain,
            },
        );
    }
    for slot in [2u16, 3u16] {
        let z = load_number(m, gb, 0.0);
        emit_void(
            m,
            gb,
            Op::PutLexVar {
                env: EnvBase::Value(g_env),
                level: 0,
                slot,
                value: z,
                kind: LexEnvKind::Plain,
            },
        );
    }
    let cg_cls = emit_closure(m, gb, cg_helper, EnvBase::Current, 1);
    let step_cls = emit_closure(m, gb, step_fid, EnvBase::Value(g_env), 2);
    let gen_obj = emit(
        m,
        gb,
        Op::Call {
            callee: cg_cls,
            this: None,
            args: vec![step_cls],
            kind: CallKind::Direct,
        },
    );
    emit_void(
        m,
        gb,
        Op::Return {
            value: Some(gen_obj),
        },
    );
    let _ = parent_env;

    // Inner step closure:
    let sb = entry_of(m, step_fid);
    let _s_this = add_param(m, step_fid);
    let (act_v, val_v) = if use_formal_params {
        let p_act = add_param(m, step_fid);
        let p_val = add_param(m, step_fid);
        (p_act, p_val)
    } else {
        let args0 = emit(m, sb, Op::GetUnmappedArgs);
        let k0 = load_number(m, sb, 0.0);
        let a = emit(
            m,
            sb,
            Op::LoadPropDyn {
                object: args0,
                key: k0,
            },
        );
        let args1 = emit(m, sb, Op::GetUnmappedArgs);
        let k1 = load_number(m, sb, 1.0);
        let v = emit(
            m,
            sb,
            Op::LoadPropDyn {
                object: args1,
                key: k1,
            },
        );
        (a, v)
    };
    let s_env = emit(
        m,
        sb,
        Op::GetEnv {
            env: EnvBase::Current,
            level: 0,
        },
    );
    let exec_v = emit(
        m,
        sb,
        Op::GetLexVar {
            env: EnvBase::Value(s_env),
            level: 0,
            slot: 2,
            kind: LexEnvKind::Plain,
        },
    );

    let b_exec2 = add_block(m, step_fid);
    let b_exec3 = add_block(m, step_fid);
    let b_try_head = add_block(m, step_fid);
    let b_catch = add_block(m, step_fid);
    let b_after_switch = add_block(m, step_fid);

    emit_switch(
        m,
        sb,
        exec_v,
        vec![(2.0, b_exec2), (3.0, b_exec3)],
        b_try_head,
    );

    // case 2: executing generator TypeError
    let c3_2 = load_number(m, b_exec2, 3.0);
    emit_void(
        m,
        b_exec2,
        Op::PutLexVar {
            env: EnvBase::Value(s_env),
            level: 0,
            slot: 2,
            value: c3_2,
            kind: LexEnvKind::Plain,
        },
    );
    let err_msg = load_str(m, b_exec2, "executing");
    emit_throw(m, b_exec2, err_msg);

    // case 3: completed generator
    let b_e3_throw = add_block(m, step_fid);
    let b_e3_ret = add_block(m, step_fid);
    let b_e3_def = add_block(m, step_fid);
    emit_switch(
        m,
        b_exec3,
        act_v,
        vec![(1.0, b_e3_throw), (2.0, b_e3_ret)],
        b_e3_def,
    );
    emit_throw(m, b_e3_throw, val_v);
    let r3 = emit_iter_result(m, b_e3_ret, val_v, true);
    emit_void(m, b_e3_ret, Op::Return { value: Some(r3) });
    let u3 = load_undef(m, b_e3_def);
    let r3d = emit_iter_result(m, b_e3_def, u3, true);
    emit_void(m, b_e3_def, Op::Return { value: Some(r3d) });

    // Trailing unreachable block after outer switch (triggers `trim_trailing_unreachable_nodes`!):
    link(m, b_e3_def, b_after_switch);
    let _ = m.block_mut(b_after_switch).unwrap().preds.pop();
    emit_void(m, b_after_switch, Op::Unreachable);

    // default: try { exec_state = 2; switch (inner_state) { ... } } catch (e) { ... }
    let mut protected = vec![b_try_head];
    let c2 = load_number(m, b_try_head, 2.0);
    emit_void(
        m,
        b_try_head,
        Op::PutLexVar {
            env: EnvBase::Value(s_env),
            level: 0,
            slot: 2,
            value: c2,
            kind: LexEnvKind::Plain,
        },
    );

    let k_total = n_yields + 1;
    let mut state_entries = Vec::with_capacity(k_total);
    for _ in 0..k_total {
        state_entries.push(add_block(m, step_fid));
    }
    if k_total == 1 {
        link(m, b_try_head, state_entries[0]);
        emit_void(
            m,
            b_try_head,
            Op::Branch {
                dest: state_entries[0],
            },
        );
    } else {
        let inner_v = emit(
            m,
            b_try_head,
            Op::GetLexVar {
                env: EnvBase::Value(s_env),
                level: 0,
                slot: 3,
                kind: LexEnvKind::Plain,
            },
        );
        let mut cases = Vec::with_capacity(n_yields);
        for (k, &entry_bb) in state_entries.iter().enumerate().take(n_yields) {
            cases.push((k as f64, entry_bb));
        }
        emit_switch(m, b_try_head, inner_v, cases, state_entries[n_yields]);
    }

    for (k, &st_bb) in state_entries.iter().enumerate() {
        protected.push(st_bb);
        let b_throw = add_block(m, step_fid);
        let b_def = add_block(m, step_fid);
        let b_ret = add_block(m, step_fid);
        let b_cont = add_block(m, step_fid);
        protected.extend([b_throw, b_def, b_ret, b_cont]);

        emit_switch(m, st_bb, act_v, vec![(1.0, b_throw)], b_def);

        let c3_t = load_number(m, b_throw, 3.0);
        emit_void(
            m,
            b_throw,
            Op::PutLexVar {
                env: EnvBase::Value(s_env),
                level: 0,
                slot: 2,
                value: c3_t,
                kind: LexEnvKind::Plain,
            },
        );
        emit_throw(m, b_throw, val_v);

        emit_void(
            m,
            b_def,
            Op::PutLexVar {
                env: EnvBase::Value(s_env),
                level: 0,
                slot: 4,
                value: val_v,
                kind: LexEnvKind::Plain,
            },
        );
        let recv_tmp = emit(
            m,
            b_def,
            Op::GetLexVar {
                env: EnvBase::Value(s_env),
                level: 0,
                slot: 4,
                kind: LexEnvKind::Plain,
            },
        );
        let two = load_number(m, b_def, 2.0);
        let is_ret = emit(
            m,
            b_def,
            Op::Compare {
                op: CmpOp::StrictEq,
                lhs: act_v,
                rhs: two,
            },
        );
        emit_void(
            m,
            b_def,
            Op::PutLexVar {
                env: EnvBase::Value(s_env),
                level: 0,
                slot: 5,
                value: is_ret,
                kind: LexEnvKind::Plain,
            },
        );
        let is_ret_read = emit(
            m,
            b_def,
            Op::GetLexVar {
                env: EnvBase::Value(s_env),
                level: 0,
                slot: 5,
                kind: LexEnvKind::Plain,
            },
        );
        link(m, b_def, b_ret);
        link(m, b_def, b_cont);
        emit_void(
            m,
            b_def,
            Op::CondBranch {
                cond: is_ret_read,
                true_dest: b_ret,
                false_dest: b_cont,
            },
        );

        let c3_r = load_number(m, b_ret, 3.0);
        emit_void(
            m,
            b_ret,
            Op::PutLexVar {
                env: EnvBase::Value(s_env),
                level: 0,
                slot: 2,
                value: c3_r,
                kind: LexEnvKind::Plain,
            },
        );
        let rr = emit_iter_result(m, b_ret, recv_tmp, true);
        emit_void(m, b_ret, Op::Return { value: Some(rr) });

        if k < n_yields {
            let base = if k == 0 {
                emit(
                    m,
                    b_cont,
                    Op::GetLexVar {
                        env: EnvBase::Value(s_env),
                        level: 0,
                        slot: 1,
                        kind: LexEnvKind::Plain,
                    },
                )
            } else {
                recv_tmp
            };
            let kn = load_number(m, b_cont, (k + 1) as f64);
            let yval = add(m, b_cont, base, kn);
            let next_st = load_number(m, b_cont, (k + 1) as f64);
            emit_void(
                m,
                b_cont,
                Op::PutLexVar {
                    env: EnvBase::Value(s_env),
                    level: 0,
                    slot: 3,
                    value: next_st,
                    kind: LexEnvKind::Plain,
                },
            );
            let c1 = load_number(m, b_cont, 1.0);
            emit_void(
                m,
                b_cont,
                Op::PutLexVar {
                    env: EnvBase::Value(s_env),
                    level: 0,
                    slot: 2,
                    value: c1,
                    kind: LexEnvKind::Plain,
                },
            );
            let yr = emit_iter_result(m, b_cont, yval, false);
            emit_void(m, b_cont, Op::Return { value: Some(yr) });
        } else {
            let fin_val = if n_yields > 0 {
                recv_tmp
            } else {
                emit(
                    m,
                    b_cont,
                    Op::GetLexVar {
                        env: EnvBase::Value(s_env),
                        level: 0,
                        slot: 1,
                        kind: LexEnvKind::Plain,
                    },
                )
            };
            let c3_f = load_number(m, b_cont, 3.0);
            emit_void(
                m,
                b_cont,
                Op::PutLexVar {
                    env: EnvBase::Value(s_env),
                    level: 0,
                    slot: 2,
                    value: c3_f,
                    kind: LexEnvKind::Plain,
                },
            );
            let fr = emit_iter_result(m, b_cont, fin_val, true);
            emit_void(m, b_cont, Op::Return { value: Some(fr) });
        }
    }

    let exc = add_exception_param(m, b_catch);
    add_try(m, step_fid, protected, b_catch, exc);
    emit_void(
        m,
        b_catch,
        Op::PutLexVar {
            env: EnvBase::Value(s_env),
            level: 0,
            slot: 6,
            value: exc,
            kind: LexEnvKind::Plain,
        },
    );
    let c3_c = load_number(m, b_catch, 3.0);
    emit_void(
        m,
        b_catch,
        Op::PutLexVar {
            env: EnvBase::Value(s_env),
            level: 0,
            slot: 2,
            value: c3_c,
            kind: LexEnvKind::Plain,
        },
    );
    let err_read = emit(
        m,
        b_catch,
        Op::GetLexVar {
            env: EnvBase::Value(s_env),
            level: 0,
            slot: 6,
            kind: LexEnvKind::Plain,
        },
    );
    emit_throw(m, b_catch, err_read);

    (gen_fid, step_fid)
}

#[test]
fn v1_generator_async_and_async_arrow_desugar_cleanly() {
    let mut m = mk_module();
    let main_fn = add_hermes_func(&mut m, "global", FunctionKind::Function);
    let (cg_helper, sa_helper) = add_v1_coro_helpers(&mut m);

    let mb = entry_of(&m, main_fn);
    let _m_this = add_param(&mut m, main_fn);
    let m_entry = emit(
        &mut m,
        mb,
        Op::GetEnv {
            env: EnvBase::Current,
            level: 0,
        },
    );
    let m_env = emit(
        &mut m,
        mb,
        Op::NewLexEnv {
            parent: EnvBase::Value(m_entry),
            num_vars: 2,
            kind: LexEnvKind::Plain,
        },
    );

    // 1. Standalone generator (`use_formal_params: true`):
    let (gen_fid, _) = build_v1_coro_pair(&mut m, cg_helper, m_env, "genFn", 2, true);
    let gen_cls = emit_closure(&mut m, mb, gen_fid, EnvBase::Value(m_env), 1);
    let s_gen = m.sym.intern("genFn");
    emit_void(
        &mut m,
        mb,
        Op::StoreGlobal {
            name: s_gen,
            value: gen_cls,
        },
    );

    // 2. Paired `async function` via parent lexical slot (`use_formal_params: false`):
    let (backing_gen, _) = build_v1_coro_pair(&mut m, cg_helper, m_env, "_anon_async", 2, false);
    let backing_cls = emit_closure(&mut m, mb, backing_gen, EnvBase::Value(m_env), 1);
    emit_void(
        &mut m,
        mb,
        Op::PutLexVar {
            env: EnvBase::Value(m_env),
            level: 0,
            slot: 0,
            value: backing_cls,
            kind: LexEnvKind::Plain,
        },
    );

    let async_fid = add_hermes_func(&mut m, "asyncFn", FunctionKind::Function);
    let ab = entry_of(&m, async_fid);
    let a_this = add_param(&mut m, async_fid);
    let _a_p1 = add_param(&mut m, async_fid);
    let a_env = emit(
        &mut m,
        ab,
        Op::GetEnv {
            env: EnvBase::Current,
            level: 0,
        },
    );
    let gen_slot_read = emit(
        &mut m,
        ab,
        Op::GetLexVar {
            env: EnvBase::Value(a_env),
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
    );
    let sa_cls = emit_closure(&mut m, ab, sa_helper, EnvBase::Current, 3);
    let a_args = emit(&mut m, ab, Op::GetUnmappedArgs);
    let prom = emit(
        &mut m,
        ab,
        Op::Call {
            callee: sa_cls,
            this: None,
            args: vec![gen_slot_read, a_this, a_args],
            kind: CallKind::Direct,
        },
    );
    emit_void(&mut m, ab, Op::Return { value: Some(prom) });

    let async_cls = emit_closure(&mut m, mb, async_fid, EnvBase::Value(m_env), 1);
    let s_async = m.sym.intern("asyncFn");
    emit_void(
        &mut m,
        mb,
        Op::StoreGlobal {
            name: s_async,
            value: async_cls,
        },
    );

    // 3. Inline `FunctionKind::Arrow` async wrapper -> upgrades to `FunctionKind::AsyncArrow`:
    let (arr_gen, _) = build_v1_coro_pair(&mut m, cg_helper, m_env, "_anon_arrow", 1, true);
    let arr_fid = add_hermes_func(&mut m, "", FunctionKind::Arrow);
    let arb = entry_of(&m, arr_fid);
    let ar_this = add_param(&mut m, arb_func_id(arr_fid));
    let _ar_p1 = add_param(&mut m, arr_fid);
    let arr_gen_cls = emit_closure(&mut m, arb, arr_gen, EnvBase::Current, 1);
    let sa_cls2 = emit_closure(&mut m, arb, sa_helper, EnvBase::Current, 3);
    let ar_args = emit(&mut m, arb, Op::GetUnmappedArgs);
    let ar_prom = emit(
        &mut m,
        arb,
        Op::Call {
            callee: sa_cls2,
            this: None,
            args: vec![arr_gen_cls, ar_this, ar_args],
            kind: CallKind::Direct,
        },
    );
    emit_void(
        &mut m,
        arb,
        Op::Return {
            value: Some(ar_prom),
        },
    );

    let arr_cls = emit_closure(&mut m, mb, arr_fid, EnvBase::Value(m_env), 1);
    let s_arr = m.sym.intern("asyncArrow");
    emit_void(
        &mut m,
        mb,
        Op::StoreGlobal {
            name: s_arr,
            value: arr_cls,
        },
    );

    let undef = load_undef(&mut m, mb);
    emit_void(&mut m, mb, Op::Return { value: Some(undef) });

    let vr = verify_module(&m);
    assert!(vr.is_ok(), "verify_module failed: {:?}", vr.errors);
    let d = decompile_module(&m, &EmitOptions::default());
    assert!(
        d.text.contains("function* genFn(p1)"),
        "expected V1 generator wrapper to desugar into `function* genFn(p1)`, got:\n{}",
        d.text
    );
    assert!(
        d.text.contains("yield ") && d.text.contains("await "),
        "expected desugared `yield` and `await` expressions, got:\n{}",
        d.text
    );
    assert!(
        d.text.contains("async function asyncFn(p1)"),
        "expected V1 spawnAsync wrapper to desugar into `async function asyncFn(p1)`, got:\n{}",
        d.text
    );
    assert!(
        d.text.contains("async (p1) => {"),
        "expected Arrow spawnAsync wrapper to upgrade into `async (p1) =>`, got:\n{}",
        d.text
    );
    assert!(
        !d.text.contains("__erek_hbc_create_generator")
            && !d.text.contains("__erek_hbc_spawn_async"),
        "expected consumed V1 coroutine helpers to disappear from inline output, got:\n{}",
        d.text
    );
    assert_eq!(d.stats.folds.gen_driver_sites, 1);
    assert_eq!(d.stats.folds.async_machine_sites, 2);
}

#[inline]
fn arb_func_id(fid: FuncId) -> FuncId {
    fid
}

#[test]
fn v1_cross_switch_arm_shared_yield_tail_and_non_contiguous_return_island() {
    let mut m = mk_module();

    // Part A: Cross-switch-arm shared terminal `return` tail inside a `TryRegion`
    let f_sw = add_hermes_func(&mut m, "sharedSwitchTail", FunctionKind::Function);
    let b0 = entry_of(&m, f_sw);
    let _this = add_param(&mut m, f_sw);
    let p_state = add_param(&mut m, f_sw);
    let p_x = add_param(&mut m, f_sw);

    let b_c0 = add_block(&mut m, f_sw);
    let b_def = add_block(&mut m, f_sw);
    let b_shared_tail = add_block(&mut m, f_sw);
    let b_catch = add_block(&mut m, f_sw);

    emit_switch(&mut m, b0, p_state, vec![(0.0, b_c0)], b_def);

    let one = load_number(&mut m, b_c0, 1.0);
    let v_c0 = add(&mut m, b_c0, p_x, one);
    link(&mut m, b_c0, b_shared_tail);
    emit_void(
        &mut m,
        b_c0,
        Op::Branch {
            dest: b_shared_tail,
        },
    );

    let two = load_number(&mut m, b_def, 2.0);
    let v_def = add(&mut m, b_def, p_x, two);
    link(&mut m, b_def, b_shared_tail);
    emit_void(
        &mut m,
        b_def,
        Op::Branch {
            dest: b_shared_tail,
        },
    );

    let preds = m.block(b_shared_tail).unwrap().preds.clone();
    let phi = emit(
        &mut m,
        b_shared_tail,
        Op::Phi {
            entries: vec![(preds[0], v_c0), (preds[1], v_def)],
        },
    );
    let iter_obj = emit_iter_result(&mut m, b_shared_tail, phi, false);
    emit_void(
        &mut m,
        b_shared_tail,
        Op::Return {
            value: Some(iter_obj),
        },
    );

    let exc = add_exception_param(&mut m, b_catch);
    add_try(
        &mut m,
        f_sw,
        vec![b0, b_c0, b_def, b_shared_tail],
        b_catch,
        exc,
    );
    emit_throw(&mut m, b_catch, exc);

    // Part B: Non-contiguous `TryRegion` separated by a pure unprotected `Return` island
    let f_isl = add_hermes_func(&mut m, "returnIslandInTry", FunctionKind::Function);
    let i_entry = entry_of(&m, f_isl);
    let _i_this = add_param(&mut m, f_isl);
    let i_cond = add_param(&mut m, f_isl);
    let i_callee = add_param(&mut m, f_isl);

    let i_ret_island = add_block(&mut m, f_isl); // unprotected pure return between protected blocks!
    let i_prot2 = add_block(&mut m, f_isl);
    let i_catch = add_block(&mut m, f_isl);

    let is_t = emit(
        &mut m,
        i_entry,
        Op::UnaryOp {
            op: UnOp::IsTrue,
            operand: i_cond,
        },
    );
    link(&mut m, i_entry, i_ret_island);
    link(&mut m, i_entry, i_prot2);
    emit_void(
        &mut m,
        i_entry,
        Op::CondBranch {
            cond: is_t,
            true_dest: i_ret_island,
            false_dest: i_prot2,
        },
    );

    let early = load_number(&mut m, i_ret_island, 42.0);
    emit_void(&mut m, i_ret_island, Op::Return { value: Some(early) });

    let called = emit(
        &mut m,
        i_prot2,
        Op::Call {
            callee: i_callee,
            this: None,
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        i_prot2,
        Op::Return {
            value: Some(called),
        },
    );

    let i_exc = add_exception_param(&mut m, i_catch);
    // Note `i_ret_island` is NOT in `protected`, creating a non-contiguous protected span `[i_entry, i_prot2]`.
    add_try(&mut m, f_isl, vec![i_entry, i_prot2], i_catch, i_exc);
    emit_void(&mut m, i_catch, Op::Return { value: Some(i_exc) });

    let vr = verify_module(&m);
    assert!(vr.is_ok(), "verify_module failed: {:?}", vr.errors);
    let d = decompile_module(&m, &EmitOptions::default());
    assert_eq!(
        d.stats.structure.try_splits, 0,
        "pure Return island should absorb cleanly without splitting TryRegion:\n{}",
        d.text
    );
    assert!(
        !d.text.contains("value: null, done: false, value:"),
        "placeholder object literal key `value` must be overwritten in place:\n{}",
        d.text
    );
    assert!(
        d.text.contains("{value: ") && d.text.contains(", done: false}"),
        "expected clean `{{value: ..., done: false}}` object literal:\n{}",
        d.text
    );
}

#[test]
fn unfolded_throw_if_not_object_emits_runtime_typeerror_guard() {
    let mut m = mk_module();
    let f = add_hermes_func(&mut m, "checkObj", FunctionKind::Function);
    let b = entry_of(&m, f);
    let _this = add_param(&mut m, f);
    let p_val = add_param(&mut m, f);

    emit_void(&mut m, b, Op::ThrowIfNotObject { value: p_val });
    emit_void(&mut m, b, Op::Return { value: Some(p_val) });

    let vr = verify_module(&m);
    assert!(vr.is_ok(), "verify_module failed: {:?}", vr.errors);
    let d = decompile_module(&m, &EmitOptions::default());
    assert!(
        d.text.contains("TypeError(\"Object expected\")"),
        "unfolded ThrowIfNotObject must emit runtime TypeError guard:\n{}",
        d.text
    );
    assert!(
        d.text.contains("typeof p1 !== \"object\"")
            && d.text.contains("typeof p1 !== \"function\""),
        "guard must allow both non-null objects and functions:\n{}",
        d.text
    );
}

#[test]
fn hopped_parent_env_disambiguation_and_child_only_own_lex_slot_isolation() {
    let mut m = mk_module();
    let outer = add_hermes_func(&mut m, "outer", FunctionKind::Function);
    let mid = add_hermes_func(&mut m, "mid", FunctionKind::Function);
    let inner = add_hermes_func(&mut m, "inner", FunctionKind::Function);

    // `outer`: allocates root env (`v0_0`)
    let ob = entry_of(&m, outer);
    let _o_this = add_param(&mut m, outer);
    let o_entry = emit(
        &mut m,
        ob,
        Op::GetEnv {
            env: EnvBase::Current,
            level: 0,
        },
    );
    let o_env = emit(
        &mut m,
        ob,
        Op::NewLexEnv {
            parent: EnvBase::Value(o_entry),
            num_vars: 1,
            kind: LexEnvKind::Plain,
        },
    );
    let mid_cls = emit_closure(&mut m, ob, mid, EnvBase::Value(o_env), 1);
    emit_void(
        &mut m,
        ob,
        Op::Return {
            value: Some(mid_cls),
        },
    );

    // `mid`: allocates `v1_0` (written in `mid`) and `v1_1` (NEVER written in `mid`, only in `inner`!)
    let mb = entry_of(&m, mid);
    let _m_this = add_param(&mut m, mid);
    let m_p1 = add_param(&mut m, mid);
    let m_entry = emit(
        &mut m,
        mb,
        Op::GetEnv {
            env: EnvBase::Current,
            level: 0,
        },
    );
    let m_env = emit(
        &mut m,
        mb,
        Op::NewLexEnv {
            parent: EnvBase::Value(m_entry),
            num_vars: 2,
            kind: LexEnvKind::Plain,
        },
    );
    emit_void(
        &mut m,
        mb,
        Op::PutLexVar {
            env: EnvBase::Value(m_env),
            level: 0,
            slot: 0,
            value: m_p1,
            kind: LexEnvKind::Plain,
        },
    );
    let inner_cls = emit_closure(&mut m, mb, inner, EnvBase::Value(m_env), 0);
    emit_void(
        &mut m,
        mb,
        Op::Return {
            value: Some(inner_cls),
        },
    );

    // `inner`:
    // 1) writes `mid`'s unwritten slot `v1_1`
    // 2) hops UP 1 level (`GetEnv(entry, level: 1)` -> `o_env` at depth 0 < `seed_len = 2`)
    //    and allocates a sibling `NewLexEnv` at depth 1, reading `mid`'s `v1_0` into its slot 0!
    let ib = entry_of(&m, inner);
    let _i_this = add_param(&mut m, inner);
    let i_entry = emit(
        &mut m,
        ib,
        Op::GetEnv {
            env: EnvBase::Current,
            level: 0,
        },
    );
    let n99 = load_number(&mut m, ib, 99.0);
    emit_void(
        &mut m,
        ib,
        Op::PutLexVar {
            env: EnvBase::Value(i_entry),
            level: 0,
            slot: 1,
            value: n99,
            kind: LexEnvKind::Plain,
        },
    );
    let hopped = emit(
        &mut m,
        ib,
        Op::GetEnv {
            env: EnvBase::Value(i_entry),
            level: 1,
        },
    );
    let sib_env = emit(
        &mut m,
        ib,
        Op::NewLexEnv {
            parent: EnvBase::Value(hopped),
            num_vars: 1,
            kind: LexEnvKind::Plain,
        },
    );
    let mid_v1_0 = emit(
        &mut m,
        ib,
        Op::GetLexVar {
            env: EnvBase::Value(i_entry),
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
    );
    emit_void(
        &mut m,
        ib,
        Op::PutLexVar {
            env: EnvBase::Value(sib_env),
            level: 0,
            slot: 0,
            value: mid_v1_0,
            kind: LexEnvKind::Plain,
        },
    );
    let sib_read = emit(
        &mut m,
        ib,
        Op::GetLexVar {
            env: EnvBase::Value(sib_env),
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
    );
    let slot1_read = emit(
        &mut m,
        ib,
        Op::GetLexVar {
            env: EnvBase::Value(i_entry),
            level: 0,
            slot: 1,
            kind: LexEnvKind::Plain,
        },
    );
    let sum = add(&mut m, ib, sib_read, slot1_read);
    emit_void(&mut m, ib, Op::Return { value: Some(sum) });

    let vr = verify_module(&m);
    assert!(vr.is_ok(), "verify_module failed: {:?}", vr.errors);
    let d = decompile_module(&m, &EmitOptions::default());
    // `mid` must locally declare `let v1_1;` so concurrent calls to `mid()` never share module-top `v1_1`!
    assert!(
        d.text.contains("function mid(p1) {\n  let v1_1;\n"),
        "expected `mid` to declare unwritten child-captured slot `let v1_1;`, got:\n{}",
        d.text
    );
    // `inner`'s hopped-parent frame must NOT collide onto `let v1_0 = v1_0;`!
    assert!(
        !d.text.contains("let v1_0 = v1_0;"),
        "hopped-parent NewLexEnv must disambiguate away from `v1_0`, got:\n{}",
        d.text
    );
    assert!(
        d.text.contains("= v1_0;"),
        "expected `inner` to read `mid`'s `v1_0` without shadowing, got:\n{}",
        d.text
    );
}

#[test]
fn stack_256k_and_n20_determinism_on_60_state_v1_coroutine() {
    let mut m = mk_module();
    let main_fn = add_hermes_func(&mut m, "global", FunctionKind::Function);
    let (cg_helper, sa_helper) = add_v1_coro_helpers(&mut m);

    let mb = entry_of(&m, main_fn);
    let _m_this = add_param(&mut m, main_fn);
    let m_entry = emit(
        &mut m,
        mb,
        Op::GetEnv {
            env: EnvBase::Current,
            level: 0,
        },
    );
    let m_env = emit(
        &mut m,
        mb,
        Op::NewLexEnv {
            parent: EnvBase::Value(m_entry),
            num_vars: 1,
            kind: LexEnvKind::Plain,
        },
    );

    let (gen60, _) = build_v1_coro_pair(&mut m, cg_helper, m_env, "gen60", 60, true);
    let gen60_cls = emit_closure(&mut m, mb, gen60, EnvBase::Value(m_env), 1);
    let s_g60 = m.sym.intern("gen60");
    emit_void(
        &mut m,
        mb,
        Op::StoreGlobal {
            name: s_g60,
            value: gen60_cls,
        },
    );

    let (async40_gen, _) = build_v1_coro_pair(&mut m, cg_helper, m_env, "_anon_a40", 40, true);
    let async40 = add_hermes_func(&mut m, "async40", FunctionKind::Function);
    let a40_b = entry_of(&m, async40);
    let a40_this = add_param(&mut m, async40);
    let _a40_p1 = add_param(&mut m, async40);
    let a40_gcls = emit_closure(&mut m, a40_b, async40_gen, EnvBase::Current, 1);
    let sa_cls = emit_closure(&mut m, a40_b, sa_helper, EnvBase::Current, 3);
    let a40_args = emit(&mut m, a40_b, Op::GetUnmappedArgs);
    let a40_prom = emit(
        &mut m,
        a40_b,
        Op::Call {
            callee: sa_cls,
            this: None,
            args: vec![a40_gcls, a40_this, a40_args],
            kind: CallKind::Direct,
        },
    );
    emit_void(
        &mut m,
        a40_b,
        Op::Return {
            value: Some(a40_prom),
        },
    );
    let a40_cls = emit_closure(&mut m, mb, async40, EnvBase::Value(m_env), 1);
    let s_a40 = m.sym.intern("async40");
    emit_void(
        &mut m,
        mb,
        Op::StoreGlobal {
            name: s_a40,
            value: a40_cls,
        },
    );

    let undef = load_undef(&mut m, mb);
    emit_void(&mut m, mb, Op::Return { value: Some(undef) });

    let vr = verify_module(&m);
    assert!(vr.is_ok(), "verify_module failed: {:?}", vr.errors);

    run_on_256k_stack("v1-coro-60-states-256k", || {
        let opts = EmitOptions::default();
        let d1 = decompile_module(&m, &opts);
        let d2 = decompile_module(&m, &opts);
        assert_eq!(d1.text, d2.text, "N20 determinism across buffered runs");
        assert_eq!(d1.stats, d2.stats);

        let mut streamed = Vec::new();
        let s_stats = decompile_module_to_writer(&m, &opts, &mut streamed).unwrap();
        assert_eq!(
            d1.text.as_bytes(),
            streamed.as_slice(),
            "streaming == buffered"
        );
        assert_eq!(d1.stats, s_stats);

        assert!(d1.text.contains("function* gen60(p1)"));
        assert!(d1.text.contains("async function async40(p1)"));
        assert_eq!(d1.stats.folds.gen_driver_sites, 1);
        assert_eq!(d1.stats.folds.async_machine_sites, 1);
    });
}

#[test]
fn v1_coro_bails_soundly_when_catch_has_user_handler_logic() {
    let mut m = mk_module();
    let main_fn = add_hermes_func(&mut m, "global", FunctionKind::Function);
    let (cg_helper, _) = add_v1_coro_helpers(&mut m);

    let mb = entry_of(&m, main_fn);
    let _m_this = add_param(&mut m, main_fn);
    let m_entry = emit(
        &mut m,
        mb,
        Op::GetEnv {
            env: EnvBase::Current,
            level: 0,
        },
    );
    let m_env = emit(
        &mut m,
        mb,
        Op::NewLexEnv {
            parent: EnvBase::Value(m_entry),
            num_vars: 1,
            kind: LexEnvKind::Plain,
        },
    );

    let (gen_fid, step_fid) = build_v1_coro_pair(&mut m, cg_helper, m_env, "complexGen", 1, true);
    // Inject a custom side-effecting global store into `step_fid`'s catch block so it is
    // no longer a plain rethrow catch — `hbc_v1_coro` must bail all-or-nothing!
    let catch_bid = m.func(step_fid).unwrap().try_regions[0].catches[0].handler;
    let catch_exc = m.func(step_fid).unwrap().try_regions[0].catches[0].exception;
    // Replace the trailing `Throw; Unreachable` in `catch_bid` with `caughtTag = 777; throw e;`:
    let _ = m.block_mut(catch_bid).unwrap().insts.pop();
    let _ = m.block_mut(catch_bid).unwrap().insts.pop();
    let tag = load_number(&mut m, catch_bid, 777.0);
    let s_caught = m.sym.intern("caughtTag");
    emit_void(
        &mut m,
        catch_bid,
        Op::StoreGlobal {
            name: s_caught,
            value: tag,
        },
    );
    emit_throw(&mut m, catch_bid, catch_exc);

    let gen_cls = emit_closure(&mut m, mb, gen_fid, EnvBase::Value(m_env), 1);
    let s_gen = m.sym.intern("complexGen");
    emit_void(
        &mut m,
        mb,
        Op::StoreGlobal {
            name: s_gen,
            value: gen_cls,
        },
    );
    let undef = load_undef(&mut m, mb);
    emit_void(&mut m, mb, Op::Return { value: Some(undef) });

    let vr = verify_module(&m);
    assert!(vr.is_ok(), "verify_module failed: {:?}", vr.errors);
    let d = decompile_module(&m, &EmitOptions::default());
    assert_eq!(d.stats.folds.gen_driver_sites, 0);
    assert!(
        d.text.contains("__erek_hbc_create_generator") && d.text.contains("caughtTag = 777.0;"),
        "expected executable state-machine fallback with user catch logic preserved:\n{}",
        d.text
    );
}
