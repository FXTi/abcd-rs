//! Unit tests for descendant bare-global temporary disambiguation,
//! `"use strict";` directive prologues on `Modifiers::STRICT`, and
//! `FrameAbi::HERMES_DEFAULT` strict `Op::StoreGlobal` hoisting suppression.

use super::*;
use erek_ir::function::Edge;
use erek_ir::{EdgeKind, FrameAbi, Modifiers};

#[test]
fn outer_temp_avoids_shadowing_descendant_closure_bare_globals() {
    let mut m = mk_module();

    // Inner closure (`f_leaf`) nested under `f_mid` nested under `f_outer`:
    // `f_leaf` writes bare global `resolve` (`resolve = p1;`).
    let f_leaf = add_fn(&mut m, "leaf");
    m.classes[0].methods.push(f_leaf);
    m.func_mut(f_leaf).unwrap().frame_abi = FrameAbi::HERMES_DEFAULT;
    {
        let _this = add_param(&mut m, f_leaf);
        let p1 = add_param(&mut m, f_leaf);
        let b = entry_of(&m, f_leaf);
        let s_resolve = m.sym.intern("resolve");
        push_inst(
            &mut m,
            b,
            Op::TryStoreGlobal {
                name: s_resolve,
                value: p1,
            },
        );
        push_inst(&mut m, b, Op::Return { value: None });
    }

    let f_mid = add_fn(&mut m, "mid");
    m.classes[0].methods.push(f_mid);
    m.func_mut(f_mid).unwrap().frame_abi = FrameAbi::HERMES_DEFAULT;
    {
        let _this = add_param(&mut m, f_mid);
        let b = entry_of(&m, f_mid);
        let df = emit_val(
            &mut m,
            b,
            Op::DefineFunc {
                env: erek_ir::EnvBase::Current,
                body: f_leaf,
                captures: vec![],
                length: 1,
            },
        );
        push_inst(&mut m, b, Op::Return { value: Some(df) });
    }

    // `f_outer` defines `f_mid` AND has a multi-use `LoadProp(globalThis, "resolve")`
    // whose op-name hint is `"resolve"`. Because descendant `f_leaf` references bare
    // global `resolve`, `f_outer` must disambiguate its temporary to `resolve$1`.
    let f_outer = add_fn(&mut m, "global");
    m.classes[0].methods.push(f_outer);
    m.func_mut(f_outer).unwrap().role = erek_ir::FuncRole::ModuleInit;
    m.func_mut(f_outer).unwrap().frame_abi = FrameAbi::HERMES_DEFAULT;
    {
        let _this = add_param(&mut m, f_outer);
        let b = entry_of(&m, f_outer);
        let df_mid = emit_val(
            &mut m,
            b,
            Op::DefineFunc {
                env: erek_ir::EnvBase::Current,
                body: f_mid,
                captures: vec![],
                length: 0,
            },
        );
        let _ = emit_val(
            &mut m,
            b,
            Op::Call {
                callee: df_mid,
                this: None,
                args: vec![],
                kind: CallKind::Dynamic,
            },
        );
        let gobj = emit_val(&mut m, b, Op::LoadGlobalObject);
        let s_resolve = m.sym.intern("resolve");
        let loaded = emit_val(
            &mut m,
            b,
            Op::LoadProp {
                object: gobj,
                name: s_resolve,
            },
        );
        let sum = emit_val(
            &mut m,
            b,
            Op::BinaryOp {
                op: BinOp::Add,
                lhs: loaded,
                rhs: loaded,
            },
        );
        push_inst(&mut m, b, Op::Return { value: Some(sum) });
    }

    // Verify both indexed (`DecompileIndex::build` / `build_split`) and unindexed (`recover_func`).
    let idx = DecompileIndex::build(&m);
    assert!(idx.has_load_global_object());
    assert!(
        idx.descendant_bare_globals(f_outer)
            .is_some_and(|s| s.contains("resolve"))
    );
    let idx_split = DecompileIndex::build_split(&m);
    assert!(idx_split.has_load_global_object());
    assert!(
        idx_split
            .descendant_bare_globals(f_outer)
            .is_some_and(|s| s.contains("resolve"))
    );
    assert_eq!(
        crate::emit::prepare_func_only(&m, Some(&idx), f_outer, true).body,
        crate::emit::prepare_func_only(&m, None, f_outer, true).body
    );

    let rf_unindexed = recover_func(&m, f_outer);
    let rf_indexed = recover_func_with_index(&m, f_outer, &idx);
    assert_eq!(rf_unindexed.blocks[0].stmts, rf_indexed.blocks[0].stmts);

    let out = decompile_module(&m, &EmitOptions::default()).text;
    assert!(
        out.contains("var resolve;\n")
            && out.contains("const resolve$1 = globalThis.resolve;")
            && !out.contains("const resolve = globalThis.resolve;")
            && out.contains("resolve = p1;"),
        "enclosing function temporary must disambiguate to `resolve$1`:\n{out}"
    );
}

#[test]
fn use_strict_emits_before_hoists_and_skips_rest_params() {
    let mut m = mk_module();

    // 1. Inline strict closure (`f_inline_strict`) with a hoisted escaped temp:
    //    `"use strict";` must appear BEFORE `var` hoist inside the inline body.
    let f_inline_strict = add_fn(&mut m, "strictInline");
    m.classes[0].methods.push(f_inline_strict);
    m.func_mut(f_inline_strict).unwrap().frame_abi = FrameAbi::HERMES_DEFAULT;
    m.func_mut(f_inline_strict).unwrap().modifiers |= Modifiers::STRICT;
    {
        let _this = add_param(&mut m, f_inline_strict);
        let p1 = add_param(&mut m, f_inline_strict);
        let b0 = entry_of(&m, f_inline_strict);
        let b_then = BlockId::new(m.blocks.len() as u32);
        m.blocks.push(Block::default());
        m.func_mut(f_inline_strict).unwrap().blocks.push(b_then);
        let b_merge = BlockId::new(m.blocks.len() as u32);
        m.blocks.push(Block::default());
        m.func_mut(f_inline_strict).unwrap().blocks.push(b_merge);

        let cond = emit_val(
            &mut m,
            b0,
            Op::UnaryOp {
                op: UnOp::IsTrue,
                operand: p1,
            },
        );
        push_inst(
            &mut m,
            b0,
            Op::CondBranch {
                cond,
                true_dest: b_then,
                false_dest: b_merge,
            },
        );
        m.block_mut(b_then).unwrap().preds.push(Edge {
            from: b0,
            kind: EdgeKind::Normal,
        });
        m.block_mut(b_merge).unwrap().preds.push(Edge {
            from: b0,
            kind: EdgeKind::Normal,
        });

        let c1 = m.consts.push(Const::number(1.0));
        let v_esc = emit_val(&mut m, b_then, Op::LoadConst(c1));
        let _ = emit_val(
            &mut m,
            b_then,
            Op::BinaryOp {
                op: BinOp::Add,
                lhs: v_esc,
                rhs: p1,
            },
        );
        push_inst(&mut m, b_then, Op::Branch { dest: b_merge });
        m.block_mut(b_merge).unwrap().preds.push(Edge {
            from: b_then,
            kind: EdgeKind::Normal,
        });
        push_inst(&mut m, b_merge, Op::Return { value: Some(v_esc) });
    }

    // 2. Top-level strict function (`f_top_strict`) with both `let` lex_decls and `var` hoist:
    let f_top_strict = add_fn(&mut m, "topStrict");
    m.classes[0].methods.push(f_top_strict);
    m.func_mut(f_top_strict).unwrap().frame_abi = FrameAbi::HERMES_DEFAULT;
    m.func_mut(f_top_strict).unwrap().modifiers |= Modifiers::STRICT;
    {
        let _this = add_param(&mut m, f_top_strict);
        let p1 = add_param(&mut m, f_top_strict);
        let b0 = entry_of(&m, f_top_strict);
        let b_then = BlockId::new(m.blocks.len() as u32);
        m.blocks.push(Block::default());
        m.func_mut(f_top_strict).unwrap().blocks.push(b_then);
        let b_merge = BlockId::new(m.blocks.len() as u32);
        m.blocks.push(Block::default());
        m.func_mut(f_top_strict).unwrap().blocks.push(b_merge);

        let _env = emit_val(
            &mut m,
            b0,
            Op::NewLexEnv {
                parent: erek_ir::EnvBase::Current,
                num_vars: 1,
                kind: erek_ir::LexEnvKind::Plain,
            },
        );
        let df_inline = emit_val(
            &mut m,
            b0,
            Op::DefineFunc {
                env: erek_ir::EnvBase::Current,
                body: f_inline_strict,
                captures: vec![],
                length: 1,
            },
        );
        let _ = emit_val(
            &mut m,
            b0,
            Op::Call {
                callee: df_inline,
                this: None,
                args: vec![p1],
                kind: CallKind::Dynamic,
            },
        );
        let cond = emit_val(
            &mut m,
            b0,
            Op::UnaryOp {
                op: UnOp::IsTrue,
                operand: p1,
            },
        );
        push_inst(
            &mut m,
            b0,
            Op::CondBranch {
                cond,
                true_dest: b_then,
                false_dest: b_merge,
            },
        );
        m.block_mut(b_then).unwrap().preds.push(Edge {
            from: b0,
            kind: EdgeKind::Normal,
        });
        m.block_mut(b_merge).unwrap().preds.push(Edge {
            from: b0,
            kind: EdgeKind::Normal,
        });

        push_inst(
            &mut m,
            b_then,
            Op::PutLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 0,
                value: p1,
                kind: erek_ir::LexEnvKind::Plain,
            },
        );
        let esc = emit_val(
            &mut m,
            b_then,
            Op::BinaryOp {
                op: BinOp::Add,
                lhs: p1,
                rhs: p1,
            },
        );
        let _ = emit_val(
            &mut m,
            b_then,
            Op::BinaryOp {
                op: BinOp::Sub,
                lhs: esc,
                rhs: p1,
            },
        );
        push_inst(&mut m, b_then, Op::Branch { dest: b_merge });
        m.block_mut(b_merge).unwrap().preds.push(Edge {
            from: b_then,
            kind: EdgeKind::Normal,
        });
        let lex_rd = emit_val(
            &mut m,
            b_merge,
            Op::GetLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 0,
                kind: erek_ir::LexEnvKind::Plain,
            },
        );
        let ret_sum = emit_val(
            &mut m,
            b_merge,
            Op::BinaryOp {
                op: BinOp::Add,
                lhs: esc,
                rhs: lex_rd,
            },
        );
        push_inst(
            &mut m,
            b_merge,
            Op::Return {
                value: Some(ret_sum),
            },
        );
    }

    // 3. Top-level strict function with `...rest` (`CopyRestArgs`): `"use strict";`
    //    must be suppressed because ES2016 forbids `"use strict"` with non-simple params.
    let f_rest_strict = add_fn(&mut m, "restStrict");
    m.classes[0].methods.push(f_rest_strict);
    m.func_mut(f_rest_strict).unwrap().frame_abi = FrameAbi::HERMES_DEFAULT;
    m.func_mut(f_rest_strict).unwrap().modifiers |= Modifiers::STRICT;
    {
        let _this = add_param(&mut m, f_rest_strict);
        let b = entry_of(&m, f_rest_strict);
        let rest = emit_val(&mut m, b, Op::CopyRestArgs { start_index: 0 });
        let sum = emit_val(
            &mut m,
            b,
            Op::BinaryOp {
                op: BinOp::Add,
                lhs: rest,
                rhs: rest,
            },
        );
        push_inst(&mut m, b, Op::Return { value: Some(sum) });
    }

    let text = decompile_module(&m, &EmitOptions::default()).text;
    assert!(
        text.contains("function topStrict(p1) {\n  \"use strict\";\n  let v0_0;\n  var "),
        "top-level STRICT function must emit `\"use strict\";` before `let` and `var` hoists:\n{text}"
    );
    assert!(
        text.contains("function strictInline(p1) {\n  \"use strict\";\n  var "),
        "inline STRICT function must emit `\"use strict\";` before `var` hoist:\n{text}"
    );
    let rest_header_pos = text
        .find("function restStrict(...")
        .expect("restStrict header");
    let rest_slice = &text[rest_header_pos..];
    assert!(
        !rest_slice.contains("\"use strict\";"),
        "`\"use strict\";` must be suppressed on functions with `...rest` parameters:\n{rest_slice}"
    );
}

#[test]
fn hermes_abi_skips_var_hoist_on_strict_store_global_while_keeping_try_store_global() {
    let mut m = mk_module();
    let f = add_fn(&mut m, "undeclaredStrict");
    m.classes[0].methods.push(f);
    m.func_mut(f).unwrap().frame_abi = FrameAbi::HERMES_DEFAULT;
    m.func_mut(f).unwrap().modifiers |= Modifiers::STRICT;
    {
        let _this = add_param(&mut m, f);
        let b = entry_of(&m, f);
        let c1 = m.consts.push(Const::number(1.0));
        let v1 = emit_val(&mut m, b, Op::LoadConst(c1));
        let s_undecl = m.sym.intern("undeclaredStrict");
        let s_decl = m.sym.intern("declaredGlobal");
        // Strict undeclared store (`Op::StoreGlobal`): reserves `fn_names` (so
        // `function undeclaredStrict` becomes `undeclaredStrict$1`) without hoisting `var`.
        push_inst(
            &mut m,
            b,
            Op::StoreGlobal {
                name: s_undecl,
                value: v1,
            },
        );
        // Declared global (`Op::TryStoreGlobal`): still hoists `var declaredGlobal;`.
        push_inst(
            &mut m,
            b,
            Op::TryStoreGlobal {
                name: s_decl,
                value: v1,
            },
        );
        push_inst(&mut m, b, Op::Return { value: None });
    }

    let hermes_text = decompile_module(&m, &EmitOptions::default()).text;
    assert!(
        !hermes_text.contains("var undeclaredStrict;")
            && hermes_text.contains("var declaredGlobal;")
            && hermes_text.contains("function undeclaredStrict$1() {\n  \"use strict\";\n")
            && hermes_text.contains("  undeclaredStrict = v1;\n"),
        "HERMES_DEFAULT must skip `var` hoist for Op::StoreGlobal while reserving fn_names and hoisting Op::TryStoreGlobal:\n{hermes_text}"
    );

    // Confirm Panda/default ABI still hoists `var undeclaredStrict;` for `Op::StoreGlobal`.
    m.func_mut(f).unwrap().frame_abi = FrameAbi::DYNAMIC_DEFAULT;
    let idx_no_gobj = DecompileIndex::build(&m);
    assert!(!idx_no_gobj.has_load_global_object());
    assert_eq!(
        crate::emit::prepare_func_only(&m, Some(&idx_no_gobj), f, true).body,
        crate::emit::prepare_func_only(&m, None, f, true).body
    );
    let panda_text = decompile_module(&m, &EmitOptions::default()).text;
    assert!(
        panda_text.contains("var undeclaredStrict;") && panda_text.contains("var declaredGlobal;"),
        "non-Hermes ABI must preserve `var` hoist for Op::StoreGlobal:\n{panda_text}"
    );
}
