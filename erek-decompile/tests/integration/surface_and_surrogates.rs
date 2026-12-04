//! Pure in-memory L1 syntactic surface, lone-surrogate / BMP PUA string fidelity,
//! script entry `this` binding, and guard/coercion emission pins.

use crate::common::*;
use erek_decompile::consts::{render_mutf8_string, render_pool_string, render_sym_string};
use erek_decompile::emit::{EmitOptions, decompile_module};
use erek_ir::consts::Const;
use erek_ir::module::{FunctionKind, Module};
use erek_ir::op::{BinOp, DefineClassData, Op, UnOp};
use erek_ir::verify_module;

fn assert_verified_and_deterministic(m: &Module, opts: &EmitOptions) -> String {
    let report = verify_module(m);
    assert!(
        report.errors.is_empty(),
        "synthetic IR must pass verify_module: {:?}",
        report.errors
    );
    let d1 = decompile_module(m, opts);
    let d2 = decompile_module(m, opts);
    assert_eq!(d1.text, d2.text, "decompile_module must be deterministic");
    assert_eq!(d1.stats, d2.stats, "DecompileStats must be deterministic");
    d1.text
}

#[test]
fn render_mutf8_pool_and_sym_lone_surrogates_nul_and_pua() {
    // Lone low and high surrogates escape as `\uXXXX` (never U+FFFD).
    assert_eq!(render_mutf8_string(&[0xED, 0xBC, 0x86]), "\"\\uDF06\"");
    assert_eq!(render_mutf8_string(&[0xED, 0xA0, 0xB4]), "\"\\uD834\"");

    // Interleaved ASCII + lone surrogates.
    assert_eq!(
        render_mutf8_string(&[0x61, 0xED, 0xA0, 0x81, 0x62, 0xED, 0xA0, 0x81]),
        "\"a\\uD801b\\uD801\""
    );

    // Valid astral CESU-8 surrogate pair (U+10000) + trailing lone surrogate.
    assert_eq!(
        render_mutf8_string(&[0xED, 0xA0, 0x80, 0xED, 0xB0, 0x80, 0xED, 0xA0, 0x80]),
        "\"\u{10000}\\uD800\""
    );

    // MUTF-8 NUL (`C0 80`) alone, followed by quotes/backslash, and followed by an ASCII digit.
    assert_eq!(render_mutf8_string(&[0xC0, 0x80]), "\"\\0\"");
    assert_eq!(
        render_mutf8_string(&[0xC0, 0x80, 0x22, 0x5C]),
        "\"\\0\\\"\\\\\""
    );
    assert_eq!(render_mutf8_string(&[0xC0, 0x80, b'7']), "\"\\x007\"");

    // Genuine BMP Private Use Area (`U+E000..=U+F8FF`) passes through verbatim.
    assert_eq!(
        render_mutf8_string("\u{E000}pua\u{F8FF}".as_bytes()),
        "\"\u{E000}pua\u{F8FF}\""
    );

    // Truncated multi-byte lead degrades safely to U+FFFD per byte without panicking.
    assert_eq!(render_mutf8_string(&[0xED, 0xA0]), "\"\u{FFFD}\u{FFFD}\"");

    // SymbolTable + `render_sym_string` / `render_pool_string` keep colliding lone surrogates
    // and genuine BMP PUA strings distinct and unmangled.
    let mut m = Module::new();
    let sym_lo = m.sym.intern_raw_mutf8(&[0xED, 0xBC, 0x86]);
    let sym_hi = m.sym.intern_raw_mutf8(&[0xED, 0xA0, 0xB4]);
    let sym_pua = m.sym.intern("\u{E000}pua\u{F8FF}");
    let sym_mixed = m.sym.intern("\u{FFFD}\u{FFFD}\u{FFFD}\u{E000}edbc86");
    assert_ne!(sym_lo, sym_hi);

    assert_eq!(render_sym_string(&m, sym_lo), "\"\\uDF06\"");
    assert_eq!(render_sym_string(&m, sym_hi), "\"\\uD834\"");
    assert_eq!(render_sym_string(&m, sym_pua), "\"\u{E000}pua\u{F8FF}\"");
    assert_eq!(
        render_sym_string(&m, sym_mixed),
        "\"\u{FFFD}\u{FFFD}\u{FFFD}\u{E000}edbc86\""
    );
    assert_eq!(
        render_pool_string(&m, "\u{E000}pua\u{F8FF}"),
        "\"\u{E000}pua\u{F8FF}\""
    );
    assert_eq!(render_pool_string(&m, "plain"), "\"plain\"");
}

#[test]
fn decompile_module_lone_surrogate_utf16_strings_pua_and_alloc_regexp() {
    let mut m = mk_module();
    let f = add_func_named(&mut m, "surrogate_suite");
    let _this = add_param(&mut m, f);
    let b = entry_of(&m, f);

    // Lone-surrogate UTF-16 string constants (`SymbolTable::intern_raw_mutf8` -> `Lit::Utf16`)
    // plus genuine BMP PUA constant (`Lit::String`).
    let sym_lo = m.sym.intern_raw_mutf8(&[0xED, 0xBC, 0x86]);
    let sym_hi = m.sym.intern_raw_mutf8(&[0xED, 0xA0, 0xB4]);
    let sym_interleaved = m
        .sym
        .intern_raw_mutf8(&[0x61, 0xED, 0xA0, 0x81, 0x62, 0xED, 0xA0, 0x81]);
    let sym_pua = m.sym.intern("\u{E000}pua\u{F8FF}");

    for (global_name, sym) in [
        ("lo", sym_lo),
        ("hi", sym_hi),
        ("interleaved", sym_interleaved),
        ("pua", sym_pua),
    ] {
        let v = load_const(&mut m, b, Const::String(sym));
        let g = intern(&mut m, global_name);
        emit_void(&mut m, b, Op::StoreGlobal { name: g, value: v });
    }

    // `Op::AllocRegExp` whose pattern contains a valid astral pair + trailing lone surrogate.
    let re_pat = m
        .sym
        .intern_raw_mutf8(&[0xED, 0xA0, 0x80, 0xED, 0xB0, 0x80, 0xED, 0xA0, 0x80]);
    let re_val = emit(
        &mut m,
        b,
        Op::AllocRegExp {
            pattern: re_pat,
            flags: 1 << 4, // `u` flag
        },
    );
    emit_void(
        &mut m,
        b,
        Op::Return {
            value: Some(re_val),
        },
    );

    let text = assert_verified_and_deterministic(&m, &EmitOptions::default());
    assert!(
        !text.contains('\u{FFFD}'),
        "lone surrogates must never degrade to U+FFFD:\n{text}"
    );
    assert!(text.contains("\"\\uDF06\""), "missing \\uDF06:\n{text}");
    assert!(text.contains("\"\\uD834\""), "missing \\uD834:\n{text}");
    assert!(
        text.contains("\"a\\uD801b\\uD801\""),
        "missing interleaved lone surrogates:\n{text}"
    );
    assert!(
        text.contains("\"\u{E000}pua\u{F8FF}\""),
        "BMP PUA string must stay verbatim:\n{text}"
    );
    assert!(
        text.contains("/\u{10000}\\uD800/u;"),
        "AllocRegExp must preserve astral scalar and escape trailing lone surrogate:\n{text}"
    );
}

#[test]
fn script_call_entry_binds_top_level_this_vs_default_omission() {
    let mut m = mk_module();
    let f = add_func_named(&mut m, "func_main_0");
    let b = entry_of(&m, f);
    let this = add_param(&mut m, f);
    let forty_two = load_number(&mut m, b, 42.0);
    let answer = intern(&mut m, "answer");
    emit_void(
        &mut m,
        b,
        Op::StoreProp {
            object: this,
            name: answer,
            value: forty_two,
        },
    );
    emit_void(&mut m, b, Op::Return { value: None });

    let with_call = assert_verified_and_deterministic(
        &m,
        &EmitOptions {
            call_entry: true,
            ..EmitOptions::default()
        },
    );
    assert!(
        with_call.contains("this.answer = 42.0;"),
        "body must preserve `this.answer` store:\n{with_call}"
    );
    assert!(
        with_call.ends_with("func_main_0.call(this);\n"),
        "call_entry must pass script top-level `this` as receiver:\n{with_call}"
    );

    let without_call = assert_verified_and_deterministic(&m, &EmitOptions::default());
    assert!(without_call.contains("this.answer = 42.0;"));
    assert!(
        !without_call.contains("func_main_0.call(this)")
            && !without_call.contains("func_main_0();"),
        "default EmitOptions must omit entry invocation:\n{without_call}"
    );
}

#[test]
fn store_global_record_predeclares_let_never_var() {
    // (a) `Op::StoreGlobalRecord` (`let Array = undefined` at script top level)
    // predeclares `let Array;` above `function func_main_0`, NEVER `var Array;`.
    let mut m = mk_module();
    let f = add_func_named(&mut m, "func_main_0");
    let b = entry_of(&m, f);
    let this = add_param(&mut m, f);
    let undef = load_const(&mut m, b, Const::Undefined);
    let sym_array = intern(&mut m, "Array");
    emit_void(
        &mut m,
        b,
        Op::StoreGlobalRecord {
            name: sym_array,
            value: undef,
            is_const: false,
        },
    );
    let builtin_array = emit(
        &mut m,
        b,
        Op::LoadProp {
            object: this,
            name: sym_array,
        },
    );
    emit_void(
        &mut m,
        b,
        Op::Return {
            value: Some(builtin_array),
        },
    );

    let text = assert_verified_and_deterministic(&m, &EmitOptions::default());
    let pre = text
        .split("function func_main_0")
        .next()
        .expect("predeclaration section above func_main_0");
    assert!(
        !pre.lines().any(|l| l.trim() == "var Array;"),
        "StoreGlobalRecord-only binding must NEVER hoist as `var Array;`:\n{pre}"
    );
    assert!(
        pre.lines().any(|l| l.trim() == "let Array;"),
        "StoreGlobalRecord binding must predeclare `let Array;`:\n{pre}"
    );
    assert!(
        text.contains("let Array = undefined;"),
        "root-level lexical global store must emit `let Array = undefined;`:\n{text}"
    );
}

#[test]
fn throw_const_assignment_materializes_type_error_never_elided() {
    // (b) `Op::ThrowConstAssignment` materializes as `throw new TypeError(...)`, never elided.
    let mut m = mk_module();
    let f = add_func_named(&mut m, "assign_const");
    let _this = add_param(&mut m, f);
    let b = entry_of(&m, f);
    let cname = load_string(&mut m, b, "C");
    emit_void(&mut m, b, Op::ThrowConstAssignment { name: cname });
    emit_void(&mut m, b, Op::Return { value: None });

    let report = verify_module(&m);
    assert!(report.errors.is_empty(), "{:?}", report.errors);
    let decompiled = decompile_module(&m, &EmitOptions::default());
    assert!(
        decompiled
            .text
            .contains("throw new TypeError(\"Assignment to constant variable 'C'.\");"),
        "ThrowConstAssignment must materialize as a real TypeError throw:\n{}",
        decompiled.text
    );
    assert!(
        !decompiled.text.contains("elided ThrowConstAssignment")
            && !decompiled
                .stats
                .elided_comments
                .contains_key("ThrowConstAssignment"),
        "ThrowConstAssignment must never be elided:\n{}",
        decompiled.text
    );
}

#[test]
fn define_class_with_hole_heritage_suppresses_extends() {
    // (c) `Op::DefineClass` whose `heritage` operand is `Const::Hole` suppresses `extends`
    // (never emits `extends undefined` or `extends v...`), whether single-use or shared.
    let mut m = mk_module();

    let ctor_a = add_func_kind(&mut m, "PlainA", FunctionKind::Constructor);
    {
        let b = entry_of(&m, ctor_a);
        let this = add_param(&mut m, ctor_a);
        emit_void(&mut m, b, Op::Return { value: Some(this) });
    }
    let ctor_b = add_func_kind(&mut m, "PlainB", FunctionKind::Constructor);
    {
        let b = entry_of(&m, ctor_b);
        let this = add_param(&mut m, ctor_b);
        emit_void(&mut m, b, Op::Return { value: Some(this) });
    }

    let f = add_func_named(&mut m, "make_classes");
    let _this = add_param(&mut m, f);
    let b = entry_of(&m, f);

    let single_hole = load_const(&mut m, b, Const::Hole);
    let shared_hole = load_const(&mut m, b, Const::Hole);
    let empty_members = const_array(&mut m, vec![Const::number(0.0)]);

    let cls_a = emit(
        &mut m,
        b,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: ctor_a,
            heritage: Some(single_hole),
            members: empty_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    let cls_b = emit(
        &mut m,
        b,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: ctor_b,
            heritage: Some(shared_hole),
            members: empty_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    // Give `shared_hole` a second use so it is non-inlined; `provably_hole` still suppresses `extends`.
    let _pair = add(&mut m, b, cls_a, shared_hole);
    emit_void(&mut m, b, Op::Return { value: Some(cls_b) });

    let text = assert_verified_and_deterministic(&m, &EmitOptions::default());
    assert!(
        text.contains("class PlainA {") && text.contains("class PlainB {"),
        "classes must omit `extends` when heritage is Const::Hole:\n{text}"
    );
    assert!(
        !text.contains("extends"),
        "Const::Hole heritage must never emit `extends undefined` or `extends v...`:\n{text}"
    );
}

#[test]
fn nested_unary_plus_parenthesizes_and_never_emits_increment() {
    // (d) Nested unary plus `UnOp::ToNumber(UnOp::ToNumber(x))` parenthesizes `+(+...)`,
    // never emitting `++`.
    let mut m = mk_module();
    let f = add_func_named(&mut m, "double_plus");
    let _this = add_param(&mut m, f);
    let p1 = add_param(&mut m, f);
    let b = entry_of(&m, f);

    let inner_var = emit(
        &mut m,
        b,
        Op::UnaryOp {
            op: UnOp::ToNumber,
            operand: p1,
        },
    );
    let outer_var = emit(
        &mut m,
        b,
        Op::UnaryOp {
            op: UnOp::ToNumber,
            operand: inner_var,
        },
    );

    let one = load_number(&mut m, b, 1.0);
    let inner_lit = emit(
        &mut m,
        b,
        Op::UnaryOp {
            op: UnOp::ToNumber,
            operand: one,
        },
    );
    let outer_lit = emit(
        &mut m,
        b,
        Op::UnaryOp {
            op: UnOp::ToNumber,
            operand: inner_lit,
        },
    );

    let sum = add(&mut m, b, outer_var, outer_lit);
    emit_void(&mut m, b, Op::Return { value: Some(sum) });

    let text = assert_verified_and_deterministic(&m, &EmitOptions::default());
    assert!(
        text.contains("+(+p1)") && text.contains("+(+1.0)"),
        "nested unary plus must parenthesize inner operand:\n{text}"
    );
    assert!(
        !text.contains("++"),
        "nested unary plus must never emit `++`:\n{text}"
    );
}

#[test]
fn userless_dynamic_binary_add_survives_as_expression_statement() {
    // (e) Userless dynamic `Op::BinaryOp { op: BinOp::Add, .. }` on non-const operands
    // survives as an expression statement (`ToPrimitive` side effect preserved).
    let mut m = mk_module();
    let f = add_func_named(&mut m, "coerce_for_effect");
    let _this = add_param(&mut m, f);
    let lhs = add_param(&mut m, f);
    let rhs = add_param(&mut m, f);
    let b = entry_of(&m, f);

    let _unused = emit(
        &mut m,
        b,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs,
            rhs,
        },
    );
    emit_void(&mut m, b, Op::Return { value: None });

    let text = assert_verified_and_deterministic(&m, &EmitOptions::default());
    assert!(
        text.contains("  p1 + p2;\n"),
        "unused dynamic BinaryOp::Add must survive as an expression statement:\n{text}"
    );
}

#[test]
fn nonwritable_global_temp_hints_are_renamed_never_declared() {
    let mut m = mk_module();
    let f = add_func_named(&mut m, "readonly_hints");
    let _this = add_param(&mut m, f);
    let b = entry_of(&m, f);

    let sym_num = intern(&mut m, "Number");
    let sym_nan = intern(&mut m, "NaN");
    let sym_inf = intern(&mut m, "Infinity");
    let sym_undef = intern(&mut m, "undefined");

    let num_obj = emit(
        &mut m,
        b,
        Op::TryGetGlobal {
            name: sym_num,
            default: None,
        },
    );
    let nan_prop = emit(
        &mut m,
        b,
        Op::LoadProp {
            object: num_obj,
            name: sym_nan,
        },
    );
    let inf_glob = emit(
        &mut m,
        b,
        Op::TryGetGlobal {
            name: sym_inf,
            default: None,
        },
    );
    let num_obj2 = emit(
        &mut m,
        b,
        Op::TryGetGlobal {
            name: sym_num,
            default: None,
        },
    );
    let undef_prop = emit(
        &mut m,
        b,
        Op::LoadProp {
            object: num_obj2,
            name: sym_undef,
        },
    );

    let s1 = add(&mut m, b, nan_prop, nan_prop);
    let s2 = add(&mut m, b, inf_glob, inf_glob);
    let s3 = add(&mut m, b, undef_prop, undef_prop);
    let s12 = add(&mut m, b, s1, s2);
    let total = add(&mut m, b, s12, s3);
    emit_void(&mut m, b, Op::Return { value: Some(total) });

    let text = assert_verified_and_deterministic(&m, &EmitOptions::default());
    for forbidden in ["NaN", "Infinity", "undefined"] {
        for kw in ["const", "let", "var"] {
            assert!(
                !text.contains(&format!("{kw} {forbidden} ="))
                    && !text.contains(&format!("{kw} {forbidden};")),
                "must never declare read-only global `{forbidden}`:\n{text}"
            );
        }
    }
    assert!(text.contains("const NaN_ ="), "expected NaN_:\n{text}");
    assert!(
        text.contains("const Infinity_"),
        "expected Infinity_ temp:\n{text}"
    );
    assert!(
        text.contains("const undefined_ ="),
        "expected undefined_:\n{text}"
    );
    assert!(text.contains(".NaN"), "member access keeps `.NaN`:\n{text}");
}

#[test]
fn define_method_and_getter_setter_statement_consumers_evict_across_coercion() {
    let mut m = mk_module();
    let f = add_func_named(&mut m, "install_accessor");
    let _this = add_param(&mut m, f);
    let p_coerce = add_param(&mut m, f);
    let b = entry_of(&m, f);

    let _env = emit(
        &mut m,
        b,
        Op::NewLexEnv {
            parent: erek_ir::EnvBase::Current,
            num_vars: 1,
            kind: erek_ir::op::LexEnvKind::Plain,
        },
    );
    let empty_shape = const_object(&mut m, Vec::new(), Vec::new());
    let obj = emit(&mut m, b, Op::AllocObject { shape: empty_shape });

    let init_fn = add_func_named(&mut m, "getter_fn");
    {
        let _t = add_param(&mut m, init_fn);
        let bi = entry_of(&m, init_fn);
        let one = load_number(&mut m, bi, 1.0);
        emit_void(&mut m, bi, Op::Return { value: Some(one) });
    }
    let init_clos = emit(
        &mut m,
        b,
        Op::DefineFunc {
            body: init_fn,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
    );
    emit_void(
        &mut m,
        b,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            value: init_clos,
            kind: erek_ir::op::LexEnvKind::Plain,
        },
    );
    let saved = emit(
        &mut m,
        b,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: erek_ir::op::LexEnvKind::Plain,
        },
    );
    // `coerced_key = +p_coerce` is inlined into `DefineGetterSetterByValue`
    // (whose result aliases `obj` defined BEFORE `saved`). `exec_pos` of
    // `coerced_key` must stop at the `DefineGetterSetterByValue` statement
    // (never cycling through `alias[ures] -> obj`), evicting `saved` prior to
    // the accessor installation.
    let coerced_key = emit(
        &mut m,
        b,
        Op::UnaryOp {
            op: UnOp::ToNumber,
            operand: p_coerce,
        },
    );
    let undef = load_const(&mut m, b, Const::Undefined);
    let set_name = load_const(&mut m, b, Const::Bool(false));
    let _passthrough = emit(
        &mut m,
        b,
        Op::DefineGetterSetterByValue {
            obj,
            key: coerced_key,
            getter: init_clos,
            setter: undef,
            set_name,
        },
    );
    emit_void(&mut m, b, Op::Return { value: Some(saved) });

    let text = assert_verified_and_deterministic(&m, &EmitOptions::default());
    let saved_temp_pos = text
        .find("= v0_0;")
        .unwrap_or_else(|| panic!("`saved` must evict to a temp before `+p1`:\n{text}"));
    let coerce_pos = text
        .find("+p1")
        .unwrap_or_else(|| panic!("expected `+p1` computed accessor key:\n{text}"));
    assert!(
        saved_temp_pos < coerce_pos,
        "`saved` temp must materialize before `+p1` coercion runs:\n{text}"
    );
}
