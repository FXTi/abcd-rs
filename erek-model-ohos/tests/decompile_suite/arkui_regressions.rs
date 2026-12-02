//! Regressions for live `undefined` temps in `func_main_0`, 4/5-field `@normalized:` OHMUrls, and `#87` `--arkui`.

use super::dec_common::*;
use super::{
    BinOp, Block, BlockId, CallKind, ClassData, ClassId, CmpOp, Const, DefineClassData, Edge,
    EdgeKind, EmitOptions, EsModule, ExportDecl, FuncId, FunctionData, FunctionKind, ImportDecl,
    Loc, Modifiers, Module, ModuleRequest, ModuleVarKind, OHOS_SPLIT_POLICY, Op, Ty, UnOp, ValueId,
    arkui_emit_options, arkui_extension, decompile_module, ohos_decompile_module_split,
    ohos_normalize_record_path,
};
use erek_ir::ty::DynPrim;

#[test]
fn arkui_preserves_live_undefined_temp_in_func_main_0() {
    let mut m = Module::new();
    let cid = ClassId::new(0);
    let c_sym = m.sym.intern("L@bundle:demo/entry/ets/pages/LiveTemp;");
    m.classes.push(ClassData::new(c_sym, c_sym));

    let add_ark_fn = |m: &mut Module, name: &str, kind: FunctionKind| -> FuncId {
        let sym = m.sym.intern(name);
        let fid = FuncId::new(m.functions.len() as u32);
        let mut fd = FunctionData::new(cid, sym, kind);
        fd.modifiers |= Modifiers::STATIC;
        m.functions.push(fd);
        m.classes[0].methods.push(fid);
        let bid = BlockId::new(m.blocks.len() as u32);
        m.blocks.push(Block::default());
        m.func_mut(fid).unwrap().blocks.push(bid);
        for _ in 0..3 {
            add_param(m, fid);
        }
        fid
    };

    let f_ctor = add_ark_fn(&mut m, "LiveCard", FunctionKind::Constructor);
    {
        let b = entry_of(&m, f_ctor);
        let this_v = m.func(f_ctor).unwrap().params[2];
        emit_void(
            &mut m,
            b,
            Op::Return {
                value: Some(this_v),
            },
        );
    }
    let f_rerender = add_ark_fn(&mut m, "rerender", FunctionKind::Function);
    {
        let b = entry_of(&m, f_rerender);
        emit_void(&mut m, b, Op::Return { value: None });
    }
    let f_txt_obs = add_ark_fn(&mut m, "txtObs", FunctionKind::Arrow);
    {
        let _elmt = add_param(&mut m, f_txt_obs);
        let _first = add_param(&mut m, f_txt_obs);
        let b = entry_of(&m, f_txt_obs);
        let txt_sym = m.sym.intern("Text");
        let ucid = m.consts.push(Const::Undefined);
        let udef = emit(&mut m, b, Op::LoadConst(ucid));
        let txt = emit(
            &mut m,
            b,
            Op::TryGetGlobal {
                name: txt_sym,
                default: Some(udef),
            },
        );
        let cr_sym = m.sym.intern("create");
        let cr_fn = emit(
            &mut m,
            b,
            Op::LoadProp {
                object: txt,
                name: cr_sym,
            },
        );
        let hi = load_string(&mut m, b, "Hi");
        let _ = emit(
            &mut m,
            b,
            Op::Call {
                callee: cr_fn,
                this: Some(txt),
                args: vec![hi],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }
    let f_render = add_ark_fn(&mut m, "initialRender", FunctionKind::Function);
    {
        let b = entry_of(&m, f_render);
        let this_v = m.func(f_render).unwrap().params[2];
        let obs_sym = m.sym.intern("observeComponentCreation2");
        let obs_fn = emit(
            &mut m,
            b,
            Op::LoadProp {
                object: this_v,
                name: obs_sym,
            },
        );
        let df = emit(
            &mut m,
            b,
            Op::DefineFunc {
                env: erek_ir::EnvBase::Current,
                body: f_txt_obs,
                captures: vec![],
                length: 2,
            },
        );
        let cl = emit(&mut m, b, Op::AllocClosure { func: df });
        let txt_sym = m.sym.intern("Text");
        let ucid = m.consts.push(Const::Undefined);
        let udef = emit(&mut m, b, Op::LoadConst(ucid));
        let txt_g = emit(
            &mut m,
            b,
            Op::TryGetGlobal {
                name: txt_sym,
                default: Some(udef),
            },
        );
        let _ = emit(
            &mut m,
            b,
            Op::Call {
                callee: obs_fn,
                this: Some(this_v),
                args: vec![cl, txt_g],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }

    let f_main = add_ark_fn(&mut m, "func_main_0", FunctionKind::Function);
    {
        let b = entry_of(&m, f_main);
        let ucid = m.consts.push(Const::Undefined);
        // `live_undef` has TWO uses across `sideEffect(live_undef, live_undef)` so
        // Stage A materializes `const v... = undefined;` in `func_main_0`!
        let live_undef = emit(&mut m, b, Op::LoadConst(ucid));

        let vpu_sym = m.sym.intern("ViewPU");
        let udef2 = emit(&mut m, b, Op::LoadConst(ucid));
        let vpu = emit(
            &mut m,
            b,
            Op::TryGetGlobal {
                name: vpu_sym,
                default: Some(udef2),
            },
        );
        let s_rerender = m.sym.intern("rerender");
        let s_render = m.sym.intern("initialRender");
        let members = const_array(
            &mut m,
            vec![
                Const::String(s_rerender),
                Const::method_ref(f_rerender),
                Const::String(s_render),
                Const::method_ref(f_render),
            ],
        );
        let cls_val = emit(
            &mut m,
            b,
            Op::DefineClass(Box::new(erek_ir::DefineClassData {
                ctor: f_ctor,
                heritage: Some(vpu),
                members,
                member_attrs: vec![],
                count: 2,
            })),
        );
        let reg_sym = m.sym.intern("registerNamedRoute");
        let udef_reg = emit(&mut m, b, Op::LoadConst(ucid));
        let reg_fn = emit(
            &mut m,
            b,
            Op::TryGetGlobal {
                name: reg_sym,
                default: Some(udef_reg),
            },
        );
        let empty_route = load_string(&mut m, b, "");
        let _ = emit(
            &mut m,
            b,
            Op::Call {
                callee: reg_fn,
                this: None,
                args: vec![cls_val, empty_route],
                kind: CallKind::Direct,
            },
        );

        let se_sym = m.sym.intern("sideEffect");
        let udef3 = emit(&mut m, b, Op::LoadConst(ucid));
        let se_fn = emit(
            &mut m,
            b,
            Op::TryGetGlobal {
                name: se_sym,
                default: Some(udef3),
            },
        );
        let _ = emit(
            &mut m,
            b,
            Op::Call {
                callee: se_fn,
                this: None,
                args: vec![live_undef, live_undef],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }

    let ark_opts = arkui_emit_options();
    let out = decompile_module(&m, &ark_opts).text;
    assert!(
        out.contains("@Component\nstruct LiveCard"),
        "ArkUI struct must be recovered:\n{out}"
    );
    assert!(
        out.contains("= undefined;") && out.contains("(v28, v28)"),
        "live `const t = undefined;` referenced by surviving statement in func_main_0 must NOT be stripped:\n{out}"
    );
}

#[test]
fn esm_side_effect_request_order_quoted_export_import_collision_and_ohmurl_4_and_5_field() {
    // 1. Single-file ESM: side-effect-only `"./polyfill"` at `module_requests[0]`
    //    must emit BEFORE `import { foo as foo$1 } from "./app";` (`foo` collides
    //    with top-level `var foo;`), and non-ident export `"a-b"` must be quoted!
    {
        let mut m = mk_module();
        let s_poly = m.sym.intern("./polyfill");
        let s_app = m.sym.intern("./app");
        let s_foo = m.sym.intern("foo");
        let s_local = m.sym.intern("localVal");
        let s_ab = m.sym.intern("a-b");

        m.module_requests = vec![
            ModuleRequest {
                specifier: s_poly,
                lazy: false,
            },
            ModuleRequest {
                specifier: s_app,
                lazy: false,
            },
        ];
        m.imports = vec![ImportDecl::Regular {
            local_name: s_foo,
            import_name: s_foo,
            module_request: s_app,
        }];
        m.exports = vec![ExportDecl::Local {
            local_name: s_local,
            export_name: s_ab,
        }];

        let main = add_func_named(&mut m, "func_main_0");
        let b = entry_of(&m, main);
        let _this = add_param(&mut m, main);
        let imp_foo = emit(
            &mut m,
            b,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::External,
            },
        );
        // Colliding top-level `StoreGlobal` on `"foo"`:
        emit_void(
            &mut m,
            b,
            Op::StoreGlobal {
                name: s_foo,
                value: imp_foo,
            },
        );
        emit_void(
            &mut m,
            b,
            Op::StoreModuleVar {
                index: 0,
                value: imp_foo,
            },
        );
        let lv = emit(
            &mut m,
            b,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::Local,
            },
        );
        emit_void(
            &mut m,
            b,
            Op::ThrowUndefinedIfHoleWithName {
                name: s_local,
                value: lv,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });

        let text = decompile_module(&m, &EmitOptions::default()).text;
        let poly_pos = text
            .find("import \"./polyfill\";")
            .expect("side-effect import must be emitted");
        let app_pos = text
            .find("import { foo as foo$1 } from \"./app\";")
            .unwrap_or_else(|| panic!("colliding import must disambiguate to foo$1:\n{text}"));
        assert!(
            poly_pos < app_pos,
            "[[RequestedModules]] order must emit ./polyfill before ./app:\n{text}"
        );
        assert!(
            text.contains("export { localVal as \"a-b\" };"),
            "non-ident export name must be quoted:\n{text}"
        );
    }

    // 2. `--split-modules` with 4-field (`@normalized:N&&entry&ets/util/Four`)
    //    and 5-field (`@normalized:N&entry&com.demo&ets/pages/Five&1.0.0`) OHMUrls:
    {
        let mut m = Module::new();
        let d4 = m.sym.intern("L@normalized:N&&entry&ets/util/Four;");
        let c4 = ClassData::new(d4, d4);
        let s_x = m.sym.intern("x");
        m.classes.push(c4);
        let _ = m.add_module_record(erek_ir::ModuleRecord {
            name: d4,
            owner_class: Some(ClassId::new(0)),
            entry_func: None,
            kind: erek_ir::ModuleRecordKind::Esm(EsModule {
                imports: vec![],
                exports: vec![ExportDecl::Local {
                    local_name: s_x,
                    export_name: s_x,
                }],
                module_requests: vec![],
            }),
        });

        let d5 = m
            .sym
            .intern("L@normalized:N&entry&com.demo&ets/pages/Five&1.0.0;");
        let c5 = ClassData::new(d5, d5);
        let req4 = m.sym.intern("@normalized:N&&entry&ets/util/Four&");
        m.classes.push(c5);
        let _ = m.add_module_record(erek_ir::ModuleRecord {
            name: d5,
            owner_class: Some(ClassId::new(1)),
            entry_func: None,
            kind: erek_ir::ModuleRecordKind::Esm(EsModule {
                imports: vec![ImportDecl::Regular {
                    local_name: s_x,
                    import_name: s_x,
                    module_request: req4,
                }],
                exports: vec![],
                module_requests: vec![ModuleRequest {
                    specifier: req4,
                    lazy: false,
                }],
            }),
        });

        for ci in 0..2u32 {
            let fid = FuncId::new(ci);
            let fn_sym = m.sym.intern("func_main_0");
            let mut fd = FunctionData::new(ClassId::new(ci), fn_sym, FunctionKind::Function);
            fd.modifiers |= Modifiers::STATIC;
            m.functions.push(fd);
            m.classes[ci as usize].methods.push(fid);
            let b = add_block(&mut m, fid);
            for _ in 0..3 {
                add_param(&mut m, fid);
            }
            emit_void(&mut m, b, Op::Return { value: None });
        }

        let split = ohos_decompile_module_split(&m, &EmitOptions::default());
        let paths: Vec<&str> = split.files.iter().map(|f| f.rel_path.as_str()).collect();
        assert!(
            paths.contains(&"ets/util/Four.js") && paths.contains(&"ets/pages/Five.js"),
            "both 4-field and 5-field @normalized: OHMUrls must split cleanly: {paths:?}"
        );
        let five = split
            .files
            .iter()
            .find(|f| f.rel_path == "ets/pages/Five.js")
            .unwrap();
        assert!(
            five.text.contains("from \"../util/Four\""),
            "5-field record importing 4-field @normalized: OHMUrl must rewrite to relative path:\n{}",
            five.text
        );
    }
}

fn body_only(m: &Module) -> String {
    let d = decompile_module(m, &EmitOptions::default());
    let mut lines: Vec<&str> = d.text.lines().collect();
    assert!(lines.len() >= 2, "header missing:\n{}", d.text);
    let mut out = lines.split_off(2).join("\n");
    if !out.is_empty() {
        out.push('\n');
    }
    out
}

fn wire_phi(m: &mut Module, phi_val: ValueId, entries: Vec<(Edge, ValueId)>) {
    let erek_ir::ValueDef::Inst(iid) = m.value(phi_val).unwrap().def else {
        panic!("expected instruction-defined phi value");
    };
    m.inst_mut(iid).unwrap().op = Op::Phi { entries };
}

#[test]
fn issue87_precedence_escaping_bigint_regexp_loc_and_arkui() {
    // 1. String `\0` + digit, BigInt > 2^53-1, negative literal precedence,
    //    RegExp escaping, R5-D1 Option B BigInt unary ops, and sentinel
    //    `Loc { line: u32::MAX }` suppression.
    {
        let mut m = mk_module();
        let f = add_func_named(&mut m, "lexAndPrec");
        let b = entry_of(&m, f);
        let _this = add_param(&mut m, f);
        let p1 = add_param(&mut m, f);
        let p2 = add_param(&mut m, f);

        // NUL byte followed by `'1'` vs NUL byte followed by `'b'`
        let s_octal_hazard = load_string(&mut m, b, "a\x001b");
        let s_plain_nul = load_string(&mut m, b, "a\x00b");

        // `Const::Int64` and `Const::UInt64` > 2^53 - 1
        let big_i64 = load_const(&mut m, b, Const::Int64(9_007_199_254_740_993));
        let big_u64 = load_const(&mut m, b, Const::UInt64(9_007_199_254_740_995));

        // Negative numeric literal precedence: `(-1.0).x`, `(-2.0) ** p1`, `-(-3.0)`
        let neg1 = load_number(&mut m, b, -1.0);
        let sx = intern(&mut m, "x");
        let neg_prop = emit(
            &mut m,
            b,
            Op::LoadProp {
                object: neg1,
                name: sx,
            },
        );
        let neg2 = load_number(&mut m, b, -2.0);
        let neg_exp = emit(
            &mut m,
            b,
            Op::BinaryOp {
                op: BinOp::Exp,
                lhs: neg2,
                rhs: p1,
            },
        );
        let neg3 = load_number(&mut m, b, -3.0);
        let double_neg = emit(
            &mut m,
            b,
            Op::UnaryOp {
                op: UnOp::Minus,
                operand: neg3,
            },
        );

        // RegExp: empty `""`, unescaped `"a/b"`, already-escaped `"a\/b"`
        let s_empty = intern(&mut m, "");
        let re_empty = emit(
            &mut m,
            b,
            Op::AllocRegExp {
                pattern: s_empty,
                flags: 0,
            },
        );
        let s_slash = intern(&mut m, "a/b");
        let re_slash = emit(
            &mut m,
            b,
            Op::AllocRegExp {
                pattern: s_slash,
                flags: 0,
            },
        );
        let s_esc_slash = intern(&mut m, r"a\/b");
        let re_esc_slash = emit(
            &mut m,
            b,
            Op::AllocRegExp {
                pattern: s_esc_slash,
                flags: 0,
            },
        );

        // R5-D1 Option B: BigInt `ToNumeric`, `Inc`, `Dec`
        let sym_5 = intern(&mut m, "5");
        let bi_cid = m.consts.push(Const::BigInt(sym_5));
        let bi5_a = emit(&mut m, b, Op::LoadConst(bi_cid));
        m.values[bi5_a.index()].ty = Ty::DynPrim(DynPrim::BigInt);
        let bi_tonum = emit(
            &mut m,
            b,
            Op::UnaryOp {
                op: UnOp::ToNumeric,
                operand: bi5_a,
            },
        );
        let bi5_b = emit(&mut m, b, Op::LoadConst(bi_cid));
        m.values[bi5_b.index()].ty = Ty::DynPrim(DynPrim::BigInt);
        let bi_inc = emit(
            &mut m,
            b,
            Op::UnaryOp {
                op: UnOp::Inc,
                operand: bi5_b,
            },
        );
        let bi5_c = emit(&mut m, b, Op::LoadConst(bi_cid));
        m.values[bi5_c.index()].ty = Ty::DynPrim(DynPrim::BigInt);
        let bi_dec = emit(
            &mut m,
            b,
            Op::UnaryOp {
                op: UnOp::Dec,
                operand: bi5_c,
            },
        );

        // Sentinel `Loc { line: u32::MAX, column: 0 }` must be suppressed under `line_anchors: true`.
        let call_val = emit(
            &mut m,
            b,
            Op::Call {
                callee: p2,
                this: None,
                args: vec![
                    s_octal_hazard,
                    s_plain_nul,
                    big_i64,
                    big_u64,
                    neg_prop,
                    neg_exp,
                    double_neg,
                    re_empty,
                    re_slash,
                    re_esc_slash,
                    bi_tonum,
                    bi_inc,
                    bi_dec,
                ],
                kind: CallKind::Dynamic,
            },
        );
        let erek_ir::ValueDef::Inst(call_iid) = m.value(call_val).unwrap().def else {
            unreachable!()
        };
        m.inst_mut(call_iid).unwrap().loc = Some(Loc {
            line: u32::MAX,
            column: Some(0),
        });
        emit_void(
            &mut m,
            b,
            Op::Return {
                value: Some(call_val),
            },
        );

        let out = decompile_module(
            &m,
            &EmitOptions {
                line_anchors: true,
                ..EmitOptions::default()
            },
        )
        .text;

        assert!(out.contains(r#""a\x001b""#), "digit after NUL:\n{out}");
        assert!(out.contains(r#""a\0b""#), "non-digit after NUL:\n{out}");
        assert!(
            out.contains("9007199254740993n") && out.contains("9007199254740995n"),
            "unsafe 64-bit ints must render as BigInt:\n{out}"
        );
        assert!(out.contains("(-1.0).x"), "negative member base:\n{out}");
        assert!(out.contains("(-2.0) ** p1"), "negative ** LHS:\n{out}");
        assert!(out.contains("-(-3.0)"), "double unary minus:\n{out}");
        assert!(
            out.contains("/(?:)/") && out.contains(r"/a\/b/") && !out.contains(r"/a\\/b/"),
            "RegExp empty and slash escaping:\n{out}"
        );
        assert!(
            !out.contains("+5n") && out.contains("5n + 1n") && out.contains("5n - 1n"),
            "BigInt ToNumeric/Inc/Dec (R5-D1 Option B):\n{out}"
        );
        assert!(
            !out.contains("4294967295"),
            "sentinel u32::MAX line anchor must be suppressed:\n{out}"
        );
    }

    // 2. `--arkui`: string literals containing `this.__foo` / `v1_1.bar` must stay
    //    untouched, and user `if ("finalizeConstruction" in p1)` must NOT be elided!
    {
        let mut m = Module::new();
        let desc = m.sym.intern("L@bundle:app/entry/ets/pages/Safe;");
        m.classes.push(ClassData::new(desc, desc));
        let cid = ClassId::new(0);

        let add_fn3 = |m: &mut Module, name: &str, kind: FunctionKind| -> FuncId {
            let sym = m.sym.intern(name);
            let fid = FuncId::new(m.functions.len() as u32);
            let mut fd = FunctionData::new(cid, sym, kind);
            fd.modifiers |= Modifiers::STATIC;
            m.functions.push(fd);
            m.classes[0].methods.push(fid);
            let bid = BlockId::new(m.blocks.len() as u32);
            m.blocks.push(Block::default());
            m.func_mut(fid).unwrap().blocks.push(bid);
            for _ in 0..3 {
                add_param(m, fid);
            }
            fid
        };

        let f_ctor = add_fn3(&mut m, "SafeView", FunctionKind::Constructor);
        {
            let b = entry_of(&m, f_ctor);
            let this = m.func(f_ctor).unwrap().params[2];
            let s_msg = m.sym.intern("__msg");
            let g_obs = m.sym.intern("ObservedPropertySimplePU");
            let u_cid = m.consts.push(Const::Undefined);
            let u = emit(&mut m, b, Op::LoadConst(u_cid));
            let obs_cls = emit(
                &mut m,
                b,
                Op::TryGetGlobal {
                    name: g_obs,
                    default: Some(u),
                },
            );
            let init_s = load_string(&mut m, b, "this.__msg and v1_1.raw stay literal");
            let prop = emit(
                &mut m,
                b,
                Op::Call {
                    callee: obs_cls,
                    this: None,
                    args: vec![init_s, this],
                    kind: CallKind::New,
                },
            );
            emit_void(
                &mut m,
                b,
                Op::StoreProp {
                    object: this,
                    name: s_msg,
                    value: prop,
                },
            );
            emit_void(&mut m, b, Op::Return { value: Some(this) });
        }

        let f_render = add_fn3(&mut m, "initialRender", FunctionKind::Function);
        {
            let b = entry_of(&m, f_render);
            emit_void(&mut m, b, Op::Return { value: None });
        }

        let f_helper = add_fn3(&mut m, "helper", FunctionKind::Function);
        {
            let p1 = add_param(&mut m, f_helper);
            let b0 = entry_of(&m, f_helper);
            let b_then = add_block(&mut m, f_helper);
            let b_join = add_block(&mut m, f_helper);

            let fc = load_string(&mut m, b0, "finalizeConstruction");
            let has_fc = emit(
                &mut m,
                b0,
                Op::Compare {
                    op: CmpOp::In,
                    lhs: fc,
                    rhs: p1,
                },
            );
            let cond = emit(
                &mut m,
                b0,
                Op::UnaryOp {
                    op: UnOp::IsTrue,
                    operand: has_fc,
                },
            );
            emit_void(
                &mut m,
                b0,
                Op::CondBranch {
                    cond,
                    true_dest: b_then,
                    false_dest: b_join,
                },
            );
            let lit = load_string(&mut m, b_then, "keep this.__msg and v1_1.foo");
            emit_void(&mut m, b_then, Op::Return { value: Some(lit) });
            emit_void(&mut m, b_join, Op::Return { value: None });
            link(&mut m, b0, b_then);
            link(&mut m, b0, b_join);
        }

        let f_main = add_fn3(&mut m, "func_main_0", FunctionKind::Function);
        {
            let b = entry_of(&m, f_main);
            let g_vpu = m.sym.intern("ViewPU");
            let u_cid = m.consts.push(Const::Undefined);
            let u = emit(&mut m, b, Op::LoadConst(u_cid));
            let vpu = emit(
                &mut m,
                b,
                Op::TryGetGlobal {
                    name: g_vpu,
                    default: Some(u),
                },
            );
            let s_render = m.sym.intern("initialRender");
            let s_helper = m.sym.intern("helper");
            let items = [
                Const::String(s_render),
                Const::method_ref(f_render),
                Const::String(s_helper),
                Const::method_ref(f_helper),
            ]
            .map(|c| m.consts.intern(c));
            let members = m.consts.push_array(items.to_vec());
            let _cls_val = emit(
                &mut m,
                b,
                Op::DefineClass(Box::new(erek_ir::DefineClassData {
                    ctor: f_ctor,
                    heritage: Some(vpu),
                    members,
                    member_attrs: vec![],
                    count: 2,
                })),
            );
            // Non-polyfill user `if` mentioning `"finalizeConstruction"` in `func_main_0`:
            let b_then = add_block(&mut m, f_main);
            let b_end = add_block(&mut m, f_main);
            let fc = load_string(&mut m, b, "finalizeConstruction");
            let cond = emit(
                &mut m,
                b,
                Op::UnaryOp {
                    op: UnOp::IsTrue,
                    operand: fc,
                },
            );
            emit_void(
                &mut m,
                b,
                Op::CondBranch {
                    cond,
                    true_dest: b_then,
                    false_dest: b_end,
                },
            );
            let _ = emit(
                &mut m,
                b_then,
                Op::Call {
                    callee: vpu,
                    this: None,
                    args: vec![],
                    kind: CallKind::Dynamic,
                },
            );
            emit_void(&mut m, b_then, Op::Branch { dest: b_end });
            emit_void(&mut m, b_end, Op::Return { value: None });
            link(&mut m, b, b_then);
            link(&mut m, b, b_end);
            link(&mut m, b_then, b_end);
        }

        let out = decompile_module(&m, &arkui_emit_options()).text;
        assert!(
            out.contains(r#""this.__msg and v1_1.raw stay literal""#)
                && out.contains(r#""keep this.__msg and v1_1.foo""#),
            "ArkUI AST rewrite must never corrupt string literals:\n{out}"
        );
        assert!(
            out.contains(r#"if ("finalizeConstruction")"#),
            "non-polyfill user if mentioning finalizeConstruction must NOT be elided:\n{out}"
        );
    }
}
