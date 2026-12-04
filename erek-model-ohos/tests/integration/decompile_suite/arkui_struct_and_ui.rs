//! Golden `@Entry` / `@Component struct`, reactive decorators, `@Builder`, and UI tree recovery test.

use super::*;

#[test]
fn arkui_reconstructs_entry_struct_decorators_builders_and_ui_tree() {
    let mut m = Module::new();
    let cid = add_record_class(&mut m, "Lcom.demo/entry/ets/pages/CounterPage;");

    // Constructor of `CounterPage`: `@State count = 0`, `@Prop title`,
    // `@Link active`, `@Provide("themeKey") theme = "dark"`, `@Consume("bus") bus`,
    // `@StorageLink("token") token = "abc"`.
    let f_ctor = add_fn_in_class(&mut m, cid, "CounterPage", FunctionKind::Constructor);
    {
        let b = entry_of(&m, f_ctor);
        let this = m.func(f_ctor).unwrap().params[2];

        // @State count = 0
        let obs_cls = try_global(&mut m, b, "ObservedPropertySimplePU");
        let zero = load_num(&mut m, b, 0.0);
        let prop_count_s = load_str(&mut m, b, "count");
        let obs_count = emit_val(
            &mut m,
            b,
            Op::Call {
                callee: obs_cls,
                this: None,
                args: vec![zero, this, prop_count_s],
                kind: CallKind::New,
            },
        );
        let k_count = m.sym.intern("__count");
        emit_void(
            &mut m,
            b,
            Op::StoreProp {
                object: this,
                name: k_count,
                value: obs_count,
            },
        );

        // @Prop title
        let prop_cls = try_global(&mut m, b, "SynchedPropertySimpleOneWayPU");
        let undef = m.consts.push(Const::Undefined);
        let v_undef = emit_val(&mut m, b, Op::LoadConst(undef));
        let s_title = load_str(&mut m, b, "title");
        let syn_title = emit_val(
            &mut m,
            b,
            Op::Call {
                callee: prop_cls,
                this: None,
                args: vec![v_undef, this, s_title],
                kind: CallKind::New,
            },
        );
        let k_title = m.sym.intern("__title");
        emit_void(
            &mut m,
            b,
            Op::StoreProp {
                object: this,
                name: k_title,
                value: syn_title,
            },
        );

        // @Link active
        let link_cls = try_global(&mut m, b, "SynchedPropertySimpleTwoWayPU");
        let s_active = load_str(&mut m, b, "active");
        let syn_active = emit_val(
            &mut m,
            b,
            Op::Call {
                callee: link_cls,
                this: None,
                args: vec![v_undef, this, s_active],
                kind: CallKind::New,
            },
        );
        let k_active = m.sym.intern("__active");
        emit_void(
            &mut m,
            b,
            Op::StoreProp {
                object: this,
                name: k_active,
                value: syn_active,
            },
        );

        // @Provide("themeKey") theme = "dark"
        let obs_cls2 = try_global(&mut m, b, "ObservedPropertySimplePU");
        let s_dark = load_str(&mut m, b, "dark");
        let s_theme = load_str(&mut m, b, "theme");
        let obs_theme = emit_val(
            &mut m,
            b,
            Op::Call {
                callee: obs_cls2,
                this: None,
                args: vec![s_dark, this, s_theme],
                kind: CallKind::New,
            },
        );
        let k_theme = m.sym.intern("__theme");
        emit_void(
            &mut m,
            b,
            Op::StoreProp {
                object: this,
                name: k_theme,
                value: obs_theme,
            },
        );
        let add_prov_sym = m.sym.intern("addProvidedVar");
        let add_prov_fn = emit_val(
            &mut m,
            b,
            Op::LoadProp {
                object: this,
                name: add_prov_sym,
            },
        );
        let alias_theme = load_str(&mut m, b, "themeKey");
        let read_theme = emit_val(
            &mut m,
            b,
            Op::LoadProp {
                object: this,
                name: k_theme,
            },
        );
        let _ = emit_val(
            &mut m,
            b,
            Op::Call {
                callee: add_prov_fn,
                this: Some(this),
                args: vec![alias_theme, read_theme],
                kind: CallKind::Dynamic,
            },
        );

        // @Consume("bus") bus
        let init_cons_sym = m.sym.intern("initializeConsume");
        let init_cons_fn = emit_val(
            &mut m,
            b,
            Op::LoadProp {
                object: this,
                name: init_cons_sym,
            },
        );
        let s_bus = load_str(&mut m, b, "bus");
        let cons_val = emit_val(
            &mut m,
            b,
            Op::Call {
                callee: init_cons_fn,
                this: Some(this),
                args: vec![s_bus, s_bus],
                kind: CallKind::Dynamic,
            },
        );
        let k_bus = m.sym.intern("__bus");
        emit_void(
            &mut m,
            b,
            Op::StoreProp {
                object: this,
                name: k_bus,
                value: cons_val,
            },
        );

        // @StorageLink("token") token = "abc"
        let csl_sym = m.sym.intern("createStorageLink");
        let csl_fn = emit_val(
            &mut m,
            b,
            Op::LoadProp {
                object: this,
                name: csl_sym,
            },
        );
        let s_tok_key = load_str(&mut m, b, "token");
        let s_tok_def = load_str(&mut m, b, "abc");
        let tok_val = emit_val(
            &mut m,
            b,
            Op::Call {
                callee: csl_fn,
                this: Some(this),
                args: vec![s_tok_key, s_tok_def, s_tok_key],
                kind: CallKind::Dynamic,
            },
        );
        let k_tok = m.sym.intern("__token");
        emit_void(
            &mut m,
            b,
            Op::StoreProp {
                object: this,
                name: k_tok,
                value: tok_val,
            },
        );

        emit_void(&mut m, b, Op::Return { value: Some(this) });
    }

    // Synthetic boilerplate `rerender` (must be elided under `--arkui`).
    let f_rerender = add_fn_in_class(&mut m, cid, "rerender", FunctionKind::Function);
    {
        let b = entry_of(&m, f_rerender);
        emit_void(&mut m, b, Op::Return { value: None });
    }

    // User lifecycle `aboutToAppear` (must be preserved).
    let f_appear = add_fn_in_class(&mut m, cid, "aboutToAppear", FunctionKind::Function);
    {
        let b = entry_of(&m, f_appear);
        let log_fn = try_global(&mut m, b, "print");
        let msg = load_str(&mut m, b, "mounted");
        let _ = emit_val(
            &mut m,
            b,
            Op::Call {
                callee: log_fn,
                this: None,
                args: vec![msg],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }

    // Observe closure 1: `Column.create(); Column.width("100%");` (container, no `.pop()` inside).
    let f_col_obs = add_fn_in_class(&mut m, cid, "col_obs", FunctionKind::Function);
    {
        let _elmt = add_param(&mut m, f_col_obs);
        let _is_init = add_param(&mut m, f_col_obs);
        let b = entry_of(&m, f_col_obs);
        let col = try_global(&mut m, b, "Column");
        let create_sym = m.sym.intern("create");
        let create_fn = emit_val(
            &mut m,
            b,
            Op::LoadProp {
                object: col,
                name: create_sym,
            },
        );
        let _ = emit_val(
            &mut m,
            b,
            Op::Call {
                callee: create_fn,
                this: Some(col),
                args: vec![],
                kind: CallKind::Dynamic,
            },
        );
        let width_sym = m.sym.intern("width");
        let width_fn = emit_val(
            &mut m,
            b,
            Op::LoadProp {
                object: col,
                name: width_sym,
            },
        );
        let w_arg = load_str(&mut m, b, "100%");
        let _ = emit_val(
            &mut m,
            b,
            Op::Call {
                callee: width_fn,
                this: Some(col),
                args: vec![w_arg],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }

    // Observe closure 2: `Text.create("Hello"); Text.fontSize(18); Text.pop();`
    let f_txt_obs = add_fn_in_class(&mut m, cid, "txt_obs", FunctionKind::Function);
    {
        let _elmt = add_param(&mut m, f_txt_obs);
        let _is_init = add_param(&mut m, f_txt_obs);
        let b = entry_of(&m, f_txt_obs);
        let txt = try_global(&mut m, b, "Text");
        let create_sym = m.sym.intern("create");
        let create_fn = emit_val(
            &mut m,
            b,
            Op::LoadProp {
                object: txt,
                name: create_sym,
            },
        );
        let hello = load_str(&mut m, b, "Hello");
        let _ = emit_val(
            &mut m,
            b,
            Op::Call {
                callee: create_fn,
                this: Some(txt),
                args: vec![hello],
                kind: CallKind::Dynamic,
            },
        );
        let fs_sym = m.sym.intern("fontSize");
        let fs_fn = emit_val(
            &mut m,
            b,
            Op::LoadProp {
                object: txt,
                name: fs_sym,
            },
        );
        let eighteen = load_num(&mut m, b, 18.0);
        let _ = emit_val(
            &mut m,
            b,
            Op::Call {
                callee: fs_fn,
                this: Some(txt),
                args: vec![eighteen],
                kind: CallKind::Dynamic,
            },
        );
        let pop_sym = m.sym.intern("pop");
        let pop_fn = emit_val(
            &mut m,
            b,
            Op::LoadProp {
                object: txt,
                name: pop_sym,
            },
        );
        let _ = emit_val(
            &mut m,
            b,
            Op::Call {
                callee: pop_fn,
                this: Some(txt),
                args: vec![],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }

    // Observe closure 3: Custom child `ChildBadge({ active: $active })`
    let f_child_obs = add_fn_in_class(&mut m, cid, "child_obs", FunctionKind::Function);
    {
        let _elmt = add_param(&mut m, f_child_obs);
        let _is_init = add_param(&mut m, f_child_obs);
        let b = entry_of(&m, f_child_obs);
        let this = m.func(f_child_obs).unwrap().params[2];
        let child_cls = try_global(&mut m, b, "ChildBadge");
        let empty_obj = m.consts.push(Const::ObjectLiteral {
            keys: vec![],
            values: vec![],
        });
        let props_obj = emit_val(&mut m, b, Op::AllocObject { shape: empty_obj });
        let k_active_backing = m.sym.intern("__active");
        let backing = emit_val(
            &mut m,
            b,
            Op::LoadProp {
                object: this,
                name: k_active_backing,
            },
        );
        let k_active = m.sym.intern("active");
        emit_void(
            &mut m,
            b,
            Op::StoreOwnPropName {
                object: props_obj,
                name: k_active,
                value: backing,
                kind: erek_ir::OwnStoreKind::OwnProp,
            },
        );
        let child_inst = emit_val(
            &mut m,
            b,
            Op::Call {
                callee: child_cls,
                this: None,
                args: vec![this, props_obj],
                kind: CallKind::New,
            },
        );
        let vpu = try_global(&mut m, b, "ViewPU");
        let create_sym = m.sym.intern("create");
        let create_fn = emit_val(
            &mut m,
            b,
            Op::LoadProp {
                object: vpu,
                name: create_sym,
            },
        );
        let _ = emit_val(
            &mut m,
            b,
            Op::Call {
                callee: create_fn,
                this: Some(vpu),
                args: vec![child_inst],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }

    // `initialRender`: Column { Text("Hello").fontSize(18); ChildBadge({ active: $active }); }
    let f_render = add_fn_in_class(&mut m, cid, "initialRender", FunctionKind::Function);
    {
        let b = entry_of(&m, f_render);
        let this = m.func(f_render).unwrap().params[2];
        let obs_sym = m.sym.intern("observeComponentCreation2");

        for (obs_body, comp_global) in [
            (f_col_obs, Some("Column")),
            (f_txt_obs, Some("Text")),
            (f_child_obs, None),
        ] {
            let obs_fn = emit_val(
                &mut m,
                b,
                Op::LoadProp {
                    object: this,
                    name: obs_sym,
                },
            );
            let df = emit_val(
                &mut m,
                b,
                Op::DefineFunc {
                    env: erek_ir::EnvBase::Current,
                    body: obs_body,
                    captures: vec![],
                    length: 2,
                },
            );
            let cl = emit_val(&mut m, b, Op::AllocClosure { func: df });
            let mut call_args = vec![cl];
            if let Some(cg) = comp_global {
                call_args.push(try_global(&mut m, b, cg));
            }
            let _ = emit_val(
                &mut m,
                b,
                Op::Call {
                    callee: obs_fn,
                    this: Some(this),
                    args: call_args,
                    kind: CallKind::Dynamic,
                },
            );
        }

        // `Column.pop()`
        let col = try_global(&mut m, b, "Column");
        let pop_sym = m.sym.intern("pop");
        let pop_fn = emit_val(
            &mut m,
            b,
            Op::LoadProp {
                object: col,
                name: pop_sym,
            },
        );
        let _ = emit_val(
            &mut m,
            b,
            Op::Call {
                callee: pop_fn,
                this: Some(col),
                args: vec![],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }

    // Prototype-overflow `@Builder` method (`headerBuilder(label)`).
    let f_hdr_builder = add_fn_in_class(&mut m, cid, "headerBuilder", FunctionKind::Function);
    {
        let _label = add_param(&mut m, f_hdr_builder);
        let b = entry_of(&m, f_hdr_builder);
        let this = m.func(f_hdr_builder).unwrap().params[2];
        let obs_sym = m.sym.intern("observeComponentCreation2");
        let obs_fn = emit_val(
            &mut m,
            b,
            Op::LoadProp {
                object: this,
                name: obs_sym,
            },
        );
        let df = emit_val(
            &mut m,
            b,
            Op::DefineFunc {
                env: erek_ir::EnvBase::Current,
                body: f_txt_obs,
                captures: vec![],
                length: 2,
            },
        );
        let cl = emit_val(&mut m, b, Op::AllocClosure { func: df });
        let txt_g = try_global(&mut m, b, "Text");
        let _ = emit_val(
            &mut m,
            b,
            Op::Call {
                callee: obs_fn,
                this: Some(this),
                args: vec![cl, txt_g],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }

    // `func_main_0`: finalizeConstruction polyfill + DefineClass + prototype-overflow
    // `headerBuilder` + `registerNamedRoute` entry registration.
    let f_main = add_fn_in_class(&mut m, cid, "func_main_0", FunctionKind::Function);
    {
        let b0 = entry_of(&m, f_main);
        let b_poly = add_block(&mut m, f_main);
        let b_join = add_block(&mut m, f_main);

        let fc_str = load_str(&mut m, b0, "finalizeConstruction");
        let vpu0 = try_global(&mut m, b0, "ViewPU");
        let proto_sym = m.sym.intern("prototype");
        let vpu_proto = emit_val(
            &mut m,
            b0,
            Op::LoadProp {
                object: vpu0,
                name: proto_sym,
            },
        );
        let has_fc = emit_val(
            &mut m,
            b0,
            Op::Compare {
                op: CmpOp::In,
                lhs: fc_str,
                rhs: vpu_proto,
            },
        );
        let not_fc = emit_val(
            &mut m,
            b0,
            Op::UnaryOp {
                op: UnOp::LogicalNot,
                operand: has_fc,
            },
        );
        emit_void(
            &mut m,
            b0,
            Op::CondBranch {
                cond: not_fc,
                true_dest: b_poly,
                false_dest: b_join,
            },
        );
        m.block_mut(b_poly).unwrap().preds.push(Edge {
            from: b0,
            kind: EdgeKind::Normal,
        });
        m.block_mut(b_join).unwrap().preds.push(Edge {
            from: b0,
            kind: EdgeKind::Normal,
        });

        let refl = try_global(&mut m, b_poly, "Reflect");
        let set_sym = m.sym.intern("set");
        let refl_set = emit_val(
            &mut m,
            b_poly,
            Op::LoadProp {
                object: refl,
                name: set_sym,
            },
        );
        let fc_str2 = load_str(&mut m, b_poly, "finalizeConstruction");
        let nop = load_bool(&mut m, b_poly, true);
        let _ = emit_val(
            &mut m,
            b_poly,
            Op::Call {
                callee: refl_set,
                this: Some(refl),
                args: vec![vpu_proto, fc_str2, nop],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(&mut m, b_poly, Op::Branch { dest: b_join });
        m.block_mut(b_join).unwrap().preds.push(Edge {
            from: b_poly,
            kind: EdgeKind::Normal,
        });

        let vpu = try_global(&mut m, b_join, "ViewPU");
        let s_rerender = m.sym.intern("rerender");
        let s_appear = m.sym.intern("aboutToAppear");
        let s_render = m.sym.intern("initialRender");
        let member_items = [
            Const::String(s_rerender),
            Const::method_ref(f_rerender),
            Const::String(s_appear),
            Const::method_ref(f_appear),
            Const::String(s_render),
            Const::method_ref(f_render),
        ]
        .map(|c| m.consts.intern(c));
        let members = m.consts.push_array(member_items.to_vec());
        let cls_val = emit_val(
            &mut m,
            b_join,
            Op::DefineClass(Box::new(erek_ir::DefineClassData {
                ctor: f_ctor,
                heritage: Some(vpu),
                members,
                member_attrs: vec![],
                count: 3,
            })),
        );
        let cls_proto = emit_val(
            &mut m,
            b_join,
            Op::LoadProp {
                object: cls_val,
                name: proto_sym,
            },
        );
        let df_hdr = emit_val(
            &mut m,
            b_join,
            Op::DefineFunc {
                env: erek_ir::EnvBase::Current,
                body: f_hdr_builder,
                captures: vec![],
                length: 1,
            },
        );
        let cl_hdr = emit_val(&mut m, b_join, Op::AllocClosure { func: df_hdr });
        let hdr_sym = m.sym.intern("headerBuilder");
        emit_void(
            &mut m,
            b_join,
            Op::StoreOwnPropName {
                object: cls_proto,
                name: hdr_sym,
                value: cl_hdr,
                kind: erek_ir::OwnStoreKind::OwnProp,
            },
        );

        let reg_route = try_global(&mut m, b_join, "registerNamedRoute");
        let route_name = load_str(&mut m, b_join, "");
        let _ = emit_val(
            &mut m,
            b_join,
            Op::Call {
                callee: reg_route,
                this: None,
                args: vec![cls_val, route_name],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_join, Op::Return { value: None });
    }

    // 1. Default (`arkui: false`) keeps raw JS `class CounterPage extends ViewPU`
    let raw_js = decompile_module(&m, &EmitOptions::default());
    assert!(
        raw_js.text.contains("extends ViewPU"),
        "default mode must keep JS class output:\n{}",
        raw_js.text
    );
    assert!(!raw_js.text.contains("@Component"));

    // 2. Opt-in `--arkui` reconstructs `@Entry @Component struct CounterPage`
    let ark = decompile_module(
        &m,
        &EmitOptions {
            extension: Some(arkui_extension()),
            split_policy: Some(OHOS_SPLIT_POLICY),
            ..Default::default()
        },
    );
    let t = &ark.text;
    assert!(
        t.contains("@Entry\n@Component\nstruct CounterPage {"),
        "{t}"
    );
    assert!(t.contains("@State count: any = 0.0;"), "{t}");
    assert!(t.contains("@Prop title: any;"), "{t}");
    assert!(t.contains("@Link active: any;"), "{t}");
    assert!(
        t.contains("@Provide(\"themeKey\") theme: any = \"dark\";"),
        "{t}"
    );
    assert!(t.contains("@Consume bus: any;"), "{t}");
    assert!(
        t.contains("@StorageLink(\"token\") token: any = \"abc\";"),
        "{t}"
    );
    assert!(
        !t.contains("rerender("),
        "synthetic rerender must be elided:\n{t}"
    );
    assert!(
        !t.contains("finalizeConstruction"),
        "polyfill must be elided:\n{t}"
    );
    assert!(
        t.contains("aboutToAppear() {"),
        "lifecycle must survive:\n{t}"
    );
    assert!(
        t.contains("@Builder\n  headerBuilder("),
        "overflow @Builder:\n{t}"
    );
    assert!(t.contains("build() {"), "{t}");
    assert!(t.contains("Column() {"), "{t}");
    assert!(
        t.contains("Text(\"Hello\")\n        .fontSize(18.0)"),
        "{t}"
    );
    assert!(t.contains("ChildBadge({ active: $active })"), "{t}");
    assert!(t.contains(".width(\"100%\")"), "{t}");

    // 3. Streaming writer matches `decompile_module` byte-for-byte under `--arkui`.
    let mut streamed = Vec::new();
    let streamed_stats = decompile_module_to_writer(
        &m,
        &EmitOptions {
            extension: Some(arkui_extension()),
            split_policy: Some(OHOS_SPLIT_POLICY),
            ..Default::default()
        },
        &mut streamed,
    )
    .expect("stream arkui");
    assert_eq!(String::from_utf8(streamed).expect("utf8"), ark.text);
    assert_eq!(streamed_stats, ark.stats);
}
