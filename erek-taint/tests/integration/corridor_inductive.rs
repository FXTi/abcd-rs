//! Inductive fixed-point `SinkCorridor` regression suite (`#99`, `Claude C1`, `Gemini S4`):
//! - Multi-hop cross-component relay (`CompA` writes `S1` -> `CompB` reads `S1` & writes `S2`
//!   -> `CompC` reads `S2` -> `sink`).
//! - Constructor-to-method `this` instance relay (`WriterPage::ctor { this.local = TAINT }`
//!   -> `WriterPage::aboutToAppear { S1.fromCtor = this.local }` -> `CompC` `sink`).
//! - Exclusion of unrelated `BaseView` pages (`this.title = TAINT`, `@State` `.set(TAINT)`,
//!   `Text.create(TAINT)`, escaped `PutLexVar` closure) and unimported `StoreModuleVar`
//!   module initializers from `corridor_safe` (`Zero` unseeded).

use erek_ir::consts::Const;
use erek_ir::module::{ClassData, EsModule, ExportDecl, ImportDecl, Modifiers, ModuleRequest};
use erek_ir::{
    BlockId, CallKind, ClassId, DefineClassData, FuncId, FunctionKind, InstId, LexEnvKind,
    LitMethodKind, MemberAttrs, Module, ModuleVarKind, Op, ValueId,
};
use erek_taint::{
    Fact, PreparedModule, SinkSpec, SourceSpec, TaintConfig, run_taint_prepared_full,
};

use crate::common::{
    add_block, add_param, alloc_object, emit, emit_void, intern, load_string, push_const,
    try_get_global,
};

fn emit_inst(m: &mut Module, b: BlockId, op: Op) -> InstId {
    let v = emit(m, b, op);
    match m.value(v).unwrap().def {
        erek_ir::ValueDef::Inst(iid) => iid,
        _ => unreachable!(),
    }
}

fn add_static_method(
    m: &mut Module,
    cid: ClassId,
    name: &str,
    kind: FunctionKind,
    formals: usize,
) -> (FuncId, BlockId, ValueId, Vec<ValueId>) {
    let sym = m.sym.intern(name);
    let fid = FuncId::new(m.functions.len() as u32);
    let mut fd = erek_ir::function::FunctionData::new(cid, sym, kind);
    fd.modifiers = Modifiers::STATIC;
    m.functions.push(fd);
    m.classes[cid.index()].methods.push(fid);
    let b = add_block(m, fid);
    let _func_slot = add_param(m, fid, 0);
    let _new_target = add_param(m, fid, 1);
    let this_v = add_param(m, fid, 2);
    let mut args = Vec::with_capacity(formals);
    for i in 0..formals {
        args.push(add_param(m, fid, (3 + i) as u16));
    }
    (fid, b, this_v, args)
}

fn add_empty_ctor(m: &mut Module, cid: ClassId, name: &str) -> FuncId {
    let (ctor, b, this_v, _) = add_static_method(m, cid, name, FunctionKind::Constructor, 0);
    emit_void(
        m,
        b,
        Op::Return {
            value: Some(this_v),
        },
    );
    ctor
}

fn define_class_in(
    m: &mut Module,
    b_main: BlockId,
    ctor: FuncId,
    heritage: Option<ValueId>,
    methods: &[(&str, FuncId)],
) -> ValueId {
    let mut items = Vec::with_capacity(methods.len() * 2 + 1);
    let mut attrs = Vec::with_capacity(methods.len());
    for &(mname, mfid) in methods {
        let s = intern(m, mname);
        items.push(push_const(m, Const::String(s)));
        items.push(push_const(
            m,
            Const::MethodRef {
                func: mfid,
                kind: LitMethodKind::Method,
            },
        ));
        attrs.push(MemberAttrs {
            is_static: false,
            kind: FunctionKind::Function,
        });
    }
    items.push(push_const(m, Const::Int32(methods.len() as u32)));
    let members = push_const(m, Const::ArrayLiteral(items));
    emit(
        m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor,
            heritage,
            members,
            member_attrs: attrs,
            count: 0,
        })),
    )
}

#[test]
fn inductive_corridor_converges_multihop_relay_and_ctor_this_while_excluding_decoy_pages() {
    let mut m = Module::new();
    // Record 0 (`Lshared;`): exports `S1` (slot 0) and `S2` (slot 1).
    let shared_sym = m.sym.intern("Lshared;");
    let s1_name = m.sym.intern("S1");
    let s2_name = m.sym.intern("S2");
    let mut cls_shared = ClassData::new(shared_sym, shared_sym);
    cls_shared.role = erek_ir::ClassRole::ModuleRecord;
    let cid_shared = ClassId::new(0);
    m.classes.push(cls_shared);
    m.add_module_record(erek_ir::ModuleRecord {
        name: shared_sym,
        owner_class: Some(cid_shared),
        entry_func: None,
        kind: erek_ir::ModuleRecordKind::Esm(EsModule {
            module_requests: Vec::new(),
            imports: Vec::new(),
            exports: vec![
                ExportDecl::Local {
                    local_name: s1_name,
                    export_name: s1_name,
                },
                ExportDecl::Local {
                    local_name: s2_name,
                    export_name: s2_name,
                },
            ],
        }),
    });

    // Record 1 (`Lunimported;`): exports `DEAD_EXP` (slot 0) that nobody imports.
    let unimp_sym = m.sym.intern("Lunimported;");
    let dead_exp_name = m.sym.intern("DEAD_EXP");
    let mut cls_unimp = ClassData::new(unimp_sym, unimp_sym);
    cls_unimp.role = erek_ir::ClassRole::ModuleRecord;
    let cid_unimp = ClassId::new(1);
    m.classes.push(cls_unimp);
    m.add_module_record(erek_ir::ModuleRecord {
        name: unimp_sym,
        owner_class: Some(cid_unimp),
        entry_func: None,
        kind: erek_ir::ModuleRecordKind::Esm(EsModule {
            module_requests: Vec::new(),
            imports: Vec::new(),
            exports: vec![ExportDecl::Local {
                local_name: dead_exp_name,
                export_name: dead_exp_name,
            }],
        }),
    });

    // Record 2 (`Lpages;`): imports `S1` (slot 0) and `S2` (slot 1) from `Lshared;`,
    // and hosts `CompA`, `CompB`, `CompC`, `WriterPage`, AND `DecoyPage` in the SAME record!
    let pages_sym = m.sym.intern("Lpages;");
    let shared_req = m.sym.intern("./shared");
    let mut cls_pages = ClassData::new(pages_sym, pages_sym);
    cls_pages.role = erek_ir::ClassRole::ModuleRecord;
    let cid_pages = ClassId::new(2);
    m.classes.push(cls_pages);
    m.add_module_record(erek_ir::ModuleRecord {
        name: pages_sym,
        owner_class: Some(cid_pages),
        entry_func: None,
        kind: erek_ir::ModuleRecordKind::Esm(EsModule {
            module_requests: vec![ModuleRequest {
                specifier: shared_req,
                lazy: false,
            }],
            imports: vec![
                ImportDecl::Regular {
                    module_request: shared_req,
                    import_name: s1_name,
                    local_name: s1_name,
                },
                ImportDecl::Regular {
                    module_request: shared_req,
                    import_name: s2_name,
                    local_name: s2_name,
                },
            ],
            exports: Vec::new(),
        }),
    });

    let hop1_sym = intern(&mut m, "hop1");
    let hop2_sym = intern(&mut m, "hop2");
    let local_sym = intern(&mut m, "local");
    let from_ctor_sym = intern(&mut m, "fromCtor");
    let title_sym = intern(&mut m, "title");
    let back_st_sym = intern(&mut m, "__st");
    let set_sym = intern(&mut m, "set");
    let create_sym = intern(&mut m, "create");
    let on_click_sym = intern(&mut m, "onClick");
    let appear_sym = intern(&mut m, "aboutToAppear");
    let render_sym = intern(&mut m, "initialRender");

    // `Lshared;::func_main_0`: allocates `S1` & `S2` and stores into export slots 0 & 1.
    let (_, b_main_sh, _, _) =
        add_static_method(&mut m, cid_shared, "func_main_0", FunctionKind::Function, 0);
    {
        let s1 = alloc_object(&mut m, b_main_sh);
        let s2 = alloc_object(&mut m, b_main_sh);
        emit_void(
            &mut m,
            b_main_sh,
            Op::StoreModuleVar {
                index: 0,
                value: s1,
            },
        );
        emit_void(
            &mut m,
            b_main_sh,
            Op::StoreModuleVar {
                index: 1,
                value: s2,
            },
        );
        emit_void(&mut m, b_main_sh, Op::Return { value: None });
    }

    // `Lunimported;::func_main_0`: reads `TAINT` and exports unimported `StoreModuleVar(0)`.
    let (_, b_main_unimp, _, _) =
        add_static_method(&mut m, cid_unimp, "func_main_0", FunctionKind::Function, 0);
    let unimp_entry_iid: InstId;
    {
        let t = try_get_global(&mut m, b_main_unimp, "TAINT");
        unimp_entry_iid = m.block(b_main_unimp).unwrap().insts[0];
        emit_void(
            &mut m,
            b_main_unimp,
            Op::StoreModuleVar { index: 0, value: t },
        );
        emit_void(&mut m, b_main_unimp, Op::Return { value: None });
    }

    // `CompA`: `aboutToAppear` writes `S1.hop1 = TAINT`.
    let ca_ctor = add_empty_ctor(&mut m, cid_pages, "CompA");
    let (ca_appear, b_ca_app, _, _) =
        add_static_method(&mut m, cid_pages, "ca_appear", FunctionKind::Function, 0);
    m.func_mut(ca_appear).unwrap().name = appear_sym;
    {
        let s1 = emit(
            &mut m,
            b_ca_app,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::External,
            },
        );
        let t = try_get_global(&mut m, b_ca_app, "TAINT");
        emit_void(
            &mut m,
            b_ca_app,
            Op::StoreProp {
                object: s1,
                name: hop1_sym,
                value: t,
            },
        );
        emit_void(&mut m, b_ca_app, Op::Return { value: None });
    }
    let (ca_render, b_ca_ren, _, _) =
        add_static_method(&mut m, cid_pages, "ca_render", FunctionKind::Function, 0);
    m.func_mut(ca_render).unwrap().name = render_sym;
    emit_void(&mut m, b_ca_ren, Op::Return { value: None });

    // `CompB`: `aboutToAppear` relays `S2.hop2 = S1.hop1` (2nd hop!).
    let cb_ctor = add_empty_ctor(&mut m, cid_pages, "CompB");
    let (cb_appear, b_cb_app, _, _) =
        add_static_method(&mut m, cid_pages, "cb_appear", FunctionKind::Function, 0);
    m.func_mut(cb_appear).unwrap().name = appear_sym;
    {
        let s1 = emit(
            &mut m,
            b_cb_app,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::External,
            },
        );
        let v = emit(
            &mut m,
            b_cb_app,
            Op::LoadProp {
                object: s1,
                name: hop1_sym,
            },
        );
        let s2 = emit(
            &mut m,
            b_cb_app,
            Op::LoadModuleVar {
                index: 1,
                kind: ModuleVarKind::External,
            },
        );
        emit_void(
            &mut m,
            b_cb_app,
            Op::StoreProp {
                object: s2,
                name: hop2_sym,
                value: v,
            },
        );
        emit_void(&mut m, b_cb_app, Op::Return { value: None });
    }
    let (cb_render, b_cb_ren, _, _) =
        add_static_method(&mut m, cid_pages, "cb_render", FunctionKind::Function, 0);
    m.func_mut(cb_render).unwrap().name = render_sym;
    emit_void(&mut m, b_cb_ren, Op::Return { value: None });

    // `WriterPage`: `ctor` writes `this.local = TAINT`, `aboutToAppear` writes `S1.fromCtor = this.local`.
    let (wp_ctor, b_wp_ctor, wp_c_this, _) = add_static_method(
        &mut m,
        cid_pages,
        "WriterPage",
        FunctionKind::Constructor,
        0,
    );
    {
        let t = try_get_global(&mut m, b_wp_ctor, "TAINT");
        emit_void(
            &mut m,
            b_wp_ctor,
            Op::StoreProp {
                object: wp_c_this,
                name: local_sym,
                value: t,
            },
        );
        emit_void(
            &mut m,
            b_wp_ctor,
            Op::Return {
                value: Some(wp_c_this),
            },
        );
    }
    let (wp_appear, b_wp_app, wp_a_this, _) =
        add_static_method(&mut m, cid_pages, "wp_appear", FunctionKind::Function, 0);
    m.func_mut(wp_appear).unwrap().name = appear_sym;
    {
        let lv = emit(
            &mut m,
            b_wp_app,
            Op::LoadProp {
                object: wp_a_this,
                name: local_sym,
            },
        );
        let s1 = emit(
            &mut m,
            b_wp_app,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::External,
            },
        );
        emit_void(
            &mut m,
            b_wp_app,
            Op::StoreProp {
                object: s1,
                name: from_ctor_sym,
                value: lv,
            },
        );
        emit_void(&mut m, b_wp_app, Op::Return { value: None });
    }
    let (wp_render, b_wp_ren, _, _) =
        add_static_method(&mut m, cid_pages, "wp_render", FunctionKind::Function, 0);
    m.func_mut(wp_render).unwrap().name = render_sym;
    emit_void(&mut m, b_wp_ren, Op::Return { value: None });

    // `CompC` (the ONLY sink component!): reads `S2.hop2` and `S1.fromCtor` -> `print`
    // (plus a resolved `NewLexEnv` + `GetLexVar` closure in `cid_pages` to ensure `DecoyPage`'s
    // `PutLexVar` in the SAME `ClassId` is still pruned!).
    let cc_ctor = add_empty_ctor(&mut m, cid_pages, "CompC");
    let (cc_clos, b_cc_clos, _, _) =
        add_static_method(&mut m, cid_pages, "cc_clos", FunctionKind::Function, 0);
    {
        let cap = emit(
            &mut m,
            b_cc_clos,
            Op::GetLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 0,
                kind: LexEnvKind::Plain,
            },
        );
        emit_void(&mut m, b_cc_clos, Op::Return { value: Some(cap) });
    }
    let sink_relay: InstId;
    let sink_ctor_this: InstId;
    let (cc_render, b_cc_ren, _, _) =
        add_static_method(&mut m, cid_pages, "cc_render", FunctionKind::Function, 0);
    m.func_mut(cc_render).unwrap().name = render_sym;
    {
        let _ = emit(
            &mut m,
            b_cc_ren,
            Op::NewLexEnv {
                parent: erek_ir::EnvBase::Current,
                num_vars: 1,
                kind: LexEnvKind::Plain,
            },
        );
        let c_fn = emit(
            &mut m,
            b_cc_ren,
            Op::DefineFunc {
                body: cc_clos,
                env: erek_ir::EnvBase::Current,
                captures: Vec::new(),
                length: 0,
            },
        );
        let _ = emit(
            &mut m,
            b_cc_ren,
            Op::Call {
                callee: c_fn,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        let print_fn = try_get_global(&mut m, b_cc_ren, "print");
        let s2 = emit(
            &mut m,
            b_cc_ren,
            Op::LoadModuleVar {
                index: 1,
                kind: ModuleVarKind::External,
            },
        );
        let v_hop2 = emit(
            &mut m,
            b_cc_ren,
            Op::LoadProp {
                object: s2,
                name: hop2_sym,
            },
        );
        sink_relay = emit_inst(
            &mut m,
            b_cc_ren,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![v_hop2],
                kind: CallKind::Direct,
            },
        );
        let s1 = emit(
            &mut m,
            b_cc_ren,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::External,
            },
        );
        let v_fc = emit(
            &mut m,
            b_cc_ren,
            Op::LoadProp {
                object: s1,
                name: from_ctor_sym,
            },
        );
        sink_ctor_this = emit_inst(
            &mut m,
            b_cc_ren,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![v_fc],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_cc_ren, Op::Return { value: None });
    }

    // `DecoyPage` (unrelated `BaseView` page with `TAINT` source + `this.title = TAINT`,
    // `@State` `.set(TAINT)`, `Text.create(TAINT)`, and escaped `PutLexVar` closure!).
    let (dp_clos, b_dp_clos, _, _) =
        add_static_method(&mut m, cid_pages, "dp_clos", FunctionKind::Function, 0);
    let dp_clos_entry: InstId;
    {
        let t = try_get_global(&mut m, b_dp_clos, "TAINT");
        dp_clos_entry = m.block(b_dp_clos).unwrap().insts[0];
        emit_void(
            &mut m,
            b_dp_clos,
            Op::PutLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 0,
                value: t,
                kind: LexEnvKind::Plain,
            },
        );
        emit_void(&mut m, b_dp_clos, Op::Return { value: None });
    }
    let (dp_ctor, b_dp_ctor, dp_c_this, _) =
        add_static_method(&mut m, cid_pages, "DecoyPage", FunctionKind::Constructor, 0);
    let dp_ctor_entry: InstId;
    let dp_w_site: InstId;
    let dp_w_val: ValueId;
    let dp_init_t: ValueId;
    {
        let t = try_get_global(&mut m, b_dp_ctor, "TAINT");
        dp_ctor_entry = m.block(b_dp_ctor).unwrap().insts[0];
        emit_void(
            &mut m,
            b_dp_ctor,
            Op::StoreProp {
                object: dp_c_this,
                name: title_sym,
                value: t,
            },
        );
        let obs_cls = try_get_global(&mut m, b_dp_ctor, "StateCell");
        let st_str = load_string(&mut m, b_dp_ctor, "st");
        let w = emit(
            &mut m,
            b_dp_ctor,
            Op::Call {
                callee: obs_cls,
                this: None,
                args: vec![t, dp_c_this, st_str],
                kind: CallKind::New,
            },
        );
        dp_w_val = w;
        dp_w_site = match m.value(w).unwrap().def {
            erek_ir::ValueDef::Inst(iid) => iid,
            _ => unreachable!(),
        };
        dp_init_t = t;
        emit_void(
            &mut m,
            b_dp_ctor,
            Op::StoreProp {
                object: dp_c_this,
                name: back_st_sym,
                value: w,
            },
        );
        emit_void(
            &mut m,
            b_dp_ctor,
            Op::Return {
                value: Some(dp_c_this),
            },
        );
    }
    let (dp_render, b_dp_ren, dp_r_this, _) =
        add_static_method(&mut m, cid_pages, "dp_render", FunctionKind::Function, 0);
    m.func_mut(dp_render).unwrap().name = render_sym;
    let dp_ren_entry: InstId;
    let dp_ren_w: ValueId;
    let dp_ren_t: ValueId;
    let dp_set_iid: InstId;
    {
        let _ = emit(
            &mut m,
            b_dp_ren,
            Op::NewLexEnv {
                parent: erek_ir::EnvBase::Current,
                num_vars: 1,
                kind: LexEnvKind::Plain,
            },
        );
        dp_ren_entry = m.block(b_dp_ren).unwrap().insts[0];
        let t = try_get_global(&mut m, b_dp_ren, "TAINT");
        let w = emit(
            &mut m,
            b_dp_ren,
            Op::LoadProp {
                object: dp_r_this,
                name: back_st_sym,
            },
        );
        dp_ren_w = w;
        dp_ren_t = t;
        let set_fn = emit(
            &mut m,
            b_dp_ren,
            Op::LoadProp {
                object: w,
                name: set_sym,
            },
        );
        dp_set_iid = emit_inst(
            &mut m,
            b_dp_ren,
            Op::Call {
                callee: set_fn,
                this: Some(w),
                args: vec![t],
                kind: CallKind::Dynamic,
            },
        );
        let text_cls = try_get_global(&mut m, b_dp_ren, "Text");
        let create_fn = emit(
            &mut m,
            b_dp_ren,
            Op::LoadProp {
                object: text_cls,
                name: create_sym,
            },
        );
        let _ = emit(
            &mut m,
            b_dp_ren,
            Op::Call {
                callee: create_fn,
                this: Some(text_cls),
                args: vec![t],
                kind: CallKind::Dynamic,
            },
        );
        let clos = emit(
            &mut m,
            b_dp_ren,
            Op::DefineFunc {
                body: dp_clos,
                env: erek_ir::EnvBase::Current,
                captures: Vec::new(),
                length: 0,
            },
        );
        let btn_cls = try_get_global(&mut m, b_dp_ren, "Button");
        let oc_fn = emit(
            &mut m,
            b_dp_ren,
            Op::LoadProp {
                object: btn_cls,
                name: on_click_sym,
            },
        );
        let _ = emit(
            &mut m,
            b_dp_ren,
            Op::Call {
                callee: oc_fn,
                this: Some(btn_cls),
                args: vec![clos],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(&mut m, b_dp_ren, Op::Return { value: None });
    }

    let (_, b_main_pg, _, _) =
        add_static_method(&mut m, cid_pages, "func_main_0", FunctionKind::Function, 0);
    {
        let view_pu = try_get_global(&mut m, b_main_pg, "BaseView");
        let _ = define_class_in(
            &mut m,
            b_main_pg,
            ca_ctor,
            Some(view_pu),
            &[("aboutToAppear", ca_appear), ("initialRender", ca_render)],
        );
        let _ = define_class_in(
            &mut m,
            b_main_pg,
            cb_ctor,
            Some(view_pu),
            &[("aboutToAppear", cb_appear), ("initialRender", cb_render)],
        );
        let _ = define_class_in(
            &mut m,
            b_main_pg,
            wp_ctor,
            Some(view_pu),
            &[("aboutToAppear", wp_appear), ("initialRender", wp_render)],
        );
        let _ = define_class_in(
            &mut m,
            b_main_pg,
            cc_ctor,
            Some(view_pu),
            &[("initialRender", cc_render)],
        );
        let _ = define_class_in(
            &mut m,
            b_main_pg,
            dp_ctor,
            Some(view_pu),
            &[("initialRender", dp_render)],
        );
        emit_void(&mut m, b_main_pg, Op::Return { value: None });
    }

    assert!(erek_ir::verify_module(&m).is_ok());

    #[derive(Debug)]
    struct CorridorViewRules;
    impl erek_taint::platform::PlatformNameRules for CorridorViewRules {
        fn is_non_escaping_call(
            &self,
            cand: &str,
            _arg_count: usize,
            _arg0_non_heap: bool,
        ) -> bool {
            cand == "Text.create"
        }
    }
    let model = crate::common::TestHostModel::new()
        .with_name_rules(std::sync::Arc::new(CorridorViewRules))
        .with_reactive_model(move |_m, _links, rm| {
            rm.wrapper_calls.insert(
                dp_w_site,
                crate::common::observed_wrapper_site(dp_ctor, Some(dp_init_t)),
            );
        })
        .with_taint(move |_ctx, idx| {
            idx.wrapper_sites.insert(dp_w_site);
            idx.wrapper_val_sites.extend([dp_w_val, dp_ren_w]);
            idx.wrapper_init_args.insert(dp_w_site, dp_init_t);
            idx.wrapper_set_calls
                .insert(dp_set_iid, (dp_ren_w, dp_ren_t));
        })
        .into_arc();

    for follow_returns in [true, false] {
        let cfg = TaintConfig {
            sources: vec![SourceSpec::GlobalLoad {
                name: "TAINT".to_owned(),
            }],
            sinks: vec![SinkSpec::Call {
                name: "print".to_owned(),
            }],
            lifecycle_harness: true,
            follow_returns_past_seeds: follow_returns,
            platform_model: Some(std::sync::Arc::clone(&model)),
            ..TaintConfig::default()
        };
        let prepared = PreparedModule::borrowed(&m, &cfg);
        let (report, result) = run_taint_prepared_full(&prepared, &cfg);
        assert!(
            report.hits.iter().any(|h| h.call == sink_relay),
            "follow_returns={follow_returns}: 3-component relay CompA -> S1 -> CompB -> S2 -> CompC must fire: {:?}",
            report.hits
        );
        assert!(
            report.hits.iter().any(|h| h.call == sink_ctor_this),
            "follow_returns={follow_returns}: WriterPage::ctor `this.local` -> `aboutToAppear` -> CompC must fire: {:?}",
            report.hits
        );
        for (label, iid) in [
            ("DecoyPage::ctor", dp_ctor_entry),
            ("DecoyPage::initialRender", dp_ren_entry),
            ("DecoyPage::dp_clos", dp_clos_entry),
            ("Lunimported;::func_main_0", unimp_entry_iid),
        ] {
            assert!(
                result.facts_at(iid, &Fact::Zero).is_empty(),
                "follow_returns={follow_returns}: `{label}` must be excluded from SinkCorridor (`Zero` unseeded): {:?}",
                result.facts_at(iid, &Fact::Zero)
            );
        }
    }
}

#[test]
fn shared_base_view_helper_in_t_cone_excludes_decoy_page_while_inducting_relay_page() {
    let mut m = Module::new();
    // Record 0 (`Lshared;`): exports `CHAN` (slot 0).
    let shared_sym = m.sym.intern("Lshared;");
    let chan_name = m.sym.intern("CHAN");
    let mut cls_shared = ClassData::new(shared_sym, shared_sym);
    cls_shared.role = erek_ir::ClassRole::ModuleRecord;
    let cid_shared = ClassId::new(0);
    m.classes.push(cls_shared);
    m.add_module_record(erek_ir::ModuleRecord {
        name: shared_sym,
        owner_class: Some(cid_shared),
        entry_func: None,
        kind: erek_ir::ModuleRecordKind::Esm(EsModule {
            module_requests: Vec::new(),
            imports: Vec::new(),
            exports: vec![ExportDecl::Local {
                local_name: chan_name,
                export_name: chan_name,
            }],
        }),
    });

    // Record 1 (`Lpages;`): imports `CHAN` (slot 0) and hosts `BaseView::sharedHelper`,
    // `SinkPage`, `RelayPage`, and `DecoyPage`.
    let pages_sym = m.sym.intern("Lpages;");
    let shared_req = m.sym.intern("./shared");
    let mut cls_pages = ClassData::new(pages_sym, pages_sym);
    cls_pages.role = erek_ir::ClassRole::ModuleRecord;
    let cid_pages = ClassId::new(1);
    m.classes.push(cls_pages);
    m.add_module_record(erek_ir::ModuleRecord {
        name: pages_sym,
        owner_class: Some(cid_pages),
        entry_func: None,
        kind: erek_ir::ModuleRecordKind::Esm(EsModule {
            module_requests: vec![ModuleRequest {
                specifier: shared_req,
                lazy: false,
            }],
            imports: vec![ImportDecl::Regular {
                module_request: shared_req,
                import_name: chan_name,
                local_name: chan_name,
            }],
            exports: Vec::new(),
        }),
    });

    let staged_sym = intern(&mut m, "staged");
    let payload_sym = intern(&mut m, "payload");
    let title_sym = intern(&mut m, "title");
    let observe_sym = intern(&mut m, "observeComponentCreation2");
    let appear_sym = intern(&mut m, "aboutToAppear");
    let page_show_sym = intern(&mut m, "onPageShow");
    let render_sym = intern(&mut m, "initialRender");
    let helper_sym = intern(&mut m, "sharedHelper");

    // `Lshared;::func_main_0`: allocates `CHAN` object into export slot 0.
    let (_, b_main_sh, _, _) =
        add_static_method(&mut m, cid_shared, "func_main_0", FunctionKind::Function, 0);
    {
        let ch = alloc_object(&mut m, b_main_sh);
        emit_void(
            &mut m,
            b_main_sh,
            Op::StoreModuleVar {
                index: 0,
                value: ch,
            },
        );
        emit_void(&mut m, b_main_sh, Op::Return { value: None });
    }

    // Shared sink-free `BaseView::sharedHelper` (`sharedHelper ∈ t_cone \ down`):
    // - Called directly by `SinkPage::initialRender` (so `sharedHelper ∈ t_cone`),
    // - Dispatched on all three component instances in `__erek_lifecycle_harness__` (as an
    //   inherited `@Builder` method reading `observeComponentCreation2`),
    // - Contains zero sinks and writes zero cross-harness channels (`sharedHelper ∉ down`).
    let (shared_helper, b_helper, h_this, _) = add_static_method(
        &mut m,
        cid_pages,
        "BaseView_sharedHelper",
        FunctionKind::Function,
        0,
    );
    m.func_mut(shared_helper).unwrap().name = helper_sym;
    {
        let _ = emit(
            &mut m,
            b_helper,
            Op::LoadProp {
                object: h_this,
                name: observe_sym,
            },
        );
        emit_void(&mut m, b_helper, Op::Return { value: None });
    }

    // `SinkPage`: invokes `BaseView::sharedHelper(this)` and sinks `CHAN.payload` -> `print`.
    let sp_ctor = add_empty_ctor(&mut m, cid_pages, "SinkPage");
    let sink_call: InstId;
    let (sp_render, b_sp_ren, sp_this, _) =
        add_static_method(&mut m, cid_pages, "sp_render", FunctionKind::Function, 0);
    m.func_mut(sp_render).unwrap().name = render_sym;
    {
        let helper_fn = emit(
            &mut m,
            b_sp_ren,
            Op::DefineFunc {
                body: shared_helper,
                env: erek_ir::EnvBase::Current,
                captures: Vec::new(),
                length: 0,
            },
        );
        let _ = emit(
            &mut m,
            b_sp_ren,
            Op::Call {
                callee: helper_fn,
                this: Some(sp_this),
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        let ch = emit(
            &mut m,
            b_sp_ren,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::External,
            },
        );
        let v = emit(
            &mut m,
            b_sp_ren,
            Op::LoadProp {
                object: ch,
                name: payload_sym,
            },
        );
        let print_fn = try_get_global(&mut m, b_sp_ren, "print");
        sink_call = emit_inst(
            &mut m,
            b_sp_ren,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![v],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_sp_ren, Op::Return { value: None });
    }

    // `RelayPage`:
    // - `aboutToAppear` writes `this.staged = TAINT` on `hr_relay`,
    // - `onPageShow` reads `this.staged` and writes `CHAN.payload` (read by `SinkPage`),
    // - inherits `sharedHelper`.
    let rp_ctor = add_empty_ctor(&mut m, cid_pages, "RelayPage");
    let (rp_appear, b_rp_app, rp_a_this, _) =
        add_static_method(&mut m, cid_pages, "rp_appear", FunctionKind::Function, 0);
    m.func_mut(rp_appear).unwrap().name = appear_sym;
    {
        let t = try_get_global(&mut m, b_rp_app, "TAINT");
        emit_void(
            &mut m,
            b_rp_app,
            Op::StoreProp {
                object: rp_a_this,
                name: staged_sym,
                value: t,
            },
        );
        emit_void(&mut m, b_rp_app, Op::Return { value: None });
    }
    let (rp_show, b_rp_show, rp_s_this, _) =
        add_static_method(&mut m, cid_pages, "rp_show", FunctionKind::Function, 0);
    m.func_mut(rp_show).unwrap().name = page_show_sym;
    {
        let st = emit(
            &mut m,
            b_rp_show,
            Op::LoadProp {
                object: rp_s_this,
                name: staged_sym,
            },
        );
        let ch = emit(
            &mut m,
            b_rp_show,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::External,
            },
        );
        emit_void(
            &mut m,
            b_rp_show,
            Op::StoreProp {
                object: ch,
                name: payload_sym,
                value: st,
            },
        );
        emit_void(&mut m, b_rp_show, Op::Return { value: None });
    }
    let (rp_render, b_rp_ren, _, _) =
        add_static_method(&mut m, cid_pages, "rp_render", FunctionKind::Function, 0);
    m.func_mut(rp_render).unwrap().name = render_sym;
    emit_void(&mut m, b_rp_ren, Op::Return { value: None });

    // `DecoyPage`: inherits `sharedHelper` AND writes `this.title = TAINT` in both
    // `ctor` and `aboutToAppear`, but never writes any cross-harness channel read by `t_cone`.
    let (dp_ctor, b_dp_ctor, dp_c_this, _) =
        add_static_method(&mut m, cid_pages, "DecoyPage", FunctionKind::Constructor, 0);
    let dp_ctor_entry: InstId;
    {
        let t = try_get_global(&mut m, b_dp_ctor, "TAINT");
        dp_ctor_entry = m.block(b_dp_ctor).unwrap().insts[0];
        emit_void(
            &mut m,
            b_dp_ctor,
            Op::StoreProp {
                object: dp_c_this,
                name: title_sym,
                value: t,
            },
        );
        emit_void(
            &mut m,
            b_dp_ctor,
            Op::Return {
                value: Some(dp_c_this),
            },
        );
    }
    let (dp_appear, b_dp_app, dp_a_this, _) =
        add_static_method(&mut m, cid_pages, "dp_appear", FunctionKind::Function, 0);
    m.func_mut(dp_appear).unwrap().name = appear_sym;
    let dp_appear_entry: InstId;
    {
        let t = try_get_global(&mut m, b_dp_app, "TAINT");
        dp_appear_entry = m.block(b_dp_app).unwrap().insts[0];
        emit_void(
            &mut m,
            b_dp_app,
            Op::StoreProp {
                object: dp_a_this,
                name: title_sym,
                value: t,
            },
        );
        emit_void(&mut m, b_dp_app, Op::Return { value: None });
    }
    let (dp_render, b_dp_ren, _, _) =
        add_static_method(&mut m, cid_pages, "dp_render", FunctionKind::Function, 0);
    m.func_mut(dp_render).unwrap().name = render_sym;
    let dp_render_entry: InstId;
    {
        emit_void(&mut m, b_dp_ren, Op::Return { value: None });
        dp_render_entry = m.block(b_dp_ren).unwrap().insts[0];
    }

    let (_, b_main_pg, _, _) =
        add_static_method(&mut m, cid_pages, "func_main_0", FunctionKind::Function, 0);
    {
        let view_pu = try_get_global(&mut m, b_main_pg, "BaseView");
        let _ = define_class_in(
            &mut m,
            b_main_pg,
            sp_ctor,
            Some(view_pu),
            &[
                ("initialRender", sp_render),
                ("sharedHelper", shared_helper),
            ],
        );
        let _ = define_class_in(
            &mut m,
            b_main_pg,
            rp_ctor,
            Some(view_pu),
            &[
                ("aboutToAppear", rp_appear),
                ("onPageShow", rp_show),
                ("initialRender", rp_render),
                ("sharedHelper", shared_helper),
            ],
        );
        let _ = define_class_in(
            &mut m,
            b_main_pg,
            dp_ctor,
            Some(view_pu),
            &[
                ("aboutToAppear", dp_appear),
                ("initialRender", dp_render),
                ("sharedHelper", shared_helper),
            ],
        );
        emit_void(&mut m, b_main_pg, Op::Return { value: None });
    }

    assert!(erek_ir::verify_module(&m).is_ok());

    for follow_returns in [true, false] {
        let cfg = TaintConfig {
            sources: vec![SourceSpec::GlobalLoad {
                name: "TAINT".to_owned(),
            }],
            sinks: vec![SinkSpec::Call {
                name: "print".to_owned(),
            }],
            lifecycle_harness: true,
            follow_returns_past_seeds: follow_returns,
            platform_model: Some(crate::common::TestHostModel::arc()),
            ..TaintConfig::default()
        };
        let prepared = PreparedModule::borrowed(&m, &cfg);
        let (report, result) = run_taint_prepared_full(&prepared, &cfg);
        assert!(
            report.hits.iter().any(|h| h.call == sink_call),
            "follow_returns={follow_returns}: RelayPage (`aboutToAppear` `this.staged = TAINT` -> `onPageShow` `CHAN.payload` -> SinkPage) must be inducted into `down` and fire: {:?}",
            report.hits
        );
        for (label, iid) in [
            ("DecoyPage::ctor", dp_ctor_entry),
            ("DecoyPage::aboutToAppear", dp_appear_entry),
            ("DecoyPage::initialRender", dp_render_entry),
        ] {
            assert!(
                result.facts_at(iid, &Fact::Zero).is_empty(),
                "follow_returns={follow_returns}: `{label}` must remain excluded (`Zero` unseeded) despite sharing `BaseView::sharedHelper ∈ t_cone \\ down`: {:?}",
                result.facts_at(iid, &Fact::Zero)
            );
        }
    }
}
