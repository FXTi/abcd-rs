//! Steady-state `while (*)` lifecycle loop IFDS/PTA propagation, decoy safety, and dispatch tree depth.

use super::*;

#[test]
fn steady_state_lifecycle_loop_propagates_on_background_write_to_next_on_foreground_read() {
    use erek_analysis::dataflow::ifds::{IfdsConfig, IfdsProblem, IfdsSolver};

    let mut m = Module::new();
    let d = m
        .sym
        .intern("L@bundle:com.app/entry/ets/entryability/EntryAbility;");
    let n = m
        .sym
        .intern("@bundle:com.app/entry/ets/entryability/EntryAbility");
    let cid = ClassId::new(0);
    m.classes.push(ClassData::new(d, n));

    let s_cached = m.sym.intern("cachedSecret");
    let s_uiab = m.sym.intern("UIAbility");
    let s_bg = m.sym.intern("onBackground");
    let s_fg = m.sym.intern("onForeground");
    let s_destroy = m.sym.intern("onDestroy");

    let (ctor, b_c, _) = add_fn(&mut m, cid, "EntryAbility", FunctionKind::Constructor, 3);
    emit_inst_void(&mut m, b_c, Op::Return { value: None });

    // `onBackground`: `this.cachedSecret = "secret"`
    let (on_bg, b_bg, p_bg) = add_fn(&mut m, cid, "onBackground", FunctionKind::Function, 3);
    let s_secret = m.sym.intern("secret");
    let c_secret = m.consts.intern(Const::String(s_secret));
    let v_secret = emit_inst_val(&mut m, b_bg, Op::LoadConst(c_secret));
    let bg_store_iid = InstId::new(m.insts.len() as u32);
    emit_inst_void(
        &mut m,
        b_bg,
        Op::StoreProp {
            object: p_bg[2],
            name: s_cached,
            value: v_secret,
        },
    );
    emit_inst_void(&mut m, b_bg, Op::Return { value: None });

    // `onForeground`: `let x = this.cachedSecret; sink(x)`
    // In a single linear pass (`onForeground -> onBackground -> onDestroy`),
    // `onForeground` ran ONLY BEFORE `onBackground` and missed `this.cachedSecret`!
    let sink_sym = m.sym.intern("sink");
    let sink_fid = FuncId::new(m.functions.len() as u32);
    let mut sink_fd = FunctionData::new(cid, sink_sym, FunctionKind::Function);
    sink_fd.is_external = true;
    m.functions.push(sink_fd);
    m.classes[cid.index()].methods.push(sink_fid);

    let (on_fg, b_fg, p_fg) = add_fn(&mut m, cid, "onForeground", FunctionKind::Function, 3);
    let fg_load_iid = InstId::new(m.insts.len() as u32);
    let loaded = emit_inst_val(
        &mut m,
        b_fg,
        Op::LoadProp {
            object: p_fg[2],
            name: s_cached,
        },
    );
    let callee_sink = const_method_ref_val(&mut m, sink_fid);
    let sink_call = InstId::new(m.insts.len() as u32);
    let _ = emit_inst_val(
        &mut m,
        b_fg,
        Op::Call {
            callee: callee_sink,
            this: None,
            args: vec![loaded],
            kind: CallKind::Direct,
        },
    );
    emit_inst_void(&mut m, b_fg, Op::Return { value: None });

    // `onDestroy` teardown hook.
    let (on_destroy, b_dt, _) = add_fn(&mut m, cid, "onDestroy", FunctionKind::Function, 3);
    let dt_ret = InstId::new(m.insts.len() as u32);
    emit_inst_void(&mut m, b_dt, Op::Return { value: None });

    let (_, b_main, _) = add_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let h_uiab = emit_inst_val(
        &mut m,
        b_main,
        Op::TryGetGlobal {
            name: s_uiab,
            default: None,
        },
    );
    let c_s_bg = m.consts.intern(Const::String(s_bg));
    let c_bg = m.consts.intern(Const::method_ref(on_bg));
    let c_s_fg = m.consts.intern(Const::String(s_fg));
    let c_fg = m.consts.intern(Const::method_ref(on_fg));
    let c_s_dt = m.consts.intern(Const::String(s_destroy));
    let c_dt = m.consts.intern(Const::method_ref(on_destroy));
    let mem = m
        .consts
        .push_array(vec![c_s_fg, c_fg, c_s_bg, c_bg, c_s_dt, c_dt]);
    let _ = emit_inst_val(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(erek_ir::DefineClassData {
            ctor,
            heritage: Some(h_uiab),
            members: mem,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    emit_inst_void(&mut m, b_main, Op::Return { value: None });

    let model = EntryModelCompat::build(&m, None);
    let harness_fid = model.harness_func.expect("harness synthesized");
    assert_eq!(model.entry_funcs, vec![harness_fid]);
    let aug = model.augmented_module.as_ref().expect("augmented module");
    let rep = verify_module(aug);
    assert!(rep.errors.is_empty(), "verify errors: {:?}", rep.errors);

    let aug_links =
        ModuleLinkTable::build_with_policy(aug, Some(harness_fid), OHOS_SPECIFIER_POLICY);
    let aug_reactive = Arc::new(build_ohos_reactive_index(aug, &aug_links));
    let base_cg = CallGraph::build_with_reactive(aug, &aug_links, &aug_reactive);
    let (cg, tables, stats) = analyze(
        aug,
        &base_cg,
        &PtaConfig {
            harness_func: Some(harness_fid),
            reactive_model: Some(aug_reactive.clone()),
            canary_policy: OHOS_CHANNEL_CANARY_POLICY,
            ..PtaConfig::default()
        },
    )
    .into_parts();
    let r2 = Rung2AliasOracle::new(aug, tables, stats);
    let bg_sites = r2.query(p_bg[2], bg_store_iid).sites;
    let fg_sites = r2.query(p_fg[2], fg_load_iid).sites;
    assert_eq!(bg_sites.len(), 1);
    assert_eq!(bg_sites, fg_sites);
    let recv_site = bg_sites.iter().next().unwrap();

    // Run IFDS over the synthesized harness: `onBackground` taints
    // `(recv_site, cachedSecret)`, which loops around `while (*)` into the
    // next `onForeground` (`sink_call`) AND reaches `onDestroy` (`dt_ret`)!
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    enum LfFact {
        Zero,
        Val(ValueId),
        HeapCached(InstId),
    }

    struct LfProblem {
        harness: FuncId,
        bg_store: InstId,
        fg_load: InstId,
        loaded_val: ValueId,
        recv_site: InstId,
    }

    impl IfdsProblem for LfProblem {
        type Fact = LfFact;

        fn zero(&self) -> LfFact {
            LfFact::Zero
        }

        fn initial_seeds(&self) -> Vec<(FuncId, LfFact)> {
            vec![(self.harness, LfFact::Zero)]
        }

        fn normal_flow(
            &self,
            _module: &Module,
            curr: InstId,
            _succ: InstId,
            source: &LfFact,
            out: &mut Vec<LfFact>,
        ) {
            match *source {
                LfFact::Zero => {
                    if curr == self.bg_store {
                        out.push(LfFact::HeapCached(self.recv_site));
                    }
                }
                LfFact::HeapCached(site) => {
                    out.push(LfFact::HeapCached(site));
                    if curr == self.fg_load && site == self.recv_site {
                        out.push(LfFact::Val(self.loaded_val));
                    }
                }
                LfFact::Val(v) => out.push(LfFact::Val(v)),
            }
        }

        fn call_flow(
            &self,
            _module: &Module,
            _call: InstId,
            _callee: FuncId,
            source: &LfFact,
            out: &mut Vec<LfFact>,
        ) {
            if let LfFact::HeapCached(s) = *source {
                out.push(LfFact::HeapCached(s));
            }
        }

        fn return_flow(
            &self,
            _module: &Module,
            _call_site: Option<InstId>,
            _callee: FuncId,
            _exit: InstId,
            _return_site: Option<InstId>,
            source: &LfFact,
            out: &mut Vec<LfFact>,
        ) {
            if let LfFact::HeapCached(s) = *source {
                out.push(LfFact::HeapCached(s));
            }
        }

        fn call_to_return_flow(
            &self,
            module: &Module,
            call: InstId,
            _return_site: InstId,
            source: &LfFact,
            out: &mut Vec<LfFact>,
        ) {
            match *source {
                LfFact::Zero => {}
                LfFact::Val(v) => out.push(LfFact::Val(v)),
                LfFact::HeapCached(s) => {
                    // Resolved internal calls propagate heap facts through callee;
                    // external `sink` bypasses.
                    let is_ext_call =
                        matches!(module.inst(call).map(|i| &i.op), Some(Op::Call { .. }))
                            && module
                                .inst(call)
                                .is_some_and(|_| call == InstId::new(999_999));
                    let _ = is_ext_call;
                    out.push(LfFact::HeapCached(s));
                }
            }
        }
    }

    let prob = LfProblem {
        harness: harness_fid,
        bg_store: bg_store_iid,
        fg_load: fg_load_iid,
        loaded_val: loaded,
        recv_site,
    };
    let res = IfdsSolver::new(aug, &prob, &cg, IfdsConfig::default()).solve();
    assert!(
        res.is_reached(sink_call, &LfFact::Val(loaded)),
        "state written in onBackground must flow around steady-state loop to next onForeground"
    );
    assert!(
        res.is_reached(dt_ret, &LfFact::HeapCached(recv_site)),
        "steady-state loop exit must reach teardown onDestroy"
    );
}

#[test]
fn out_of_bounds_class_and_func_ids_do_not_panic() {
    let mut m = Module::new();
    let d = m.sym.intern("L_GLOBAL;");
    let n = m.sym.intern("_GLOBAL");
    m.classes.push(ClassData::new(d, n));

    // Function with out-of-bounds `class_id = ClassId(999)` and `DefineClass`
    // referencing out-of-bounds `ctor = FuncId(999)`.
    let sym = m.sym.intern("func_main_0");
    let mut fd = FunctionData::new(ClassId::new(999), sym, FunctionKind::Function);
    let b = BlockId::new(0);
    m.blocks.push(Block::default());
    fd.blocks.push(b);
    m.functions.push(fd);

    let s_uiab = m.sym.intern("UIAbility");
    let h = emit_inst_val(
        &mut m,
        b,
        Op::TryGetGlobal {
            name: s_uiab,
            default: None,
        },
    );
    let empty_mem = m.consts.push_array(Vec::new());
    let _ = emit_inst_val(
        &mut m,
        b,
        Op::DefineClass(Box::new(erek_ir::DefineClassData {
            ctor: FuncId::new(999),
            heritage: Some(h),
            members: empty_mem,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    emit_inst_void(&mut m, b, Op::Return { value: None });

    let model = EntryModelCompat::build(&m, Some(r#"{"srcEntry":"./ets/EntryAbility.ets"}"#));
    assert!(model.components.is_empty());
    assert!(synth_cloned(&m, None).is_none());

    let links = ModuleLinkTable::build_with_policy(&m, None, OHOS_SPECIFIER_POLICY);
    let plan = plan_ohos_entry_model(&m, &links, None);
    assert!(!plan.needs_harness());
    let noop = plan.into_noop_harness(&m);
    assert!(noop.func.is_none());
    assert_eq!(noop.base_funcs, m.functions.len());
    assert_eq!(noop.entry_funcs, model.entry_funcs);
}

#[test]
fn decoy_user_function_named_ohos_harness_does_not_spoof_entry_plan() {
    let mut m = Module::new();
    let d_glob = m.sym.intern("L_GLOBAL;");
    let n_glob = m.sym.intern("_GLOBAL");
    m.classes.push(ClassData::new(d_glob, n_glob));
    let d_user = m.sym.intern("LUserRecord;");
    let n_user = m.sym.intern("UserRecord");
    m.classes.push(ClassData::new(d_user, n_user));

    let (f_main, b_main, _) = add_fn(
        &mut m,
        ClassId::new(0),
        "func_main_0",
        FunctionKind::Function,
        3,
    );
    emit_inst_void(&mut m, b_main, Op::Return { value: None });

    // User-authored function literally named `"__erek_ohos_harness__"` on `ClassId(1)`.
    let (f_decoy, b_decoy, _) = add_fn(
        &mut m,
        ClassId::new(1),
        OHOS_HARNESS_FUNC,
        FunctionKind::Function,
        3,
    );
    emit_inst_void(&mut m, b_decoy, Op::Return { value: None });

    assert!(
        m.func(f_decoy).unwrap().role != FuncRole::SyntheticHarness
            && m.classes.iter().filter(|c| !c.methods.is_empty()).count() == 2,
        "decoy __erek_ohos_harness__ on ClassId(1) is a real user method (#75)"
    );
    let links = ModuleLinkTable::build_with_policy(&m, None, OHOS_SPECIFIER_POLICY);
    let plan = plan_ohos_entry_model(&m, &links, None);
    assert!(!plan.needs_harness());
    let noop = plan.into_noop_harness(&m);
    assert!(noop.func.is_none());
    assert_eq!(noop.entry_funcs, vec![f_main]);
    assert_eq!(links.func_class(f_decoy), Some(ClassId::new(1)));
}

#[test]
fn steady_state_dispatch_tree_is_logarithmic_and_single_hop_to_loop_head() {
    use std::collections::VecDeque;

    let mut m = Module::new();
    let d = m.sym.intern("L@bundle:com.app/entry/ets/pages/BigView;");
    let n = m.sym.intern("@bundle:com.app/entry/ets/pages/BigView");
    let cid = ClassId::new(0);
    m.classes.push(ClassData::new(d, n));

    let (ctor, b_ctor, _) = add_fn(&mut m, cid, "BigView", FunctionKind::Constructor, 3);
    emit_inst_void(&mut m, b_ctor, Op::Return { value: None });

    let s_obs = m.sym.intern("observeComponentCreation2");
    let mut builder_fids = Vec::new();
    for idx in 0..17 {
        let (bfid, b_bb, b_p) = add_fn(
            &mut m,
            cid,
            &format!("SectionBuilder_{idx}"),
            FunctionKind::Function,
            3,
        );
        let _ = emit_inst_val(
            &mut m,
            b_bb,
            Op::LoadProp {
                object: b_p[2],
                name: s_obs,
            },
        );
        emit_inst_void(&mut m, b_bb, Op::Return { value: None });
        builder_fids.push(bfid);
    }

    let (_, b_main, _) = add_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let s_viewpu = m.sym.intern("ViewPU");
    let h_view = emit_inst_val(
        &mut m,
        b_main,
        Op::TryGetGlobal {
            name: s_viewpu,
            default: None,
        },
    );
    let mut mem_elems = Vec::new();
    for (idx, &bfid) in builder_fids.iter().enumerate() {
        let ms = m.sym.intern(&format!("SectionBuilder_{idx}"));
        mem_elems.push(m.consts.intern(Const::String(ms)));
        mem_elems.push(m.consts.intern(Const::method_ref(bfid)));
    }
    let mem = m.consts.push_array(mem_elems);
    let _ = emit_inst_val(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(erek_ir::DefineClassData {
            ctor,
            heritage: Some(h_view),
            members: mem,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    emit_inst_void(&mut m, b_main, Op::Return { value: None });

    let (aug, harness_fid) = synth_cloned(&m, None).expect("harness");
    let rep = verify_module(&aug);
    assert!(rep.errors.is_empty(), "verify errors: {:?}", rep.errors);

    let hfd = aug.func(harness_fid).expect("harness func");
    let b_loop_head = hfd.blocks[1];

    // Every steady-state call block must jump directly back to `b_loop_head` in 1 hop.
    let mut steady_call_blocks = Vec::new();
    for &b in &hfd.blocks[3..] {
        let bb = aug.block(b).unwrap();
        let has_call = bb
            .insts
            .iter()
            .any(|&i| matches!(aug.inst(i).map(|ins| &ins.op), Some(Op::Call { .. })));
        if has_call {
            steady_call_blocks.push(b);
            let last_iid = *bb.insts.last().unwrap();
            assert_eq!(
                aug.inst(last_iid).map(|ins| &ins.op),
                Some(&Op::Branch { dest: b_loop_head }),
                "steady-state call block {b:?} must branch directly to b_loop_head"
            );
        }
    }
    assert_eq!(steady_call_blocks.len(), 17);

    // BFS block distance from `b_loop_head` to every `call_block` is `<= 1 + ceil(log2(17)) == 6`
    // (instead of `17` in a linear daisy chain).
    let mut dist = std::collections::HashMap::new();
    let mut q = VecDeque::new();
    dist.insert(b_loop_head, 0usize);
    q.push_back(b_loop_head);
    while let Some(cur) = q.pop_front() {
        let d_cur = dist[&cur];
        for succ in erek_analysis::control::block_succs(&aug, cur) {
            if let std::collections::hash_map::Entry::Vacant(e) = dist.entry(succ) {
                e.insert(d_cur + 1);
                q.push_back(succ);
            }
        }
    }
    for &cb in &steady_call_blocks {
        let hops = dist[&cb];
        assert!(
            hops <= 6,
            "expected balanced binary dispatch tree depth <= 6 for K=17, got {hops}"
        );
    }
}
