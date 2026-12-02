//! Unit tests for `#98` PTA scaling & precision enhancements:
//! - Correlated `dst[k] = src[k]` dynamic property copy, `Object.assign`, and
//!   constant-key `StorePropDyn` normalization;
//! - Adaptive `1-CFA -> 0-CFA` collapsing (`PackedCtx::COLLAPSED`) with lossless
//!   retroactive call-edge replay;
//! - Resumable `PtaSession` multi-wave root expansion without `> 128`-root hop cliff;
//! - External base `super(...)` constructor return and `LifecycleHarness`
//!   `CallKind::New`.

use super::*;

#[test]
fn correlated_dyn_copy_object_assign_and_const_store_prop_dyn_preserve_named_slots() {
    let mut m = mk_module();
    let main = add_func_named(&mut m, "func_main_0");
    let k_param = add_param(&mut m, main, 0);
    let b = entry_of(&m, main);

    let sym_a = intern(&mut m, "a");
    let sym_b = intern(&mut m, "b");
    let sym_c = intern(&mut m, "c");
    let sym_obj = intern(&mut m, "Object");
    let sym_assign = intern(&mut m, "assign");

    // 1. Constant string/index `StorePropDyn`: `o_const["a"] = va`, `o_const[0] = vi`
    //    must NOT smash `o_const.b`!
    let o_const = alloc_object(&mut m, b);
    let va = alloc_object(&mut m, b);
    let vb = alloc_object(&mut m, b);
    let vi = alloc_object(&mut m, b);
    let key_a = load_string(&mut m, b, "a");
    let key_zero = load_number(&mut m, b, 0.0);
    emit_void(
        &mut m,
        b,
        Op::StorePropDyn {
            object: o_const,
            key: key_a,
            value: va,
        },
    );
    emit_void(
        &mut m,
        b,
        Op::StoreProp {
            object: o_const,
            name: sym_b,
            value: vb,
        },
    );
    emit_void(
        &mut m,
        b,
        Op::StorePropDyn {
            object: o_const,
            key: key_zero,
            value: vi,
        },
    );
    let const_read_a = emit(
        &mut m,
        b,
        Op::LoadProp {
            object: o_const,
            name: sym_a,
        },
    );
    let const_read_b = emit(
        &mut m,
        b,
        Op::LoadProp {
            object: o_const,
            name: sym_b,
        },
    );
    let const_read_idx = emit(
        &mut m,
        b,
        Op::LoadPropIdx {
            object: o_const,
            index: key_zero,
        },
    );

    // 2. Correlated `for (const k in src) { dst[k] = src[k]; }` (`k_dst == k_src`
    //    with proven primitive key `NextPropName`): must copy `a -> a` and `b -> b`
    //    without merging `va` and `vb`, whereas an untyped `k_param: Ty::Any` key
    //    conservatively falls back to `Slot::Dynamic`!
    let src_loop = alloc_object(&mut m, b);
    emit_void(
        &mut m,
        b,
        Op::StoreProp {
            object: src_loop,
            name: sym_a,
            value: va,
        },
    );
    emit_void(
        &mut m,
        b,
        Op::StoreProp {
            object: src_loop,
            name: sym_b,
            value: vb,
        },
    );
    let dst_loop = alloc_object(&mut m, b);
    let k_next = emit(&mut m, b, Op::NextPropName { iterator: k_param });
    let loaded_k = emit(
        &mut m,
        b,
        Op::LoadPropDyn {
            object: src_loop,
            key: k_next,
        },
    );
    let mov_val = emit(&mut m, b, Op::Mov { src: loaded_k });
    let mov_key = emit(&mut m, b, Op::Mov { src: k_next });
    emit_void(
        &mut m,
        b,
        Op::StorePropDyn {
            object: dst_loop,
            key: mov_key,
            value: mov_val,
        },
    );
    let loop_read_a = emit(
        &mut m,
        b,
        Op::LoadProp {
            object: dst_loop,
            name: sym_a,
        },
    );
    let loop_read_b = emit(
        &mut m,
        b,
        Op::LoadProp {
            object: dst_loop,
            name: sym_b,
        },
    );

    let dst_untyped = alloc_object(&mut m, b);
    let loaded_untyped = emit(
        &mut m,
        b,
        Op::LoadPropDyn {
            object: src_loop,
            key: k_param,
        },
    );
    emit_void(
        &mut m,
        b,
        Op::StorePropDyn {
            object: dst_untyped,
            key: k_param,
            value: loaded_untyped,
        },
    );
    let untyped_read_a = emit(
        &mut m,
        b,
        Op::LoadProp {
            object: dst_untyped,
            name: sym_a,
        },
    );

    // 3. `Object.assign(dst_assign, src1, src2)` returns `dst_assign` and copies
    //    `Named` slots without polluting `Slot::Dynamic`!
    let dst_assign = alloc_object(&mut m, b);
    let src1 = alloc_object(&mut m, b);
    let src2 = alloc_object(&mut m, b);
    let vc = alloc_object(&mut m, b);
    emit_void(
        &mut m,
        b,
        Op::StoreProp {
            object: src1,
            name: sym_a,
            value: va,
        },
    );
    emit_void(
        &mut m,
        b,
        Op::StoreProp {
            object: src2,
            name: sym_c,
            value: vc,
        },
    );
    let obj_ctor = emit(
        &mut m,
        b,
        Op::TryGetGlobal {
            name: sym_obj,
            default: None,
        },
    );
    let assign_fn = emit(
        &mut m,
        b,
        Op::LoadProp {
            object: obj_ctor,
            name: sym_assign,
        },
    );
    let assign_ret = emit(
        &mut m,
        b,
        Op::Call {
            callee: assign_fn,
            this: Some(obj_ctor),
            args: vec![dst_assign, src1, src2],
            kind: CallKind::Direct,
        },
    );
    let assign_read_a = emit(
        &mut m,
        b,
        Op::LoadProp {
            object: assign_ret,
            name: sym_a,
        },
    );
    let assign_read_c = emit(
        &mut m,
        b,
        Op::LoadProp {
            object: assign_ret,
            name: sym_c,
        },
    );

    emit_void(&mut m, b, Op::Return { value: None });

    let out = run(&m);
    let (_, tables, stats) = out.into_parts();
    let oracle = Rung2AliasOracle::new(&m, tables, stats);
    let at = InstId::new(0);

    let va_sites = oracle.query(va, at).sites;
    let vb_sites = oracle.query(vb, at).sites;
    let vc_sites = oracle.query(vc, at).sites;
    let vi_sites = oracle.query(vi, at).sites;

    assert_eq!(oracle.query(const_read_a, at).sites, va_sites);
    assert!(!oracle.query(const_read_a, at).has_unknown);
    assert_eq!(oracle.query(const_read_b, at).sites, vb_sites);
    assert!(!oracle.query(const_read_b, at).has_unknown);
    assert_eq!(oracle.query(const_read_idx, at).sites, vi_sites);

    assert_eq!(oracle.query(loop_read_a, at).sites, va_sites);
    assert!(!oracle.query(loop_read_a, at).has_unknown);
    assert_eq!(oracle.query(loop_read_b, at).sites, vb_sites);
    // Untyped `k_param: Ty::Any` falls back to `Slot::Dynamic`, merging `va` and `vb`.
    assert_eq!(oracle.query(untyped_read_a, at).sites.len(), 2);
    assert!(!oracle.query(loop_read_b, at).has_unknown);

    let ret_ans = oracle.query(assign_ret, at);
    assert!(ret_ans.is_single_precise(), "{ret_ans:?}");
    assert_eq!(ret_ans.sites, oracle.query(dst_assign, at).sites);
    assert_eq!(oracle.query(assign_read_a, at).sites, va_sites);
    assert!(!oracle.query(assign_read_a, at).has_unknown);
    assert_eq!(oracle.query(assign_read_c, at).sites, vc_sites);
    assert!(!oracle.query(assign_read_c, at).has_unknown);
}

#[test]
fn adaptive_context_collapse_retroactively_replays_dynamic_callers_without_unknown_poison() {
    // Dynamic helper `id_fn(x) { return x; }` resolved ONLY via PTA (through an
    // object field, so `base.callers_of(id_fn).is_empty()`), called from 4 distinct
    // call sites under `context_collapse_threshold: Some(2)`:
    // - Call sites 1 & 2 run in 1-CFA (`Some(c1)`, `Some(c2)`);
    // - Call site 3 exceeds `k = 2`, dynamically flipping `id_fn` to
    //   `PackedCtx::COLLAPSED` and retroactively replaying call sites 1 & 2;
    // - Call site 4 wires directly into `PackedCtx::COLLAPSED`;
    // - Rooted at `main`, `(id_fn, PackedCtx::NONE)` is never scanned, yet
    //   `id_fn`'s parameter and all 4 caller return values stay `!has_unknown`!
    let mut m = mk_module();
    let (id_fn, id_params) = add_static_func(&mut m, "id_fn", 1);
    let id_ret_iid = {
        let b = entry_of(&m, id_fn);
        emit_void(
            &mut m,
            b,
            Op::Return {
                value: Some(id_params[3]),
            },
        )
    };

    let main = add_func_named(&mut m, "func_main_0");
    let b = entry_of(&m, main);
    let holder = alloc_array(&mut m, b);
    let idx0 = load_number(&mut m, b, 0.0);
    let id_clo = closure_of(&mut m, b, id_fn);
    emit_void(
        &mut m,
        b,
        Op::StorePropIdx {
            object: holder,
            index: idx0,
            value: id_clo,
        },
    );
    let dyn_callee = emit(
        &mut m,
        b,
        Op::LoadPropIdx {
            object: holder,
            index: idx0,
        },
    );

    let mut arg_vals = Vec::new();
    let mut call_results = Vec::new();
    for _ in 0..4 {
        let o = alloc_object(&mut m, b);
        let r = emit(
            &mut m,
            b,
            Op::Call {
                callee: dyn_callee,
                this: None,
                args: vec![o],
                kind: CallKind::Dynamic,
            },
        );
        arg_vals.push(o);
        call_results.push(r);
    }
    emit_void(&mut m, b, Op::Return { value: None });

    let links = ModuleLinkTable::build(&m);
    let base = CallGraph::build_with_links(&m, &links);
    assert!(
        base.callers_of(id_fn).is_empty(),
        "id_fn must be dynamically discovered so collapse happens mid-solve"
    );

    let out = analyze_with_links_and_roots(
        &m,
        &links,
        &base,
        &PtaConfig {
            context_collapse_threshold: Some(2),
            ..PtaConfig::default()
        },
        Some(&[main]),
    );
    assert_eq!(out.stats().collapsed_0cfa_funcs, 1);

    let (_, tables, stats) = out.into_parts();
    let oracle = Rung2AliasOracle::new(&m, tables, stats);

    let mut expected_union = AllocSiteSet::new();
    for &a in &arg_vals {
        expected_union.union_with(&oracle.query(a, id_ret_iid).sites);
    }
    assert_eq!(expected_union.len(), 4);

    let param_ans = oracle.query(id_params[3], id_ret_iid);
    assert!(!param_ans.has_unknown, "{param_ans:?}");
    assert_eq!(param_ans.sites, expected_union);

    for &r in &call_results {
        let r_ans = oracle.query(r, id_ret_iid);
        assert!(!r_ans.has_unknown, "{r_ans:?}");
        assert_eq!(r_ans.sites, expected_union);
    }
}

#[test]
fn pta_session_multi_wave_expansion_matches_combined_roots_and_no_128_hop_cliff() {
    let mut m = mk_module();
    let f_sym = intern(&mut m, "f");

    // Wave 1 chain `w1_0 -> w1_1 -> w1_2 -> w1_3` (3 hops) and Wave 2 chain `w2_0 -> w2_1`.
    let mut w1 = Vec::new();
    for i in 0..4 {
        let (f, _) = add_static_func(&mut m, &format!("w1_{i}"), 0);
        w1.push(f);
    }
    let w1_leaf_alloc = {
        let b3 = entry_of(&m, w1[3]);
        let o = alloc_object(&mut m, b3);
        emit_void(&mut m, b3, Op::Return { value: Some(o) });
        o
    };
    for i in (0..3).rev() {
        let bi = entry_of(&m, w1[i]);
        let mr = load_method_ref(&mut m, bi, w1[i + 1]);
        let r = emit(
            &mut m,
            bi,
            Op::Call {
                callee: mr,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, bi, Op::Return { value: Some(r) });
    }
    let w1_top_res = {
        let b0 = entry_of(&m, w1[0]);
        let ret_iid = *m.block(b0).unwrap().insts.last().unwrap();
        match &m.inst(ret_iid).unwrap().op {
            Op::Return { value: Some(v) } => *v,
            _ => unreachable!(),
        }
    };

    let (w2_0, _) = add_static_func(&mut m, "w2_0", 0);
    let (w2_1, _) = add_static_func(&mut m, "w2_1", 0);
    let w2_alloc = {
        let b1 = entry_of(&m, w2_1);
        let o = alloc_object(&mut m, b1);
        emit_void(&mut m, b1, Op::Return { value: Some(o) });
        o
    };
    let w2_res = {
        let b0 = entry_of(&m, w2_0);
        let mr = load_method_ref(&mut m, b0, w2_1);
        let r = emit(
            &mut m,
            b0,
            Op::Call {
                callee: mr,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b0, Op::Return { value: Some(r) });
        r
    };

    // Add 140 dummy root functions so `roots.len() > 128` also exercises hop 3 (`w1_0 -> w1_3`)!
    let mut big_roots = vec![w1[0], w2_0];
    for i in 0..140 {
        let (df, _) = add_static_func(&mut m, &format!("dummy_root_{i}"), 0);
        let db = entry_of(&m, df);
        let _ = f_sym;
        emit_void(&mut m, db, Op::Return { value: None });
        big_roots.push(df);
    }

    // Plus one unreached function so `root_sliced == true`.
    let (dead_fn, _) = add_static_func(&mut m, "dead_fn", 0);
    let dead_entry = entry_of(&m, dead_fn);
    emit_void(&mut m, dead_entry, Op::Return { value: None });

    let links = ModuleLinkTable::build(&m);
    let base = CallGraph::build_with_links(&m, &links);
    let cfg = PtaConfig::default();

    let mut session = PtaSession::new(&m, &links, &base, &cfg);
    session.expand_roots(Some(&[w1[0]]));
    session.expand_roots(Some(&big_roots[1..]));
    assert!(!session.is_capped());
    assert!(session.steps_taken() > 0);
    let multi_out = session.finish();

    let combined_out = analyze_with_links_and_roots(&m, &links, &base, &cfg, Some(&big_roots));
    assert_eq!(multi_out.graph(), combined_out.graph());

    let (_, tables, stats) = multi_out.into_parts();
    assert!(stats.root_sliced);
    let oracle = Rung2AliasOracle::new(&m, tables, stats);
    let at = InstId::new(0);

    // 3-hop `w1_0 -> w1_1 -> w1_2 -> w1_3` still resolves with `> 128` roots!
    let a1 = oracle.query(w1_top_res, at);
    assert!(!a1.has_unknown, "{a1:?}");
    assert_eq!(a1.sites, oracle.query(w1_leaf_alloc, at).sites);

    let a2 = oracle.query(w2_res, at);
    assert!(!a2.has_unknown, "{a2:?}");
    assert_eq!(a2.sites, oracle.query(w2_alloc, at).sites);
}

#[test]
fn external_base_view_super_call_and_lifecycle_harness_new_preserve_this_fields() {
    use crate::callgraph::ReactiveModelIndex;
    use crate::lifecycle::{
        EntryPlan, LifecycleArgSpec, LifecycleComponentSpec, LifecycleHarnessConfig,
        LifecycleHookCall,
    };
    use erek_ir::module::ClassData;
    use std::sync::Arc;

    let mut m = Module::new();
    let d0 = m.sym.intern("Lapp/entry/ets/pages/AlbumView;");
    let n0 = m.sym.intern("app/entry/ets/pages/AlbumView");
    m.classes.push(ClassData::new(d0, n0));
    let cid = ClassId::new(0);

    let base_view_sym = intern(&mut m, "BaseView");
    let more_albums_sym = intern(&mut m, "__moreAlbums");
    let init_render_sym = intern(&mut m, "initialRender");
    let rerender_sym = intern(&mut m, "rerender");

    // `AlbumView` constructor:
    // `this_after_super = super(parent, params); this_after_super.__moreAlbums = obs_prop; return this_after_super;`
    let (ctor, ctor_b, ctor_p) = add_record_fn(&mut m, cid, "AlbumView", 2);
    m.func_mut(ctor).unwrap().kind = erek_ir::FunctionKind::Constructor;
    let fn_self = emit(&mut m, ctor_b, Op::LoadFunction);
    let super_call_iid = InstId::new(m.insts.len() as u32);
    let this_after_super = emit(
        &mut m,
        ctor_b,
        Op::Call {
            callee: fn_self,
            this: None,
            args: vec![ctor_p[3], ctor_p[4]],
            kind: CallKind::Super,
        },
    );
    let obs_prop = alloc_object(&mut m, ctor_b);
    emit_void(
        &mut m,
        ctor_b,
        Op::StoreProp {
            object: this_after_super,
            name: more_albums_sym,
            value: obs_prop,
        },
    );
    emit_void(
        &mut m,
        ctor_b,
        Op::Return {
            value: Some(this_after_super),
        },
    );

    // `initialRender`: reads `this.__moreAlbums`.
    let (render, ren_b, ren_p) = add_record_fn(&mut m, cid, "initialRender", 0);
    let loaded_prop = emit(
        &mut m,
        ren_b,
        Op::LoadProp {
            object: ren_p[2],
            name: more_albums_sym,
        },
    );
    let ren_ret = emit_void(&mut m, ren_b, Op::Return { value: None });

    let (rerender, rer_b, _) = add_record_fn(&mut m, cid, "rerender", 0);
    emit_void(&mut m, rer_b, Op::Return { value: None });

    let (main_fid, main_b, _) = add_record_fn(&mut m, cid, "func_main_0", 0);
    let vp_heritage = emit(
        &mut m,
        main_b,
        Op::TryGetGlobal {
            name: base_view_sym,
            default: None,
        },
    );
    let c_ir = m.consts.intern(Const::String(init_render_sym));
    let c_ren = m.consts.intern(Const::method_ref(render));
    let c_rr = m.consts.intern(Const::String(rerender_sym));
    let c_rer = m.consts.intern(Const::method_ref(rerender));
    let c_two = m.consts.intern(Const::number(2.0));
    let members = m.consts.push_array(vec![c_ir, c_ren, c_rr, c_rer, c_two]);
    let cls_site = InstId::new(m.insts.len() as u32);
    let _ = emit(
        &mut m,
        main_b,
        Op::DefineClass(Box::new(erek_ir::DefineClassData {
            ctor,
            heritage: Some(vp_heritage),
            members,
            member_attrs: Vec::new(),
            count: 2,
        })),
    );
    emit_void(&mut m, main_b, Op::Return { value: None });

    let mut aug = m;
    let harness_fid = EntryPlan {
        config: LifecycleHarnessConfig::default(),
        init_funcs: vec![main_fid],
        shared_preamble: Vec::new(),
        pre_intern_syms: Vec::new(),
        components: vec![LifecycleComponentSpec {
            class_id: cid,
            ctor,
            ctor_args: vec![
                LifecycleArgSpec::Undefined,
                LifecycleArgSpec::FreshEmptyObject,
            ],
            context_prop: None,
            creation_calls: vec![LifecycleHookCall {
                func: render,
                args: Vec::new(),
            }],
            steady_calls: vec![LifecycleHookCall {
                func: rerender,
                args: Vec::new(),
            }],
            teardown_calls: Vec::new(),
        }],
        has_classes: true,
    }
    .append(&mut aug)
    .func
    .expect("harness");
    let links = ModuleLinkTable::build_with_harness(&aug, Some(harness_fid));
    let mut reactive = ReactiveModelIndex::from_es_accessors(&aug);
    reactive.reactive_view_classes.insert(cls_site);
    let _ = super_call_iid;
    let base = CallGraph::build_with_reactive(&aug, &links, &reactive);
    let out = analyze_with_links_and_roots(
        &aug,
        &links,
        &base,
        &PtaConfig {
            harness_func: Some(harness_fid),
            reactive_model: Some(Arc::new(reactive)),
            ..PtaConfig::default()
        },
        None,
    );
    let (_, tables, stats) = out.into_parts();
    let oracle = Rung2AliasOracle::new(&aug, tables, stats);

    // Both `this_after_super` in `AlbumView` constructor AND `this.__moreAlbums`
    // in `initialRender` resolve single-precisely without `has_unknown`!
    let super_info = oracle.site_info_at(this_after_super, ren_ret);
    assert!(super_info.is_single_precise(), "{super_info:?}");
    let prop_ans = oracle.query(loaded_prop, ren_ret);
    assert!(!prop_ans.has_unknown, "{prop_ans:?}");
    assert_eq!(prop_ans.sites, oracle.query(obs_prop, ren_ret).sites);
}

#[test]
fn mega_bundle_whole_module_adaptive_0cfa_and_explicit_override() {
    use erek_ir::function::FunctionData;
    use erek_ir::module::FunctionKind;

    let mut m = mk_module();
    let (id_fn, id_params) = add_static_func(&mut m, "id_fn", 1);
    {
        let b = entry_of(&m, id_fn);
        emit_void(
            &mut m,
            b,
            Op::Return {
                value: Some(id_params[3]),
            },
        );
    }

    let main = add_func_named(&mut m, "func_main_0");
    let b = entry_of(&m, main);
    let o1 = alloc_object(&mut m, b);
    let o2 = alloc_object(&mut m, b);
    let mr = load_method_ref(&mut m, b, id_fn);
    let r1 = emit(
        &mut m,
        b,
        Op::Call {
            callee: mr,
            this: None,
            args: vec![o1],
            kind: CallKind::Direct,
        },
    );
    let r2 = emit(
        &mut m,
        b,
        Op::Call {
            callee: mr,
            this: None,
            args: vec![o2],
            kind: CallKind::Direct,
        },
    );
    let ret = emit_void(&mut m, b, Op::Return { value: None });

    let stub_sym = intern(&mut m, "ext_stub");
    while m.functions.len() < super::super::WHOLE_MODULE_0CFA_FUNC_THRESHOLD {
        let mut ext = FunctionData::new(ClassId::new(0), stub_sym, FunctionKind::Function);
        ext.is_external = true;
        m.functions.push(ext);
    }

    let links = ModuleLinkTable::build(&m);
    let base = CallGraph::build_with_links(&m, &links);

    // Default config (`Some(16)`) on `>= 16_384` functions adaptively promotes to `0-CFA`.
    let out_default = analyze_with_links_and_roots(&m, &links, &base, &PtaConfig::default(), None);
    assert_eq!(out_default.stats().collapsed_0cfa_funcs, 1);
    let (_, tables_def, stats_def) = out_default.into_parts();
    let oracle_def = Rung2AliasOracle::new(&m, tables_def, stats_def);
    assert_eq!(oracle_def.query(r1, ret).sites.len(), 2);
    assert_eq!(oracle_def.query(r2, ret).sites.len(), 2);

    // Explicit `context_collapse_threshold` override (`None`) stays `1-CFA`.
    let out_override = analyze_with_links_and_roots(
        &m,
        &links,
        &base,
        &PtaConfig {
            context_collapse_threshold: None,
            ..PtaConfig::default()
        },
        None,
    );
    assert_eq!(out_override.stats().collapsed_0cfa_funcs, 0);
    let (_, tables_ovr, stats_ovr) = out_override.into_parts();
    let oracle_ovr = Rung2AliasOracle::new(&m, tables_ovr, stats_ovr);
    assert!(oracle_ovr.query(r1, ret).is_single_precise());
    assert!(oracle_ovr.query(r2, ret).is_single_precise());
}

#[test]
fn dynamic_add_provided_var_wildcard_channel_avoids_unknown_collapse() {
    use crate::callgraph::{
        ContextProvideSite, DYNAMIC_CONTEXT_CHANNEL_SYM, ReactiveModelIndex, ReactiveWrapperKind,
        WrapperCallSite, WrapperMethodOp, WrapperMethodSite,
    };
    use crate::lifecycle::{
        EntryPlan, LifecycleArgSpec, LifecycleComponentSpec, LifecycleHarnessConfig,
        LifecycleHookCall,
    };
    use erek_ir::module::ClassData;
    use std::sync::Arc;

    let mut m = Module::new();
    let d0 = m.sym.intern("Lapp/entry/ets/pages/ProvideConsume;");
    let n0 = m.sym.intern("app/entry/ets/pages/ProvideConsume");
    m.classes.push(ClassData::new(d0, n0));
    let cid = ClassId::new(0);

    let base_view_sym = intern(&mut m, "BaseView");
    let cell_box_sym = intern(&mut m, "CellBox");
    let add_prov_sym = intern(&mut m, "addProvidedVar");
    let init_cons_sym = intern(&mut m, "initializeConsume");
    let get_sym = intern(&mut m, "get");
    let clean_prop_sym = intern(&mut m, "__clean");
    let dyn_prop_sym = intern(&mut m, "__dyn");
    let init_render_sym = intern(&mut m, "initialRender");
    let clean_alias_sym = intern(&mut m, "cleanAlias");
    let dyn_only_alias_sym = intern(&mut m, "dynOnlyAlias");

    let (prov_ctor, p_cb, p_cp) = add_record_fn(&mut m, cid, "ProviderView", 2);
    m.func_mut(prov_ctor).unwrap().kind = erek_ir::FunctionKind::Constructor;
    let p_self = emit(&mut m, p_cb, Op::LoadFunction);
    let p_super_iid = InstId::new(m.insts.len() as u32);
    let p_this = emit(
        &mut m,
        p_cb,
        Op::Call {
            callee: p_self,
            this: None,
            args: vec![p_cp[3], p_cp[4]],
            kind: CallKind::Super,
        },
    );
    let clean_obj = alloc_object(&mut m, p_cb);
    let dyn_obj = alloc_object(&mut m, p_cb);
    let obs_ctor = emit(
        &mut m,
        p_cb,
        Op::TryGetGlobal {
            name: cell_box_sym,
            default: None,
        },
    );
    let clean_alias_s = load_string(&mut m, p_cb, "cleanAlias");
    let w_clean_iid = InstId::new(m.insts.len() as u32);
    let w_clean = emit(
        &mut m,
        p_cb,
        Op::Call {
            callee: obs_ctor,
            this: None,
            args: vec![clean_obj, p_this, clean_alias_s],
            kind: CallKind::New,
        },
    );
    let add_prov_fn1 = emit(
        &mut m,
        p_cb,
        Op::LoadProp {
            object: p_this,
            name: add_prov_sym,
        },
    );
    let prov1_iid = InstId::new(m.insts.len() as u32);
    let _ = emit(
        &mut m,
        p_cb,
        Op::Call {
            callee: add_prov_fn1,
            this: Some(p_this),
            args: vec![clean_alias_s, w_clean],
            kind: CallKind::Dynamic,
        },
    );

    let dyn_name_s = load_string(&mut m, p_cb, "dynProp");
    let w_dyn_iid = InstId::new(m.insts.len() as u32);
    let w_dyn = emit(
        &mut m,
        p_cb,
        Op::Call {
            callee: obs_ctor,
            this: None,
            args: vec![dyn_obj, p_this, dyn_name_s],
            kind: CallKind::New,
        },
    );
    let dyn_key = emit(
        &mut m,
        p_cb,
        Op::LoadProp {
            object: p_cp[4],
            name: dyn_prop_sym,
        },
    );
    let add_prov_fn2 = emit(
        &mut m,
        p_cb,
        Op::LoadProp {
            object: p_this,
            name: add_prov_sym,
        },
    );
    let prov2_iid = InstId::new(m.insts.len() as u32);
    let _ = emit(
        &mut m,
        p_cb,
        Op::Call {
            callee: add_prov_fn2,
            this: Some(p_this),
            args: vec![dyn_key, w_dyn],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        p_cb,
        Op::Return {
            value: Some(p_this),
        },
    );
    let (prov_ir, pir_b, _) = add_record_fn(&mut m, cid, "provRender", 0);
    emit_void(&mut m, pir_b, Op::Return { value: None });

    let (cons_ctor, c_cb, c_cp) = add_record_fn(&mut m, cid, "ConsumerView", 2);
    m.func_mut(cons_ctor).unwrap().kind = erek_ir::FunctionKind::Constructor;
    let c_self = emit(&mut m, c_cb, Op::LoadFunction);
    let c_super_iid = InstId::new(m.insts.len() as u32);
    let c_this = emit(
        &mut m,
        c_cb,
        Op::Call {
            callee: c_self,
            this: None,
            args: vec![c_cp[3], c_cp[4]],
            kind: CallKind::Super,
        },
    );
    let ic_fn1 = emit(
        &mut m,
        c_cb,
        Op::LoadProp {
            object: c_this,
            name: init_cons_sym,
        },
    );
    let ca_str = load_string(&mut m, c_cb, "cleanAlias");
    let cw_clean_iid = InstId::new(m.insts.len() as u32);
    let cw_clean = emit(
        &mut m,
        c_cb,
        Op::Call {
            callee: ic_fn1,
            this: Some(c_this),
            args: vec![ca_str, ca_str],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        c_cb,
        Op::StoreProp {
            object: c_this,
            name: clean_prop_sym,
            value: cw_clean,
        },
    );

    let ic_fn2 = emit(
        &mut m,
        c_cb,
        Op::LoadProp {
            object: c_this,
            name: init_cons_sym,
        },
    );
    let da_str = load_string(&mut m, c_cb, "dynOnlyAlias");
    let cw_dyn_iid = InstId::new(m.insts.len() as u32);
    let cw_dyn = emit(
        &mut m,
        c_cb,
        Op::Call {
            callee: ic_fn2,
            this: Some(c_this),
            args: vec![da_str, da_str],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        c_cb,
        Op::StoreProp {
            object: c_this,
            name: dyn_prop_sym,
            value: cw_dyn,
        },
    );
    emit_void(
        &mut m,
        c_cb,
        Op::Return {
            value: Some(c_this),
        },
    );

    let (cons_ir, cir_b, cir_p) = add_record_fn(&mut m, cid, "consRender", 0);
    let lw_clean = emit(
        &mut m,
        cir_b,
        Op::LoadProp {
            object: cir_p[2],
            name: clean_prop_sym,
        },
    );
    let get_c_load_iid = InstId::new(m.insts.len() as u32);
    let get_c = emit(
        &mut m,
        cir_b,
        Op::LoadProp {
            object: lw_clean,
            name: get_sym,
        },
    );
    let read_clean_iid = InstId::new(m.insts.len() as u32);
    let read_clean = emit(
        &mut m,
        cir_b,
        Op::Call {
            callee: get_c,
            this: Some(lw_clean),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    let lw_dyn = emit(
        &mut m,
        cir_b,
        Op::LoadProp {
            object: cir_p[2],
            name: dyn_prop_sym,
        },
    );
    let get_d_load_iid = InstId::new(m.insts.len() as u32);
    let get_d = emit(
        &mut m,
        cir_b,
        Op::LoadProp {
            object: lw_dyn,
            name: get_sym,
        },
    );
    let read_dyn_iid = InstId::new(m.insts.len() as u32);
    let read_dyn = emit(
        &mut m,
        cir_b,
        Op::Call {
            callee: get_d,
            this: Some(lw_dyn),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    let cir_ret = emit_void(&mut m, cir_b, Op::Return { value: None });

    let (main_fid, main_b, _) = add_record_fn(&mut m, cid, "func_main_0", 0);
    let vp_h = emit(
        &mut m,
        main_b,
        Op::TryGetGlobal {
            name: base_view_sym,
            default: None,
        },
    );
    let c_ir = m.consts.intern(Const::String(init_render_sym));
    let c_one = m.consts.intern(Const::number(1.0));
    let mut cls_sites = Vec::new();
    for (ctor, ir_fn) in [(prov_ctor, prov_ir), (cons_ctor, cons_ir)] {
        let c_m = m.consts.intern(Const::method_ref(ir_fn));
        let mem = m.consts.push_array(vec![c_ir, c_m, c_one]);
        let csite = InstId::new(m.insts.len() as u32);
        let _ = emit(
            &mut m,
            main_b,
            Op::DefineClass(Box::new(erek_ir::DefineClassData {
                ctor,
                heritage: Some(vp_h),
                members: mem,
                member_attrs: Vec::new(),
                count: 1,
            })),
        );
        cls_sites.push(csite);
    }
    emit_void(&mut m, main_b, Op::Return { value: None });

    let mut aug = m;
    let harness_fid = EntryPlan {
        config: LifecycleHarnessConfig::default(),
        init_funcs: vec![main_fid],
        shared_preamble: Vec::new(),
        pre_intern_syms: Vec::new(),
        components: vec![
            LifecycleComponentSpec {
                class_id: cid,
                ctor: prov_ctor,
                ctor_args: vec![
                    LifecycleArgSpec::Undefined,
                    LifecycleArgSpec::FreshEmptyObject,
                ],
                context_prop: None,
                creation_calls: vec![LifecycleHookCall {
                    func: prov_ir,
                    args: Vec::new(),
                }],
                steady_calls: Vec::new(),
                teardown_calls: Vec::new(),
            },
            LifecycleComponentSpec {
                class_id: cid,
                ctor: cons_ctor,
                ctor_args: vec![
                    LifecycleArgSpec::Undefined,
                    LifecycleArgSpec::FreshEmptyObject,
                ],
                context_prop: None,
                creation_calls: vec![LifecycleHookCall {
                    func: cons_ir,
                    args: Vec::new(),
                }],
                steady_calls: Vec::new(),
                teardown_calls: Vec::new(),
            },
        ],
        has_classes: true,
    }
    .append(&mut aug)
    .func
    .expect("harness");
    let links = ModuleLinkTable::build_with_harness(&aug, Some(harness_fid));
    let mut reactive = ReactiveModelIndex::from_es_accessors(&aug);
    for csite in cls_sites {
        reactive.reactive_view_classes.insert(csite);
    }
    let _ = (p_super_iid, c_super_iid);
    reactive.wrapper_calls.insert(
        w_clean_iid,
        WrapperCallSite {
            func: prov_ctor,
            kind: ReactiveWrapperKind::ObservedLocal,
            init_arg: Some(clean_obj),
            channel_domain: None,
            channel_key_val: None,
            channel_key: None,
            channel_two_way: false,
        },
    );
    reactive.wrapper_calls.insert(
        w_dyn_iid,
        WrapperCallSite {
            func: prov_ctor,
            kind: ReactiveWrapperKind::ObservedLocal,
            init_arg: Some(dyn_obj),
            channel_domain: None,
            channel_key_val: None,
            channel_key: None,
            channel_two_way: false,
        },
    );
    reactive.provide_calls_by_inst.insert(
        prov1_iid,
        ContextProvideSite {
            call_inst: prov1_iid,
            func: prov_ctor,
            alias: clean_alias_sym,
            value: w_clean,
        },
    );
    reactive.provide_calls_by_inst.insert(
        prov2_iid,
        ContextProvideSite {
            call_inst: prov2_iid,
            func: prov_ctor,
            alias: DYNAMIC_CONTEXT_CHANNEL_SYM,
            value: w_dyn,
        },
    );
    reactive.wrapper_calls.insert(
        cw_clean_iid,
        WrapperCallSite {
            func: cons_ctor,
            kind: ReactiveWrapperKind::ContextConsume {
                alias: clean_alias_sym,
            },
            init_arg: None,
            channel_domain: None,
            channel_key_val: None,
            channel_key: None,
            channel_two_way: false,
        },
    );
    reactive.wrapper_calls.insert(
        cw_dyn_iid,
        WrapperCallSite {
            func: cons_ctor,
            kind: ReactiveWrapperKind::ContextConsume {
                alias: dyn_only_alias_sym,
            },
            init_arg: None,
            channel_domain: None,
            channel_key_val: None,
            channel_key: None,
            channel_two_way: false,
        },
    );
    reactive.wrapper_method_calls.insert(
        read_clean_iid,
        WrapperMethodSite {
            func: cons_ir,
            load_inst: get_c_load_iid,
            recv: lw_clean,
            op: WrapperMethodOp::Get,
        },
    );
    reactive.wrapper_method_calls.insert(
        read_dyn_iid,
        WrapperMethodSite {
            func: cons_ir,
            load_inst: get_d_load_iid,
            recv: lw_dyn,
            op: WrapperMethodOp::Get,
        },
    );
    reactive.rebuild_derived_tables();

    let base = CallGraph::build_with_reactive(&aug, &links, &reactive);
    let (_, tables, stats) = analyze_with_links_and_roots(
        &aug,
        &links,
        &base,
        &PtaConfig {
            harness_func: Some(harness_fid),
            reactive_model: Some(Arc::new(reactive)),
            ..PtaConfig::default()
        },
        None,
    )
    .into_parts();
    let oracle = Rung2AliasOracle::new(&aug, tables, stats);

    let clean_sites = oracle.query(clean_obj, cir_ret).sites;
    let dyn_sites = oracle.query(dyn_obj, cir_ret).sites;
    let mut expected_both = clean_sites.clone();
    expected_both.union_with(&dyn_sites);

    let q_clean = oracle.query(read_clean, cir_ret);
    assert!(
        !q_clean.has_unknown,
        "concrete dynamic addProvidedVar must not poison @Consume(\"cleanAlias\") with Obj::Unknown: {q_clean:?}"
    );
    assert_eq!(q_clean.sites, expected_both);

    let q_dyn = oracle.query(read_dyn, cir_ret);
    assert!(!q_dyn.has_unknown, "{q_dyn:?}");
    assert_eq!(q_dyn.sites, dyn_sites);
}

#[test]
fn whole_module_harness_pta_wires_lifecycle_and_new_matching_session_promotion() {
    use crate::callgraph::ReactiveModelIndex;
    use crate::lifecycle::{
        EntryPlan, LifecycleComponentSpec, LifecycleHarnessConfig, LifecycleHookCall,
        SharedPreambleInit,
    };
    use erek_ir::module::ClassData;
    use std::sync::Arc;

    let mut m = Module::new();
    let d0 = m.sym.intern("Lapp/entry/ets/stage/EntryStage;");
    let n0 = m.sym.intern("app/entry/ets/stage/EntryStage");
    m.classes.push(ClassData::new(d0, n0));
    let cid = ClassId::new(0);

    let base_stage_sym = intern(&mut m, "BaseStage");
    let on_fg_sym = intern(&mut m, "onForeground");
    let on_bg_sym = intern(&mut m, "onBackground");
    let state_sym = intern(&mut m, "statePayload");

    let (ctor, cb, cp) = add_record_fn(&mut m, cid, "EntryStage", 0);
    m.func_mut(ctor).unwrap().kind = erek_ir::FunctionKind::Constructor;
    let fn_self = emit(&mut m, cb, Op::LoadFunction);
    let super_iid = InstId::new(m.insts.len() as u32);
    let this_after_super = emit(
        &mut m,
        cb,
        Op::Call {
            callee: fn_self,
            this: None,
            args: Vec::new(),
            kind: CallKind::Super,
        },
    );
    let _ = cp;
    emit_void(
        &mut m,
        cb,
        Op::Return {
            value: Some(this_after_super),
        },
    );

    let (on_fg, fg_b, fg_p) = add_record_fn(&mut m, cid, "onForeground", 0);
    let fresh_payload = alloc_object(&mut m, fg_b);
    emit_void(
        &mut m,
        fg_b,
        Op::StoreProp {
            object: fg_p[2],
            name: state_sym,
            value: fresh_payload,
        },
    );
    emit_void(&mut m, fg_b, Op::Return { value: None });

    let (on_bg, bg_b, bg_p) = add_record_fn(&mut m, cid, "onBackground", 0);
    let loaded_payload = emit(
        &mut m,
        bg_b,
        Op::LoadProp {
            object: bg_p[2],
            name: state_sym,
        },
    );
    let bg_ret = emit_void(&mut m, bg_b, Op::Return { value: None });

    let (main_fid, main_b, _) = add_record_fn(&mut m, cid, "func_main_0", 0);
    let ui_h = emit(
        &mut m,
        main_b,
        Op::TryGetGlobal {
            name: base_stage_sym,
            default: None,
        },
    );
    let c_fg = m.consts.intern(Const::String(on_fg_sym));
    let c_fg_m = m.consts.intern(Const::method_ref(on_fg));
    let c_bg = m.consts.intern(Const::String(on_bg_sym));
    let c_bg_m = m.consts.intern(Const::method_ref(on_bg));
    let c_two = m.consts.intern(Const::number(2.0));
    let mem = m.consts.push_array(vec![c_fg, c_fg_m, c_bg, c_bg_m, c_two]);
    let cls_site = InstId::new(m.insts.len() as u32);
    let _ = emit(
        &mut m,
        main_b,
        Op::DefineClass(Box::new(erek_ir::DefineClassData {
            ctor,
            heritage: Some(ui_h),
            members: mem,
            member_attrs: Vec::new(),
            count: 2,
        })),
    );
    emit_void(&mut m, main_b, Op::Return { value: None });

    let mut aug = m;
    let harness_fid = EntryPlan {
        config: LifecycleHarnessConfig::default(),
        init_funcs: vec![main_fid],
        shared_preamble: vec![
            SharedPreambleInit::GlobalLoad("__test_input__"),
            SharedPreambleInit::EmptyObject,
        ],
        pre_intern_syms: Vec::new(),
        components: vec![LifecycleComponentSpec {
            class_id: cid,
            ctor,
            ctor_args: Vec::new(),
            context_prop: None,
            creation_calls: Vec::new(),
            steady_calls: vec![
                LifecycleHookCall {
                    func: on_fg,
                    args: Vec::new(),
                },
                LifecycleHookCall {
                    func: on_bg,
                    args: Vec::new(),
                },
            ],
            teardown_calls: Vec::new(),
        }],
        has_classes: true,
    }
    .append(&mut aug)
    .func
    .expect("harness");
    let links = ModuleLinkTable::build_with_harness(&aug, Some(harness_fid));
    let mut reactive = ReactiveModelIndex::from_es_accessors(&aug);
    reactive.sdk_lifecycle_classes.insert(cls_site);
    let _ = super_iid;
    let base = CallGraph::build_with_reactive(&aug, &links, &reactive);
    let cfg = PtaConfig {
        harness_func: Some(harness_fid),
        reactive_model: Some(Arc::new(reactive)),
        ..PtaConfig::default()
    };

    let whole_out = analyze_with_links_and_roots(&aug, &links, &base, &cfg, None);
    let mut session = PtaSession::new(&aug, &links, &base, &cfg);
    session.expand_roots(Some(&[on_bg]));
    session.expand_roots(None);
    let promoted_out = session.finish();

    assert_eq!(whole_out.graph(), promoted_out.graph());

    let (_, w_tables, w_stats) = whole_out.into_parts();
    let w_oracle = Rung2AliasOracle::new(&aug, w_tables, w_stats);
    let (_, p_tables, p_stats) = promoted_out.into_parts();
    let p_oracle = Rung2AliasOracle::new(&aug, p_tables, p_stats);

    let w_ans = w_oracle.query(loaded_payload, bg_ret);
    let p_ans = p_oracle.query(loaded_payload, bg_ret);
    assert!(!w_ans.has_unknown, "{w_ans:?}");
    assert_eq!(w_ans, p_ans);
    assert_eq!(w_ans.sites, w_oracle.query(fresh_payload, bg_ret).sites);
}

#[test]
fn multi_record_esm_app_harness_seals_internal_exports_while_dynamic_import_escapes() {
    use crate::callgraph::{ClosedDispatchIndex, ReactiveModelIndex};
    use crate::lifecycle::{
        EntryPlan, LifecycleArgSpec, LifecycleComponentSpec, LifecycleHarnessConfig,
        LifecycleHookCall,
    };
    use crate::module_link::ModuleSlotRef;
    use erek_ir::ModuleVarKind;
    use erek_ir::module::{ClassData, EsModule, ExportDecl, ImportDecl, ModuleRequest};
    use std::sync::Arc;

    let mut m = Module::new();
    for path in [
        "app/entry/ets/pages/Index",
        "app/entry/ets/pages/InternalSvc",
        "app/entry/ets/pages/LazyPlugin",
    ] {
        let d = m.sym.intern(&format!("L{path};"));
        let n = m.sym.intern(path);
        m.classes.push(ClassData::new(d, n));
    }
    let cid_index = ClassId::new(0);
    let cid_internal = ClassId::new(1);
    let cid_lazy = ClassId::new(2);

    let base_view_sym = intern(&mut m, "BaseView");
    let init_render_sym = intern(&mut m, "initialRender");
    let compute_sym = intern(&mut m, "compute");
    let run_sym = intern(&mut m, "run");
    let internal_svc_sym = intern(&mut m, "InternalSvc");
    let lazy_plugin_sym = intern(&mut m, "LazyPlugin");
    let rel_internal_sym = intern(&mut m, "./InternalSvc");

    let rel_lazy_sym = intern(&mut m, "./LazyPlugin");

    set_class_es_module(
        &mut m,
        ClassId::new(0),
        EsModule {
            imports: vec![
                ImportDecl::Regular {
                    local_name: internal_svc_sym,
                    import_name: internal_svc_sym,
                    module_request: rel_internal_sym,
                },
                ImportDecl::Regular {
                    local_name: lazy_plugin_sym,
                    import_name: lazy_plugin_sym,
                    module_request: rel_lazy_sym,
                },
            ],
            exports: Vec::new(),
            module_requests: vec![
                ModuleRequest {
                    specifier: rel_internal_sym,
                    lazy: false,
                },
                ModuleRequest {
                    specifier: rel_lazy_sym,
                    lazy: false,
                },
            ],
        },
    );
    set_class_es_module(
        &mut m,
        ClassId::new(1),
        EsModule {
            imports: Vec::new(),
            exports: vec![ExportDecl::Local {
                local_name: internal_svc_sym,
                export_name: internal_svc_sym,
            }],
            module_requests: Vec::new(),
        },
    );
    set_class_es_module(
        &mut m,
        ClassId::new(2),
        EsModule {
            imports: Vec::new(),
            exports: vec![ExportDecl::Local {
                local_name: lazy_plugin_sym,
                export_name: lazy_plugin_sym,
            }],
            module_requests: Vec::new(),
        },
    );

    let (svc_ctor, sc_b, sc_p) = add_record_fn(&mut m, cid_internal, "InternalSvc", 0);
    m.func_mut(svc_ctor).unwrap().kind = erek_ir::FunctionKind::Constructor;
    emit_void(
        &mut m,
        sc_b,
        Op::Return {
            value: Some(sc_p[2]),
        },
    );
    let (svc_compute, sm_b, sm_p) = add_record_fn(&mut m, cid_internal, "compute", 0);
    let svc_compute_ret = emit_void(
        &mut m,
        sm_b,
        Op::Return {
            value: Some(sm_p[2]),
        },
    );
    let (_, s_main_b, _) = add_record_fn(&mut m, cid_internal, "func_main_0", 0);
    let c_comp = m.consts.intern(Const::String(compute_sym));
    let c_comp_m = m.consts.intern(Const::method_ref(svc_compute));
    let c_one = m.consts.intern(Const::number(1.0));
    let s_mem = m.consts.push_array(vec![c_comp, c_comp_m, c_one]);
    let svc_cls = emit(
        &mut m,
        s_main_b,
        Op::DefineClass(Box::new(erek_ir::DefineClassData {
            ctor: svc_ctor,
            heritage: None,
            members: s_mem,
            member_attrs: Vec::new(),
            count: 1,
        })),
    );
    emit_void(
        &mut m,
        s_main_b,
        Op::StoreModuleVar {
            index: 0,
            value: svc_cls,
        },
    );
    emit_void(&mut m, s_main_b, Op::Return { value: None });

    let (lazy_ctor, lc_b, lc_p) = add_record_fn(&mut m, cid_lazy, "LazyPlugin", 0);
    m.func_mut(lazy_ctor).unwrap().kind = erek_ir::FunctionKind::Constructor;
    emit_void(
        &mut m,
        lc_b,
        Op::Return {
            value: Some(lc_p[2]),
        },
    );
    let (lazy_run, lm_b, lm_p) = add_record_fn(&mut m, cid_lazy, "run", 0);
    let lazy_run_ret = emit_void(
        &mut m,
        lm_b,
        Op::Return {
            value: Some(lm_p[2]),
        },
    );
    let (_, l_main_b, _) = add_record_fn(&mut m, cid_lazy, "func_main_0", 0);
    let c_run = m.consts.intern(Const::String(run_sym));
    let c_run_m = m.consts.intern(Const::method_ref(lazy_run));
    let l_mem = m.consts.push_array(vec![c_run, c_run_m, c_one]);
    let lazy_cls = emit(
        &mut m,
        l_main_b,
        Op::DefineClass(Box::new(erek_ir::DefineClassData {
            ctor: lazy_ctor,
            heritage: None,
            members: l_mem,
            member_attrs: Vec::new(),
            count: 1,
        })),
    );
    emit_void(
        &mut m,
        l_main_b,
        Op::StoreModuleVar {
            index: 0,
            value: lazy_cls,
        },
    );
    emit_void(&mut m, l_main_b, Op::Return { value: None });

    let (idx_ctor, ic_b, ic_p) = add_record_fn(&mut m, cid_index, "IndexPage", 2);
    m.func_mut(idx_ctor).unwrap().kind = erek_ir::FunctionKind::Constructor;
    let i_self = emit(&mut m, ic_b, Op::LoadFunction);
    let i_super_iid = InstId::new(m.insts.len() as u32);
    let i_this = emit(
        &mut m,
        ic_b,
        Op::Call {
            callee: i_self,
            this: None,
            args: vec![ic_p[3], ic_p[4]],
            kind: CallKind::Super,
        },
    );
    emit_void(
        &mut m,
        ic_b,
        Op::Return {
            value: Some(i_this),
        },
    );

    let (idx_render, ir_b, _) = add_record_fn(&mut m, cid_index, "initialRender", 0);
    let imp_svc = emit(
        &mut m,
        ir_b,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
    );
    let svc_inst = emit(
        &mut m,
        ir_b,
        Op::Call {
            callee: imp_svc,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );
    let comp_fn_val = emit(
        &mut m,
        ir_b,
        Op::LoadProp {
            object: svc_inst,
            name: compute_sym,
        },
    );
    let svc_call_res = emit(
        &mut m,
        ir_b,
        Op::Call {
            callee: comp_fn_val,
            this: Some(svc_inst),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    let svc_call_iid = match m.value(svc_call_res).unwrap().def {
        ValueDef::Inst(i) => i,
        _ => unreachable!(),
    };
    let lazy_imp = emit(
        &mut m,
        ir_b,
        Op::LoadModuleVar {
            index: 1,
            kind: ModuleVarKind::External,
        },
    );
    let lazy_inst = emit(
        &mut m,
        ir_b,
        Op::Call {
            callee: lazy_imp,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );
    let run_fn_val = emit(
        &mut m,
        ir_b,
        Op::LoadProp {
            object: lazy_inst,
            name: run_sym,
        },
    );
    let lazy_call_res = emit(
        &mut m,
        ir_b,
        Op::Call {
            callee: run_fn_val,
            this: Some(lazy_inst),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    let lazy_call_iid = match m.value(lazy_call_res).unwrap().def {
        ValueDef::Inst(i) => i,
        _ => unreachable!(),
    };
    let lazy_spec = load_string(&mut m, ir_b, "./LazyPlugin");
    let _ = emit(
        &mut m,
        ir_b,
        Op::DynamicImport {
            specifier: lazy_spec,
        },
    );
    emit_void(&mut m, ir_b, Op::Return { value: None });

    let (_, i_main_b, _) = add_record_fn(&mut m, cid_index, "func_main_0", 0);
    let vp_h = emit(
        &mut m,
        i_main_b,
        Op::TryGetGlobal {
            name: base_view_sym,
            default: None,
        },
    );
    let c_ir = m.consts.intern(Const::String(init_render_sym));
    let c_ir_m = m.consts.intern(Const::method_ref(idx_render));
    let i_mem = m.consts.push_array(vec![c_ir, c_ir_m, c_one]);
    let idx_cls_site = InstId::new(m.insts.len() as u32);
    let _ = emit(
        &mut m,
        i_main_b,
        Op::DefineClass(Box::new(erek_ir::DefineClassData {
            ctor: idx_ctor,
            heritage: Some(vp_h),
            members: i_mem,
            member_attrs: Vec::new(),
            count: 1,
        })),
    );
    emit_void(&mut m, i_main_b, Op::Return { value: None });

    let pre_links = ModuleLinkTable::build(&m);
    let init_funcs = pre_links.init_order().to_vec();
    let mut aug = m;
    let harness_fid = EntryPlan {
        config: LifecycleHarnessConfig::default(),
        init_funcs,
        shared_preamble: Vec::new(),
        pre_intern_syms: Vec::new(),
        components: vec![LifecycleComponentSpec {
            class_id: cid_index,
            ctor: idx_ctor,
            ctor_args: vec![
                LifecycleArgSpec::Undefined,
                LifecycleArgSpec::FreshEmptyObject,
            ],
            context_prop: None,
            creation_calls: vec![LifecycleHookCall {
                func: idx_render,
                args: Vec::new(),
            }],
            steady_calls: Vec::new(),
            teardown_calls: Vec::new(),
        }],
        has_classes: true,
    }
    .append(&mut aug)
    .func
    .expect("harness");
    let links = ModuleLinkTable::build_with_harness(&aug, Some(harness_fid));
    assert!(!links.is_module_slot_dynamically_imported(ModuleSlotRef {
        class_id: cid_internal,
        slot: 0,
    }));
    assert!(links.is_module_slot_dynamically_imported(ModuleSlotRef {
        class_id: cid_lazy,
        slot: 0,
    }));

    let mut reactive = ReactiveModelIndex::from_es_accessors(&aug);
    reactive.reactive_view_classes.insert(idx_cls_site);
    let _ = i_super_iid;
    let base = CallGraph::build_with_reactive(&aug, &links, &reactive);
    let reactive_arc = Arc::new(reactive);
    let out = analyze_with_links_and_roots(
        &aug,
        &links,
        &base,
        &PtaConfig {
            harness_func: Some(harness_fid),
            reactive_model: Some(Arc::clone(&reactive_arc)),
            ..PtaConfig::default()
        },
        None,
    );
    let (graph, tables, stats) = out.into_parts();
    let oracle = Rung2AliasOracle::new(&aug, tables, stats);
    let closed = ClosedDispatchIndex::build_default_with_reactive(
        &aug,
        &links,
        &reactive_arc,
        &base,
        &oracle,
        Some(harness_fid),
    );

    let svc_this_ans = oracle.query(sm_p[2], svc_compute_ret);
    assert!(
        !svc_this_ans.has_unknown,
        "internal multi-record StoreModuleVar export must not poison `this` with Obj::Unknown: {svc_this_ans:?}"
    );
    assert_eq!(
        svc_this_ans.sites,
        oracle.query(svc_inst, svc_compute_ret).sites
    );
    let edge = graph.edge_at(svc_call_iid).expect("svc.compute() edge");
    assert!(edge.resolution_complete, "{edge:?}");
    assert!(closed.is_call_closed(svc_call_iid));
    assert_eq!(
        closed.resolved_callees(svc_call_iid),
        Some([svc_compute].as_slice())
    );

    let lazy_this_ans = oracle.query(lm_p[2], lazy_run_ret);
    assert!(
        lazy_this_ans.has_unknown,
        "Op::DynamicImport target export must remain externally invocable: {lazy_this_ans:?}"
    );
    assert!(!closed.is_call_closed(lazy_call_iid));
}

#[test]
fn store_own_prop_skips_setter_and_late_setter_attachment_rearms_store() {
    let mut m = mk_module();
    let prop_stored = intern(&mut m, "stored");
    let (setter_a, sa_params) = add_static_func(&mut m, "setter_a", 1);
    {
        let b = entry_of(&m, setter_a);
        emit_void(
            &mut m,
            b,
            Op::StoreProp {
                object: sa_params[2],
                name: prop_stored,
                value: sa_params[3],
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }
    let (setter_b, sb_params) = add_static_func(&mut m, "setter_b", 1);
    {
        let b = entry_of(&m, setter_b);
        emit_void(
            &mut m,
            b,
            Op::StoreProp {
                object: sb_params[2],
                name: prop_stored,
                value: sb_params[3],
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }

    let main = add_func_named(&mut m, "func_main_0");
    let b = entry_of(&m, main);
    let prop_x = intern(&mut m, "x");
    let key_x = load_string(&mut m, b, "x");
    let undef_cid = m.consts.intern(Const::Undefined);
    let undef = emit(&mut m, b, Op::LoadConst(undef_cid));

    // 1. `obj_late.x = val_late` (`StoreProp`) scanned BEFORE `DefineGetterSetterByValue`
    //    must re-arm when `setter_a` is attached later!
    let obj_late = alloc_object(&mut m, b);
    let val_late = alloc_object(&mut m, b);
    emit_void(
        &mut m,
        b,
        Op::StoreProp {
            object: obj_late,
            name: prop_x,
            value: val_late,
        },
    );
    let sa_fn = load_method_ref(&mut m, b, setter_a);
    let _ = emit(
        &mut m,
        b,
        Op::DefineGetterSetterByValue {
            obj: obj_late,
            key: key_x,
            getter: undef,
            setter: sa_fn,
            set_name: undef,
        },
    );

    // 2. `StoreOwnPropName` on `obj_own` with `setter_b` already attached MUST NOT invoke `setter_b`!
    let obj_own = alloc_object(&mut m, b);
    let val_own = alloc_object(&mut m, b);
    let sb_fn = load_method_ref(&mut m, b, setter_b);
    let _ = emit(
        &mut m,
        b,
        Op::DefineGetterSetterByValue {
            obj: obj_own,
            key: key_x,
            getter: undef,
            setter: sb_fn,
            set_name: undef,
        },
    );
    emit_void(
        &mut m,
        b,
        Op::StoreOwnPropName {
            object: obj_own,
            name: prop_x,
            value: val_own,
            kind: erek_ir::OwnStoreKind::OwnProp,
        },
    );
    let read_late = emit(
        &mut m,
        b,
        Op::LoadProp {
            object: obj_late,
            name: prop_stored,
        },
    );
    let read_own = emit(
        &mut m,
        b,
        Op::LoadProp {
            object: obj_own,
            name: prop_stored,
        },
    );
    let ret_main = emit_void(&mut m, b, Op::Return { value: None });

    let (_, tables, stats) = analyze(&m, &CallGraph::build(&m), &PtaConfig::default()).into_parts();
    let oracle = Rung2AliasOracle::new(&m, tables, stats);

    let ans_a = oracle.query(read_late, ret_main);
    assert!(
        ans_a.is_single_precise(),
        "late-attached setter_a must receive val_late: {ans_a:?}"
    );
    assert_eq!(ans_a.sites, oracle.query(val_late, ret_main).sites);

    let ans_b = oracle.query(read_own, ret_main);
    assert!(
        ans_b.sites.is_empty(),
        "StoreOwnPropName must not invoke setter_b: {ans_b:?}"
    );
}

#[test]
fn multi_hop_heritage_and_unknown_receiver_store_escape_stay_sound() {
    let mut m = mk_module();
    let app_ns_sym = intern(&mut m, "AppNS");
    let local_base_sym = intern(&mut m, "LocalBase");
    let cb_sym = intern(&mut m, "cb");
    let box_sym = intern(&mut m, "box");

    // Internal `LocalBase` constructor & `Sub extends globalThis.AppNS.LocalBase`.
    let (base_ctor, bc_params) = add_static_func(&mut m, "LocalBase", 0);
    m.func_mut(base_ctor).unwrap().kind = erek_ir::FunctionKind::Constructor;
    {
        let b = entry_of(&m, base_ctor);
        emit_void(
            &mut m,
            b,
            Op::Return {
                value: Some(bc_params[2]),
            },
        );
    }
    let (sub_ctor, sc_params) = add_static_func(&mut m, "Sub", 0);
    m.func_mut(sub_ctor).unwrap().kind = erek_ir::FunctionKind::Constructor;
    let super_call_iid = {
        let b = entry_of(&m, sub_ctor);
        let self_fn = emit(&mut m, b, Op::LoadFunction);
        let s_res = emit(
            &mut m,
            b,
            Op::Call {
                callee: self_fn,
                this: None,
                args: Vec::new(),
                kind: CallKind::Super,
            },
        );
        let s_iid = match m.value(s_res).unwrap().def {
            ValueDef::Inst(i) => i,
            _ => unreachable!(),
        };
        let _ = sc_params;
        emit_void(&mut m, b, Op::Return { value: Some(s_res) });
        s_iid
    };

    // Escaped closure stored inside `freshBox.cb`, where `freshBox` is stored onto `unknownObj.box`.
    let (leaked_cb, lcb_params) = add_static_func(&mut m, "leaked_cb", 1);
    let leaked_cb_ret = {
        let b = entry_of(&m, leaked_cb);
        emit_void(&mut m, b, Op::Return { value: None })
    };

    let main = add_func_named(&mut m, "func_main_0");
    let unk_param = add_param(&mut m, main, 0);
    let b = entry_of(&m, main);
    let glob = emit(&mut m, b, Op::LoadGlobalObject);
    let ns_obj = alloc_object(&mut m, b);
    let c_zero = m.consts.intern(Const::Int32(0));
    let empty_mem = m.consts.push_array(vec![c_zero]);
    let base_cls = emit(
        &mut m,
        b,
        Op::DefineClass(Box::new(erek_ir::DefineClassData {
            ctor: base_ctor,
            heritage: None,
            members: empty_mem,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    emit_void(
        &mut m,
        b,
        Op::StoreProp {
            object: ns_obj,
            name: local_base_sym,
            value: base_cls,
        },
    );
    emit_void(
        &mut m,
        b,
        Op::StoreProp {
            object: glob,
            name: app_ns_sym,
            value: ns_obj,
        },
    );
    let loaded_ns = emit(
        &mut m,
        b,
        Op::LoadProp {
            object: glob,
            name: app_ns_sym,
        },
    );
    let loaded_base = emit(
        &mut m,
        b,
        Op::LoadProp {
            object: loaded_ns,
            name: local_base_sym,
        },
    );
    let sub_cls = emit(
        &mut m,
        b,
        Op::DefineClass(Box::new(erek_ir::DefineClassData {
            ctor: sub_ctor,
            heritage: Some(loaded_base),
            members: empty_mem,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    let _ = emit(
        &mut m,
        b,
        Op::Call {
            callee: sub_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );

    let fresh_box = alloc_object(&mut m, b);
    let cb_fn = emit(
        &mut m,
        b,
        Op::DefineFunc {
            env: erek_ir::EnvBase::Current,
            body: leaked_cb,
            length: 1,
            captures: Vec::new(),
        },
    );
    let cb_clos = emit(&mut m, b, Op::AllocClosure { func: cb_fn });
    emit_void(
        &mut m,
        b,
        Op::StoreProp {
            object: fresh_box,
            name: cb_sym,
            value: cb_clos,
        },
    );
    // Call `leaked_cb` once internally with `ns_obj` so `recorded_funcs` contains `leaked_cb`;
    // only transitive escape via `unk_param.box = fresh_box` keeps `lcb_params[3]` unknown!
    let _ = emit(
        &mut m,
        b,
        Op::Call {
            callee: cb_clos,
            this: None,
            args: vec![ns_obj],
            kind: CallKind::Direct,
        },
    );
    emit_void(
        &mut m,
        b,
        Op::StoreProp {
            object: unk_param,
            name: box_sym,
            value: fresh_box,
        },
    );
    let dyn_read = emit(
        &mut m,
        b,
        Op::LoadPropDyn {
            object: fresh_box,
            key: unk_param,
        },
    );
    let main_ret = emit_void(&mut m, b, Op::Return { value: None });

    let (graph, tables, stats) =
        analyze(&m, &CallGraph::build(&m), &PtaConfig::default()).into_parts();
    let oracle = Rung2AliasOracle::new(&m, tables, stats);

    // `Sub`'s `super()` resolves to `base_ctor` (NOT treated as external heritage).
    assert!(
        graph
            .callees_of_call_at(super_call_iid)
            .contains(&base_ctor)
    );
    // `fresh_box` escaped via `unk_param.box = fresh_box`, tainting dynamic reads and `leaked_cb`!
    assert!(oracle.query(dyn_read, main_ret).has_unknown);
    assert!(oracle.query(lcb_params[3], leaked_cb_ret).has_unknown);
}

#[test]
fn namespace_reexport_and_sliced_non_call_hop_cut_replay_in_pta_session() {
    use erek_ir::ModuleVarKind;
    use erek_ir::module::{ClassData, EsModule, ExportDecl, ImportDecl, ModuleRequest};

    let mut m = Module::new();
    let d_leaf = m.sym.intern("Lapp/entry/ets/Leaf;");
    let n_leaf = m.sym.intern("app/entry/ets/Leaf");
    let d_mid = m.sym.intern("Lapp/entry/ets/Mid;");
    let n_mid = m.sym.intern("app/entry/ets/Mid");
    let d_top = m.sym.intern("Lapp/entry/ets/Top;");
    let n_top = m.sym.intern("app/entry/ets/Top");

    let sym_make = m.sym.intern("make");
    let sym_leaf_ns = m.sym.intern("leafNs");
    let sym_star = m.sym.intern("*");
    let req_leaf = m.sym.intern("./Leaf");
    let req_mid = m.sym.intern("./Mid");

    m.classes.push(ClassData::new(d_leaf, n_leaf));
    m.classes.push(ClassData::new(d_mid, n_mid));
    m.classes.push(ClassData::new(d_top, n_top));
    let cid_leaf = ClassId::new(0);
    let cid_mid = ClassId::new(1);
    let cid_top = ClassId::new(2);
    set_class_es_module(
        &mut m,
        cid_leaf,
        EsModule {
            imports: Vec::new(),
            exports: vec![ExportDecl::Local {
                export_name: sym_make,
                local_name: sym_make,
            }],
            module_requests: Vec::new(),
        },
    );
    set_class_es_module(
        &mut m,
        cid_mid,
        EsModule {
            imports: Vec::new(),
            exports: vec![ExportDecl::Indirect {
                export_name: sym_leaf_ns,
                import_name: sym_star,
                module_request: req_leaf,
            }],
            module_requests: vec![ModuleRequest {
                specifier: req_leaf,
                lazy: false,
            }],
        },
    );
    set_class_es_module(
        &mut m,
        cid_top,
        EsModule {
            imports: vec![ImportDecl::Regular {
                local_name: sym_leaf_ns,
                import_name: sym_leaf_ns,
                module_request: req_mid,
            }],
            exports: Vec::new(),
            module_requests: vec![ModuleRequest {
                specifier: req_mid,
                lazy: false,
            }],
        },
    );

    let (make_fn, mk_b, _) = add_record_fn(&mut m, cid_leaf, "make", 0);
    let leaf_alloc = alloc_object(&mut m, mk_b);
    emit_void(
        &mut m,
        mk_b,
        Op::Return {
            value: Some(leaf_alloc),
        },
    );
    let (_, leaf_main_b, _) = add_record_fn(&mut m, cid_leaf, "func_main_0", 0);
    let mk_def = emit(
        &mut m,
        leaf_main_b,
        Op::DefineFunc {
            env: erek_ir::EnvBase::Current,
            body: make_fn,
            length: 0,
            captures: Vec::new(),
        },
    );
    emit_void(
        &mut m,
        leaf_main_b,
        Op::StoreModuleVar {
            index: 0,
            value: mk_def,
        },
    );
    emit_void(&mut m, leaf_main_b, Op::Return { value: None });

    let (top_main, top_b, _) = add_record_fn(&mut m, cid_top, "func_main_0", 0);
    let ns_val = emit(
        &mut m,
        top_b,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
    );
    let fn_prop = emit(
        &mut m,
        top_b,
        Op::LoadProp {
            object: ns_val,
            name: sym_make,
        },
    );
    let call_res = emit(
        &mut m,
        top_b,
        Op::Call {
            callee: fn_prop,
            this: Some(ns_val),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    let top_ret = emit_void(&mut m, top_b, Op::Return { value: None });

    let links = ModuleLinkTable::build(&m);
    let base = CallGraph::build_with_links(&m, &links);
    let mut session = PtaSession::new(&m, &links, &base, &PtaConfig::default());
    session.expand_roots(Some(&[top_main]));
    session.expand_roots(None);
    let (_, tables, stats) = session.finish().into_parts();
    let oracle = Rung2AliasOracle::new(&m, tables, stats);

    let ans = oracle.query(call_res, top_ret);
    assert!(
        ans.is_single_precise(),
        "`import {{ leafNs }}` (`export * as leafNs`) must resolve `leafNs.make()` without Unknown: {ans:?}"
    );
    assert_eq!(ans.sites, oracle.query(leaf_alloc, top_ret).sites);
}
