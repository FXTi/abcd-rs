//! Constructor dominance numeric `this.start` dynamic-key classification under OHOS harness.

use super::viewpu_declare_watch::*;
use super::*;

#[test]
fn dyn_key_ctor_dominance_allows_date_now_adapter_and_diamond_across_25_sites_and_rejects_pre_read_or_delete()
 {
    #[derive(Clone, Copy)]
    enum Case {
        ValidDiamondAnd25Sites,
        HelperReadsStartBeforeInit,
        DeleteStartExists,
        OnlyOneBranchInits,
    }

    let run_case = |case: Case| -> FieldKey {
        let mut m = Module::new();
        let d_rec = m.sym.intern("Ldyn_dom;");
        let cid = ClassId::new(0);
        m.classes.push(ClassData::new(d_rec, d_rec));

        let s_start = m.sym.intern("start");
        let s_req_time = m.sym.intern("requestTime");
        let s_adapter = m.sym.intern("adapter");
        let s_ds_ref = m.sym.intern("ds");
        let s_date = m.sym.intern("Date");
        let s_now = m.sym.intern("now");
        let s_dev = m.sym.intern("DeviceInfo");
        let s_is_phone = m.sym.intern("isPhone");
        let s_max_cnt = m.sym.intern("maxCount");
        let c0 = m.consts.push(Const::Int32(0));
        let c10 = m.consts.push(Const::Int32(10));
        let c20 = m.consts.push(Const::Int32(20));
        let c_start_str = m.consts.push(Const::String(s_start));
        let empty_members = m.consts.push_array(vec![c0]);

        // `Adapter(ds)` constructor: stores `this.ds = ds`, and in `HelperReadsStartBeforeInit`
        // also reads `ds.start` while `ds.start` is still `undefined`!
        let (adp_ctor, b_adp) = add_fn_in(
            &mut m,
            cid,
            "AlbumSetDataAdapter",
            FunctionKind::Constructor,
            4,
        );
        let p_adp_this = m.functions[adp_ctor.index()].params[2];
        let p_adp_ds = m.functions[adp_ctor.index()].params[3];
        let _ = push_op(
            &mut m,
            b_adp,
            Op::StoreProp {
                object: p_adp_this,
                name: s_ds_ref,
                value: p_adp_ds,
            },
            false,
        );
        if matches!(case, Case::HelperReadsStartBeforeInit) {
            let _ = push_op(
                &mut m,
                b_adp,
                Op::LoadProp {
                    object: p_adp_ds,
                    name: s_start,
                },
                true,
            );
        }
        let _ = push_op(&mut m, b_adp, Op::Return { value: None }, false);

        // `AlbumSetDataSource` constructor:
        // `b_entry`: `this.requestTime = Date.now(); this.adapter = new AlbumSetDataAdapter(this); if (DeviceInfo.isPhone()) ...`
        // `b_then` / `b_else`: set `this.maxCount = 10 / 20`
        // `b_merge` (dominates `Return`): `this.start = 0; return;`
        let (ds_ctor, b_entry) = add_fn_in(
            &mut m,
            cid,
            "AlbumSetDataSource",
            FunctionKind::Constructor,
            3,
        );
        let b_then = BlockId::new(m.blocks.len() as u32);
        m.blocks.push(Block::default());
        m.functions[ds_ctor.index()].blocks.push(b_then);
        let b_else = BlockId::new(m.blocks.len() as u32);
        m.blocks.push(Block::default());
        m.functions[ds_ctor.index()].blocks.push(b_else);
        let b_merge = BlockId::new(m.blocks.len() as u32);
        m.blocks.push(Block::default());
        m.functions[ds_ctor.index()].blocks.push(b_merge);

        let p_ds_this = m.functions[ds_ctor.index()].params[2];
        let (_, v_date) = push_op(
            &mut m,
            b_entry,
            Op::TryGetGlobal {
                name: s_date,
                default: None,
            },
            true,
        );
        let (_, v_now_fn) = push_op(
            &mut m,
            b_entry,
            Op::LoadProp {
                object: v_date,
                name: s_now,
            },
            true,
        );
        let (_, v_now_val) = push_op(
            &mut m,
            b_entry,
            Op::Call {
                callee: v_now_fn,
                this: Some(v_date),
                args: Vec::new(),
                kind: CallKind::Dynamic,
            },
            true,
        );
        let _ = push_op(
            &mut m,
            b_entry,
            Op::StoreProp {
                object: p_ds_this,
                name: s_req_time,
                value: v_now_val,
            },
            false,
        );

        let (_, v_adp_cls_lex) = push_op(
            &mut m,
            b_entry,
            Op::GetLexVar {
                env: EnvBase::Current,
                level: 0,
                slot: 0,
                kind: LexEnvKind::Plain,
            },
            true,
        );
        let (_, v_adp_inst) = push_op(
            &mut m,
            b_entry,
            Op::Call {
                callee: v_adp_cls_lex,
                this: None,
                args: vec![p_ds_this],
                kind: CallKind::New,
            },
            true,
        );
        let _ = push_op(
            &mut m,
            b_entry,
            Op::StoreProp {
                object: p_ds_this,
                name: s_adapter,
                value: v_adp_inst,
            },
            false,
        );

        let (_, v_dev) = push_op(
            &mut m,
            b_entry,
            Op::TryGetGlobal {
                name: s_dev,
                default: None,
            },
            true,
        );
        let (_, v_isp) = push_op(
            &mut m,
            b_entry,
            Op::LoadProp {
                object: v_dev,
                name: s_is_phone,
            },
            true,
        );
        let (_, v_cond) = push_op(
            &mut m,
            b_entry,
            Op::Call {
                callee: v_isp,
                this: Some(v_dev),
                args: Vec::new(),
                kind: CallKind::Dynamic,
            },
            true,
        );
        let _ = push_op(
            &mut m,
            b_entry,
            Op::CondBranch {
                cond: v_cond,
                true_dest: b_then,
                false_dest: b_else,
            },
            false,
        );
        m.blocks[b_then.index()].preds.push(Edge {
            from: b_entry,
            kind: EdgeKind::Normal,
        });
        m.blocks[b_else.index()].preds.push(Edge {
            from: b_entry,
            kind: EdgeKind::Normal,
        });

        let (_, v10) = push_op(&mut m, b_then, Op::LoadConst(c10), true);
        let _ = push_op(
            &mut m,
            b_then,
            Op::StoreProp {
                object: p_ds_this,
                name: s_max_cnt,
                value: v10,
            },
            false,
        );
        if matches!(case, Case::OnlyOneBranchInits) {
            let (_, v0_t) = push_op(&mut m, b_then, Op::LoadConst(c0), true);
            let _ = push_op(
                &mut m,
                b_then,
                Op::StoreProp {
                    object: p_ds_this,
                    name: s_start,
                    value: v0_t,
                },
                false,
            );
        }
        let _ = push_op(&mut m, b_then, Op::Branch { dest: b_merge }, false);

        let (_, v20) = push_op(&mut m, b_else, Op::LoadConst(c20), true);
        let _ = push_op(
            &mut m,
            b_else,
            Op::StoreProp {
                object: p_ds_this,
                name: s_max_cnt,
                value: v20,
            },
            false,
        );
        let _ = push_op(&mut m, b_else, Op::Branch { dest: b_merge }, false);

        m.blocks[b_merge.index()].preds.push(Edge {
            from: b_then,
            kind: EdgeKind::Normal,
        });
        m.blocks[b_merge.index()].preds.push(Edge {
            from: b_else,
            kind: EdgeKind::Normal,
        });
        if !matches!(case, Case::OnlyOneBranchInits) {
            let (_, v0_m) = push_op(&mut m, b_merge, Op::LoadConst(c0), true);
            let _ = push_op(
                &mut m,
                b_merge,
                Op::StoreProp {
                    object: p_ds_this,
                    name: s_start,
                    value: v0_m,
                },
                false,
            );
        }
        let _ = push_op(&mut m, b_merge, Op::Return { value: None }, false);

        // `readItem(ds)` reads `ds.start` and uses `i = ds.start + 1` (`BinOp::Add`) as a dynamic key.
        let c1 = m.consts.push(Const::Int32(1));
        let (f_reader, b_rd) = add_fn_in(&mut m, cid, "readItem", FunctionKind::Function, 4);
        let p_rd_ds = m.functions[f_reader.index()].params[3];
        let (_, v_rd_start) = push_op(
            &mut m,
            b_rd,
            Op::LoadProp {
                object: p_rd_ds,
                name: s_start,
            },
            true,
        );
        let (_, v_one) = push_op(&mut m, b_rd, Op::LoadConst(c1), true);
        let (_, v_rd_key) = push_op(
            &mut m,
            b_rd,
            Op::BinaryOp {
                op: BinOp::Add,
                lhs: v_rd_start,
                rhs: v_one,
            },
            true,
        );
        let s_taint_dom = m.sym.intern("TAINT_DOM");
        let s_secret_dom = m.sym.intern("secret");
        let s_sink_dom = m.sym.intern("sink_dom");
        let empty_dom = m.consts.push(Const::ObjectLiteral {
            keys: Vec::new(),
            values: Vec::new(),
        });
        let (_, v_box) = push_op(&mut m, b_rd, Op::AllocObject { shape: empty_dom }, true);
        let (_, v_td) = push_op(
            &mut m,
            b_rd,
            Op::TryGetGlobal {
                name: s_taint_dom,
                default: None,
            },
            true,
        );
        let _ = push_op(
            &mut m,
            b_rd,
            Op::StoreProp {
                object: v_box,
                name: s_secret_dom,
                value: v_td,
            },
            false,
        );
        let (_, v_loaded_dyn) = push_op(
            &mut m,
            b_rd,
            Op::LoadPropDyn {
                object: v_box,
                key: v_rd_key,
            },
            true,
        );
        let (_, v_snk_fn) = push_op(
            &mut m,
            b_rd,
            Op::TryGetGlobal {
                name: s_sink_dom,
                default: None,
            },
            true,
        );
        let _ = push_op(
            &mut m,
            b_rd,
            Op::Call {
                callee: v_snk_fn,
                this: None,
                args: vec![v_loaded_dyn],
                kind: CallKind::Direct,
            },
            true,
        );
        let _ = push_op(&mut m, b_rd, Op::Return { value: None }, false);

        // `func_main_0`: allocates 25 `new AlbumSetDataSource()` sites (> old 8 cap, <= 128)
        // and passes all of them to `readItem(ds)`.
        let (_f_main, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
        let _ = push_op(
            &mut m,
            b_main,
            Op::NewLexEnv {
                parent: EnvBase::Current,
                num_vars: 1,
                kind: LexEnvKind::Plain,
            },
            true,
        );
        let (_, v_adp_cls) = push_op(
            &mut m,
            b_main,
            Op::DefineClass(Box::new(DefineClassData {
                ctor: adp_ctor,
                heritage: None,
                members: empty_members,
                member_attrs: Vec::new(),
                count: 0,
            })),
            true,
        );
        let _ = push_op(
            &mut m,
            b_main,
            Op::PutLexVar {
                env: EnvBase::Current,
                level: 0,
                slot: 0,
                value: v_adp_cls,
                kind: LexEnvKind::Plain,
            },
            false,
        );
        let (_, v_ds_cls) = push_op(
            &mut m,
            b_main,
            Op::DefineClass(Box::new(DefineClassData {
                ctor: ds_ctor,
                heritage: None,
                members: empty_members,
                member_attrs: Vec::new(),
                count: 0,
            })),
            true,
        );
        let cm_rd = m.consts.push(Const::method_ref(f_reader));
        let (_, v_rd_fn) = push_op(&mut m, b_main, Op::LoadConst(cm_rd), true);

        for _ in 0..25 {
            let (_, v_inst) = push_op(
                &mut m,
                b_main,
                Op::Call {
                    callee: v_ds_cls,
                    this: None,
                    args: Vec::new(),
                    kind: CallKind::New,
                },
                true,
            );
            let _ = push_op(
                &mut m,
                b_main,
                Op::Call {
                    callee: v_rd_fn,
                    this: None,
                    args: vec![v_inst],
                    kind: CallKind::Direct,
                },
                true,
            );
        }

        if matches!(case, Case::DeleteStartExists) {
            let empty_obj = m.consts.push(Const::ObjectLiteral {
                keys: Vec::new(),
                values: Vec::new(),
            });
            let (_, v_other) = push_op(&mut m, b_main, Op::AllocObject { shape: empty_obj }, true);
            let (_, v_del_k) = push_op(&mut m, b_main, Op::LoadConst(c_start_str), true);
            let _ = push_op(
                &mut m,
                b_main,
                Op::DeleteProp {
                    object: v_other,
                    key: v_del_k,
                },
                true,
            );
        }
        let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

        let (h_fid, b_har) = add_fn_in(
            &mut m,
            cid,
            "__erek_ohos_harness__",
            FunctionKind::Function,
            3,
        );
        m.functions[h_fid.index()].role = erek_ir::FuncRole::SyntheticHarness;
        let cm_main = m.consts.push(Const::method_ref(_f_main));
        let (_, v_main_fn) = push_op(&mut m, b_har, Op::LoadConst(cm_main), true);
        let _ = push_op(
            &mut m,
            b_har,
            Op::Call {
                callee: v_main_fn,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
            true,
        );
        let _ = push_op(&mut m, b_har, Op::Return { value: None }, false);

        let cfg = TaintConfig {
            sources: vec![SourceSpec::GlobalLoad {
                name: "TAINT_DOM".to_owned(),
            }],
            sinks: vec![SinkSpec::Call {
                name: "sink_dom".to_owned(),
            }],
            platform_model: Some(erek_model_ohos::ohos_platform_model()),
            ..erek_taint::TaintConfig::default()
        };
        let rep = erek_taint::run_taint(&m, &cfg);
        if rep.hits.is_empty() {
            FieldKey::AnyIndex
        } else {
            FieldKey::AnyDynamic
        }
    };

    assert_eq!(
        run_case(Case::ValidDiamondAnd25Sites),
        FieldKey::AnyIndex,
        "Date.now() + new Adapter(this) + if/else diamond -> this.start = 0 across 25 sites must classify as AnyIndex"
    );
    assert_eq!(
        run_case(Case::HelperReadsStartBeforeInit),
        FieldKey::AnyDynamic,
        "helper called before this.start = 0 that reads ds.start while undefined must reject as AnyDynamic"
    );
    assert_eq!(
        run_case(Case::DeleteStartExists),
        FieldKey::AnyDynamic,
        "delete obj.start anywhere in module must reject as AnyDynamic"
    );
    assert_eq!(
        run_case(Case::OnlyOneBranchInits),
        FieldKey::AnyDynamic,
        "non-dominating single-branch initialization must reject as AnyDynamic"
    );
}
