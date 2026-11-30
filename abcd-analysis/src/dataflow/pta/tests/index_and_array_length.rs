//! Wave 25 Rung-2 PTA regression tests for:
//! 1. Numeric/induction-variable dynamic-key routing (`FieldKey::AnyIndex` ->
//!    `Read::Index` / `Slot::Index`, placed ahead of `correlated_dyn_load_src`),
//! 2. ECMA-262 §10.4.2.4 exotic `Array` `.length` invariant on `AllocArray`,
//!    `CopyRestArgs`, and `GetUnmappedArgs` (even under `Slot::Dynamic` writes),
//! 3. Numeric getter/setter soundness (`numeric_accessor_props`) under
//!    `Read::Index` and `Slot::Index` dynamic accesses.

use super::*;
use abcd_ir::{BinOp, DefineClassData, Edge, EdgeKind, LitMethodKind, UnOp};

fn inst_of(m: &Module, v: ValueId) -> InstId {
    match m.value(v).expect("value").def {
        ValueDef::Inst(i) => i,
        other => panic!("expected ValueDef::Inst, got {other:?}"),
    }
}

#[test]
fn loop_indexed_store_prop_dyn_routes_to_slot_index_without_polluting_length_or_named_props() {
    let mut m = mk_module();
    let (main, params) = add_static_func(&mut m, "func_main_0", 2);
    let b_entry = entry_of(&m, main);
    let b_loop = add_block(&mut m, main);
    let b_body = add_block(&mut m, main);
    let b_copy_loop = add_block(&mut m, main);
    let b_copy_body = add_block(&mut m, main);
    let b_exit = add_block(&mut m, main);

    let s_zero = intern(&mut m, "0");
    let s_length = intern(&mut m, "length");
    let s_video_count = intern(&mut m, "videoCount");
    let s_extra_named = intern(&mut m, "extraNamed");

    let arr_iid = InstId::new(m.insts.len() as u32);
    let arr = emit(&mut m, b_entry, Op::AllocArray { shape: None });
    let dst_arr = emit(&mut m, b_entry, Op::AllocArray { shape: None });
    let named_meta_obj = alloc_object(&mut m, b_entry);
    let named_meta_iid = inst_of(&m, named_meta_obj);
    emit_void(
        &mut m,
        b_entry,
        Op::StoreProp {
            object: arr,
            name: s_extra_named,
            value: named_meta_obj,
        },
    );

    let c_zero_int = m.consts.intern(Const::Int32(0));
    let c_one_int = m.consts.intern(Const::Int32(1));
    let zero_val = emit(&mut m, b_entry, Op::LoadConst(c_zero_int));
    let one_val = emit(&mut m, b_entry, Op::LoadConst(c_one_int));
    emit_void(&mut m, b_entry, Op::Branch { dest: b_loop });
    link(&mut m, b_entry, b_loop);

    // Loop 1: `for (let i = 0; cond; i++) { arr[i] = new Item(); }` using `UnOp::Inc` Phi.
    let i_phi = emit(
        &mut m,
        b_loop,
        Op::Phi {
            entries: Vec::new(),
        },
    );
    let i_phi_iid = inst_of(&m, i_phi);
    emit_void(
        &mut m,
        b_loop,
        Op::CondBranch {
            cond: params[3],
            true_dest: b_body,
            false_dest: b_copy_loop,
        },
    );
    link(&mut m, b_loop, b_body);
    link(&mut m, b_loop, b_copy_loop);

    let item_obj = alloc_object(&mut m, b_body);
    let item_iid = inst_of(&m, item_obj);
    emit_void(
        &mut m,
        b_body,
        Op::StorePropDyn {
            object: arr,
            key: i_phi,
            value: item_obj,
        },
    );
    let i_next = emit(
        &mut m,
        b_body,
        Op::UnaryOp {
            op: UnOp::Inc,
            operand: i_phi,
        },
    );
    emit_void(&mut m, b_body, Op::Branch { dest: b_loop });
    link(&mut m, b_body, b_loop);
    m.inst_mut(i_phi_iid).unwrap().op = Op::Phi {
        entries: vec![
            (
                Edge {
                    from: b_entry,
                    kind: EdgeKind::Normal,
                },
                zero_val,
            ),
            (
                Edge {
                    from: b_body,
                    kind: EdgeKind::Normal,
                },
                i_next,
            ),
        ],
    };

    // Loop 2: `for (let j = 0; cond2; j = j + 1) { dst_arr[j] = arr[j]; }`
    // Verifies both `BinOp::Add(j, 1)` induction `Phi` AND that `FieldKey::AnyIndex`
    // fires BEFORE `correlated_dyn_load_src` (so `arr.extraNamed` is NOT copied!).
    let j_phi = emit(
        &mut m,
        b_copy_loop,
        Op::Phi {
            entries: Vec::new(),
        },
    );
    let j_phi_iid = inst_of(&m, j_phi);
    emit_void(
        &mut m,
        b_copy_loop,
        Op::CondBranch {
            cond: params[4],
            true_dest: b_copy_body,
            false_dest: b_exit,
        },
    );
    link(&mut m, b_copy_loop, b_copy_body);
    link(&mut m, b_copy_loop, b_exit);

    let elem_from_arr = emit(
        &mut m,
        b_copy_body,
        Op::LoadPropDyn {
            object: arr,
            key: j_phi,
        },
    );
    emit_void(
        &mut m,
        b_copy_body,
        Op::StorePropDyn {
            object: dst_arr,
            key: j_phi,
            value: elem_from_arr,
        },
    );
    let j_next = emit(
        &mut m,
        b_copy_body,
        Op::BinaryOp {
            op: BinOp::Add,
            left: j_phi,
            right: one_val,
        },
    );
    emit_void(&mut m, b_copy_body, Op::Branch { dest: b_copy_loop });
    link(&mut m, b_copy_body, b_copy_loop);
    m.inst_mut(j_phi_iid).unwrap().op = Op::Phi {
        entries: vec![
            (
                Edge {
                    from: b_loop,
                    kind: EdgeKind::Normal,
                },
                zero_val,
            ),
            (
                Edge {
                    from: b_copy_body,
                    kind: EdgeKind::Normal,
                },
                j_next,
            ),
        ],
    };

    // Reads in `b_exit`:
    let read_idx0 = emit(
        &mut m,
        b_exit,
        Op::LoadPropIdx {
            object: arr,
            index: zero_val,
        },
    );
    let dyn_idx_key = emit(
        &mut m,
        b_exit,
        Op::UnaryOp {
            op: UnOp::ToNumber,
            operand: params[3],
        },
    );
    let read_dyn_num = emit(
        &mut m,
        b_exit,
        Op::LoadPropDyn {
            object: arr,
            key: dyn_idx_key,
        },
    );
    let read_named_zero = emit(
        &mut m,
        b_exit,
        Op::LoadProp {
            object: arr,
            name: s_zero,
        },
    );
    let read_len = emit(
        &mut m,
        b_exit,
        Op::LoadProp {
            object: arr,
            name: s_length,
        },
    );
    let read_video_count = emit(
        &mut m,
        b_exit,
        Op::LoadProp {
            object: arr,
            name: s_video_count,
        },
    );
    let read_dst_idx0 = emit(
        &mut m,
        b_exit,
        Op::LoadPropIdx {
            object: dst_arr,
            index: zero_val,
        },
    );
    let read_dst_extra = emit(
        &mut m,
        b_exit,
        Op::LoadProp {
            object: dst_arr,
            name: s_extra_named,
        },
    );

    // Also store `arr.length` into an object property alongside a real object to verify
    // `should_skip_empty_load_unknown` prevents `arr.length` from injecting `Obj::Unknown`.
    let holder = alloc_object(&mut m, b_exit);
    let real_val = alloc_object(&mut m, b_exit);
    let real_val_iid = inst_of(&m, real_val);
    emit_void(
        &mut m,
        b_exit,
        Op::StoreProp {
            object: holder,
            name: s_video_count,
            value: read_len,
        },
    );
    emit_void(
        &mut m,
        b_exit,
        Op::StoreProp {
            object: holder,
            name: s_video_count,
            value: real_val,
        },
    );
    let read_holder_vc = emit(
        &mut m,
        b_exit,
        Op::LoadProp {
            object: holder,
            name: s_video_count,
        },
    );
    let ret_iid = emit_void(&mut m, b_exit, Op::Return { value: None });

    let (_, tables, stats) = run(&m).into_parts();
    assert!(!stats.capped);
    let oracle = Rung2AliasOracle::new(&m, tables, stats);

    assert_eq!(oracle.query(arr, ret_iid).sites, AllocSiteSet::one(arr_iid));
    for r_elem in [read_idx0, read_dyn_num, read_named_zero, read_dst_idx0] {
        let q = oracle.query(r_elem, ret_iid);
        assert!(!q.has_unknown, "expected exact element site, got {q:?}");
        assert_eq!(q.sites, AllocSiteSet::one(item_iid));
    }

    // Zero leaked `Item` sites on `arr.length` and `arr.videoCount`!
    assert!(oracle.query(read_len, ret_iid).sites.is_empty());
    assert!(oracle.query(read_video_count, ret_iid).sites.is_empty());
    assert_eq!(
        oracle.scanned_concrete_sites_at(read_len),
        Some(AllocSiteSet::new())
    );
    assert_eq!(
        oracle.scanned_concrete_sites_at(read_video_count),
        Some(AllocSiteSet::new())
    );

    // `holder.videoCount` received `arr.length` + `real_val` without `Obj::Unknown` pollution!
    let q_holder_vc = oracle.query(read_holder_vc, ret_iid);
    assert!(!q_holder_vc.has_unknown, "{q_holder_vc:?}");
    assert_eq!(q_holder_vc.sites, AllocSiteSet::one(real_val_iid));

    // `dst_arr[j] = arr[j]` copied `Slot::Index` only, NOT `arr.extraNamed` (`named_meta_iid`)!
    assert!(!oracle.query(arr, ret_iid).sites.contains(named_meta_iid));
    assert!(oracle.query(read_dst_extra, ret_iid).sites.is_empty());
}

#[test]
fn exotic_array_length_ignores_slot_dynamic_and_named_length_writes_unlike_plain_object() {
    let mut m = mk_module();
    let (rest_helper, rh_params) = add_static_func(&mut m, "rest_helper", 1);
    let (rest_len_read, unmapped_len_read) = {
        let b = entry_of(&m, rest_helper);
        let s_len = intern(&mut m, "length");
        let rest_arr = emit(&mut m, b, Op::CopyRestArgs { start_index: 0 });
        let unmapped_arr = emit(&mut m, b, Op::GetUnmappedArgs);
        let elem = alloc_object(&mut m, b);
        emit_void(
            &mut m,
            b,
            Op::StorePropDyn {
                object: rest_arr,
                key: rh_params[3],
                value: elem,
            },
        );
        emit_void(
            &mut m,
            b,
            Op::StorePropDyn {
                object: unmapped_arr,
                key: rh_params[3],
                value: elem,
            },
        );
        let r_len = emit(
            &mut m,
            b,
            Op::LoadProp {
                object: rest_arr,
                name: s_len,
            },
        );
        let u_len = emit(
            &mut m,
            b,
            Op::LoadProp {
                object: unmapped_arr,
                name: s_len,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
        (r_len, u_len)
    };

    let (main, params) = add_static_func(&mut m, "func_main_0", 2);
    let b_entry = entry_of(&m, main);
    let b_left = add_block(&mut m, main);
    let b_right = add_block(&mut m, main);
    let b_join = add_block(&mut m, main);

    let s_length = intern(&mut m, "length");
    let arr_iid = InstId::new(m.insts.len() as u32);
    let arr = emit(&mut m, b_entry, Op::AllocArray { shape: None });
    let plain_obj = alloc_object(&mut m, b_entry);
    let dyn_item = alloc_object(&mut m, b_entry);
    let dyn_item_iid = inst_of(&m, dyn_item);
    let coerced_len_obj = alloc_object(&mut m, b_entry);

    // Genuine unknown dynamic-key writes (`params[3]` is `FieldKey::AnyDynamic` -> `Slot::Dynamic`),
    // plus an explicit `arr.length = coerced_len_obj` (coerced to uint32 by `ArraySetLength`).
    emit_void(
        &mut m,
        b_entry,
        Op::StorePropDyn {
            object: arr,
            key: params[3],
            value: dyn_item,
        },
    );
    emit_void(
        &mut m,
        b_entry,
        Op::StoreProp {
            object: arr,
            name: s_length,
            value: coerced_len_obj,
        },
    );
    emit_void(
        &mut m,
        b_entry,
        Op::StorePropDyn {
            object: plain_obj,
            key: params[3],
            value: dyn_item,
        },
    );

    let rh_clo = closure_of(&mut m, b_entry, rest_helper);
    let _ = emit(
        &mut m,
        b_entry,
        Op::Call {
            callee: rh_clo,
            this: None,
            args: vec![params[3]],
            kind: CallKind::Direct,
        },
    );

    let arr_len = emit(
        &mut m,
        b_entry,
        Op::LoadProp {
            object: arr,
            name: s_length,
        },
    );
    let key_len_str = load_string(&mut m, b_entry, "length");
    let arr_len_dyn = emit(
        &mut m,
        b_entry,
        Op::LoadPropDyn {
            object: arr,
            key: key_len_str,
        },
    );
    let plain_len = emit(
        &mut m,
        b_entry,
        Op::LoadProp {
            object: plain_obj,
            name: s_length,
        },
    );

    // Union `Phi(arr, custom_len_holder)` where `custom_len_holder.length = custom_len_obj`:
    let custom_len_holder = alloc_object(&mut m, b_entry);
    let custom_len_obj = alloc_object(&mut m, b_entry);
    let custom_len_iid = inst_of(&m, custom_len_obj);
    emit_void(
        &mut m,
        b_entry,
        Op::StoreProp {
            object: custom_len_holder,
            name: s_length,
            value: custom_len_obj,
        },
    );
    emit_void(
        &mut m,
        b_entry,
        Op::CondBranch {
            cond: params[4],
            true_dest: b_left,
            false_dest: b_right,
        },
    );
    link(&mut m, b_entry, b_left);
    link(&mut m, b_entry, b_right);
    emit_void(&mut m, b_left, Op::Branch { dest: b_join });
    link(&mut m, b_left, b_join);
    emit_void(&mut m, b_right, Op::Branch { dest: b_join });
    link(&mut m, b_right, b_join);

    let union_recv = emit(
        &mut m,
        b_join,
        Op::Phi {
            entries: vec![
                (
                    Edge {
                        from: b_left,
                        kind: EdgeKind::Normal,
                    },
                    arr,
                ),
                (
                    Edge {
                        from: b_right,
                        kind: EdgeKind::Normal,
                    },
                    custom_len_holder,
                ),
            ],
        },
    );
    let union_len = emit(
        &mut m,
        b_join,
        Op::LoadProp {
            object: union_recv,
            name: s_length,
        },
    );
    let ret_iid = emit_void(&mut m, b_join, Op::Return { value: None });

    let (_, tables, stats) = run(&m).into_parts();
    assert!(!stats.capped);
    let oracle = Rung2AliasOracle::new(&m, tables, stats);

    // `arr` itself is concrete (`!has_unknown`), and `arr.length` / `rest.length` /
    // `arguments.length` all have `sites.is_empty()` despite `Slot::Dynamic` writes!
    let q_arr = oracle.query(arr, ret_iid);
    assert!(!q_arr.has_unknown);
    assert_eq!(q_arr.sites, AllocSiteSet::one(arr_iid));

    for exotic_len in [arr_len, arr_len_dyn, rest_len_read, unmapped_len_read] {
        assert!(oracle.query(exotic_len, ret_iid).sites.is_empty());
        assert_eq!(
            oracle.scanned_concrete_sites_at(exotic_len),
            Some(AllocSiteSet::new())
        );
    }

    // Union receiver `Phi(arr, custom_len_holder).length` resolves cleanly (`!has_unknown`)
    // to ONLY `custom_len_iid`, without `dyn_item` or `coerced_len_obj` leaking from `arr`!
    let q_union_len = oracle.query(union_len, ret_iid);
    assert!(!q_union_len.has_unknown, "{q_union_len:?}");
    assert_eq!(q_union_len.sites, AllocSiteSet::one(custom_len_iid));

    // Plain `{}` with `plain_obj[unknownParamKey] = dyn_item` STILL flows `dyn_item` to `.length`!
    let q_plain_len = oracle.query(plain_len, ret_iid);
    assert!(!q_plain_len.has_unknown, "{q_plain_len:?}");
    assert_eq!(q_plain_len.sites, AllocSiteSet::one(dyn_item_iid));
}

#[test]
fn numeric_getter_and_setter_fire_under_read_index_and_slot_index_dyn_ops() {
    let mut m = mk_module();
    let s_zero = intern(&mut m, "0");
    let s_captured = intern(&mut m, "captured");

    // `class C { constructor() {} get 0() { return secretObj; } set 0(v) { this.captured = v; } }`
    let (c_ctor, c_ctor_p) = add_static_func(&mut m, "C", 0);
    {
        let b = entry_of(&m, c_ctor);
        emit_void(
            &mut m,
            b,
            Op::Return {
                value: Some(c_ctor_p[2]),
            },
        );
    }
    let (get0_fn, _) = add_static_func(&mut m, "get_0", 0);
    m.func_mut(get0_fn).unwrap().kind = abcd_ir::FunctionKind::Getter;
    let secret_iid = {
        let b = entry_of(&m, get0_fn);
        let secret = alloc_object(&mut m, b);
        let iid = inst_of(&m, secret);
        emit_void(
            &mut m,
            b,
            Op::Return {
                value: Some(secret),
            },
        );
        iid
    };

    let (set0_fn, set0_p) = add_static_func(&mut m, "set_0", 1);
    m.func_mut(set0_fn).unwrap().kind = abcd_ir::FunctionKind::Setter;
    {
        let b = entry_of(&m, set0_fn);
        emit_void(
            &mut m,
            b,
            Op::StoreProp {
                object: set0_p[2],
                name: s_captured,
                value: set0_p[3],
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }

    // Dynamic `DefineGetterSetterByValue` getter on a plain object:
    let (dyn_get0_fn, _) = add_static_func(&mut m, "dyn_get_0", 0);
    let dyn_secret_iid = {
        let b = entry_of(&m, dyn_get0_fn);
        let s = alloc_object(&mut m, b);
        let iid = inst_of(&m, s);
        emit_void(&mut m, b, Op::Return { value: Some(s) });
        iid
    };

    let (main, params) = add_static_func(&mut m, "func_main_0", 1);
    let b = entry_of(&m, main);

    let c_zero_str = m.consts.intern(Const::String(s_zero));
    let c_get_ref = m.consts.intern(Const::MethodRef {
        func: get0_fn,
        kind: LitMethodKind::Getter,
    });
    let c_set_ref = m.consts.intern(Const::MethodRef {
        func: set0_fn,
        kind: LitMethodKind::Setter,
    });
    let c_two = m.consts.intern(Const::Int32(2));
    let members_cid = m.consts.intern(Const::ArrayLiteral(vec![
        c_zero_str, c_get_ref, c_zero_str, c_set_ref, c_two,
    ]));
    let cls_c = emit(
        &mut m,
        b,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: c_ctor,
            heritage: None,
            members: members_cid,
            member_attrs: Vec::new(),
            count: 2,
        })),
    );
    let inst_c = emit(
        &mut m,
        b,
        Op::Call {
            callee: cls_c,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );

    // `idx` is `ToNumber(params[3])` (`FieldKey::AnyIndex` -> `Read::Index` / `Slot::Index`).
    let idx = emit(
        &mut m,
        b,
        Op::UnaryOp {
            op: UnOp::ToNumber,
            operand: params[3],
        },
    );
    let loaded_from_c = emit(
        &mut m,
        b,
        Op::LoadPropDyn {
            object: inst_c,
            key: idx,
        },
    );

    let written_obj = alloc_object(&mut m, b);
    let written_iid = inst_of(&m, written_obj);
    emit_void(
        &mut m,
        b,
        Op::StorePropDyn {
            object: inst_c,
            key: idx,
            value: written_obj,
        },
    );
    let read_captured = emit(
        &mut m,
        b,
        Op::LoadProp {
            object: inst_c,
            name: s_captured,
        },
    );
    let s_one = intern(&mut m, "1");
    let c_one = m.consts.intern(Const::Int32(1));
    let one_idx = emit(&mut m, b, Op::LoadConst(c_one));
    let read_named_one = emit(
        &mut m,
        b,
        Op::LoadProp {
            object: inst_c,
            name: s_one,
        },
    );
    let read_idx1 = emit(
        &mut m,
        b,
        Op::LoadPropIdx {
            object: inst_c,
            index: one_idx,
        },
    );

    // Late `DefineGetterSetterByValue(plain, "0", dyn_get0)` AFTER `plain[idx]` was registered:
    let plain = alloc_object(&mut m, b);
    let loaded_from_plain = emit(
        &mut m,
        b,
        Op::LoadPropDyn {
            object: plain,
            key: idx,
        },
    );
    let undef_cid = m.consts.intern(Const::Undefined);
    let undef = emit(&mut m, b, Op::LoadConst(undef_cid));
    let key_zero = emit(&mut m, b, Op::LoadConst(c_zero_str));
    let dyn_get_ref = load_method_ref(&mut m, b, dyn_get0_fn);
    let _ = emit(
        &mut m,
        b,
        Op::DefineGetterSetterByValue {
            obj: plain,
            key: key_zero,
            getter: dyn_get_ref,
            setter: undef,
            set_name: undef,
        },
    );

    let ret_iid = emit_void(&mut m, b, Op::Return { value: None });

    let (_, tables, stats) = run(&m).into_parts();
    assert!(!stats.capped);
    let oracle = Rung2AliasOracle::new(&m, tables, stats);

    // `LoadPropDyn(inst_c, idx)` (`Read::Index`) invokes `get 0()` AND reads raw `Slot::Index`:
    let q_get = oracle.query(loaded_from_c, ret_iid);
    assert!(!q_get.has_unknown, "{q_get:?}");
    assert!(q_get.sites.contains(secret_iid));
    assert!(q_get.sites.contains(written_iid));

    // `StorePropDyn(inst_c, idx, written_obj)` (`Slot::Index`) invokes `set 0(v)` AND keeps `Slot::Index`:
    let q_cap = oracle.query(read_captured, ret_iid);
    assert!(!q_cap.has_unknown, "{q_cap:?}");
    assert_eq!(q_cap.sites, AllocSiteSet::one(written_iid));

    // `LoadProp(inst_c, "1")` reads raw `Slot::Index` directly (`[written_iid]`), while
    // index-insensitive `LoadPropIdx` (`Read::Index`) sees both `get 0()` and `Slot::Index`:
    let q_named_one = oracle.query(read_named_one, ret_iid);
    assert!(!q_named_one.has_unknown, "{q_named_one:?}");
    assert_eq!(q_named_one.sites, AllocSiteSet::one(written_iid));

    let q_idx1 = oracle.query(read_idx1, ret_iid);
    assert!(!q_idx1.has_unknown, "{q_idx1:?}");
    assert!(q_idx1.sites.contains(secret_iid) && q_idx1.sites.contains(written_iid));

    // Late `DefineGetterSetterByValue` on `"0"` re-armed `LoadPropDyn(plain, idx)`:
    let q_plain = oracle.query(loaded_from_plain, ret_iid);
    assert!(!q_plain.has_unknown, "{q_plain:?}");
    assert_eq!(q_plain.sites, AllocSiteSet::one(dyn_secret_iid));
}
