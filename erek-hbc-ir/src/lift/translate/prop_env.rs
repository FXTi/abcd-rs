//! Object/array allocation (Legacy `SLD` + V1 `ShapeTable` & `FastArray`),
//! global/property loads & stores (`PutOwnBySlotIdx`, `GetOwnBySlotIdx`,
//! `*WithReceiver`, `LoadParentNoTraps`), lexical environments (`ADR-26` §3),
//! and closure allocation.

use erek_hbc::SldValue;
use erek_hbc::isa::{HbcOp, Reg, ShapeId};
use erek_ir::{CallKind, Const, ConstId, EnvBase, FuncId, LexEnvKind, Op, OwnStoreKind, ValueId};

use crate::lift::backend::HbcLiftBackend;
use crate::lift::cfg::ReifiedEnvOp;
use crate::lift::error::LiftError;

use super::{DeferredSlotOp, FnLiftCtx};

/// Tracked key recorded on a `NewObjectWithParent(null)` excluded-keys set.
#[derive(Clone, Copy, Debug)]
pub(crate) enum TrackedExclKey {
    /// Pooled scalar constant key (materializable in any block).
    Const(ConstId),
    /// Dynamic SSA key defined in `def_bb`.
    Dynamic {
        def_bb: erek_ir::BlockId,
        val: ValueId,
    },
}

pub(super) fn translate_prop_env<B: HbcLiftBackend>(
    ctx: &mut FnLiftCtx<'_, B>,
    op: &HbcOp,
) -> Result<(), LiftError> {
    let common = ctx.backend.base().common;
    let wk = ctx.backend.base().wk;

    match *op {
        // ── Object, ShapeTable & Array / FastArray Allocation ───────────────
        HbcOp::NewObject { dst } => {
            let (iid, Some(v)) = ctx.emit(Op::AllocObject {
                shape: common.empty_obj_shape,
            }) else {
                unreachable!("AllocObject produces a ValueId");
            };
            ctx.fresh_plain_objects.insert(v, iid);
            ctx.write_reg(dst, v);
        }
        HbcOp::NewObjectWithBuffer {
            dst,
            static_elements,
            key_buf_idx,
            val_buf_idx,
            ..
        } => {
            let pairs = ctx
                .file
                .decode_object_literal(key_buf_idx, val_buf_idx, u32::from(static_elements))
                .map_err(|e| LiftError::InvalidSldLiteral {
                    func_id: ctx.func.id,
                    pc: ctx.cur_pc,
                    detail: e.to_string(),
                })?;
            let shape = intern_object_literal_shape(ctx, &pairs)?;
            let obj = ctx.emit_val(Op::AllocObject { shape });
            ctx.write_reg(dst, obj);
        }
        HbcOp::NewObjectWithBufferV98 {
            dst,
            shape_id,
            val_buf_idx,
        } => {
            let pairs = decode_v1_pairs(ctx, shape_id, val_buf_idx)?;
            let shape = intern_object_literal_shape(ctx, &pairs)?;
            let obj = ctx.emit_val(Op::AllocObject { shape });
            ctx.obj_shapes.insert(obj, shape_id);
            ctx.write_reg(dst, obj);
        }
        HbcOp::NewObjectWithBufferAndParent {
            dst,
            parent,
            shape_id,
            val_buf_idx,
        } => {
            let parent_v = ctx.read_reg(parent);
            let pairs = decode_v1_pairs(ctx, shape_id, val_buf_idx)?;
            let shape = intern_object_literal_shape(ctx, &pairs)?;
            let obj = ctx.emit_val(Op::AllocObject { shape });
            ctx.emit(Op::SetObjectWithProto {
                obj,
                proto: parent_v,
            });
            ctx.obj_shapes.insert(obj, shape_id);
            ctx.write_reg(dst, obj);
        }
        HbcOp::NewTypedObjectWithBuffer {
            dst,
            parent,
            shape_id,
            val_buf_idx,
            non_enumerable,
        } => {
            let parent_v = ctx.read_reg(parent);
            let pairs = decode_v1_pairs(ctx, shape_id, val_buf_idx)?;
            let obj = if non_enumerable == 0 {
                let shape = intern_object_literal_shape(ctx, &pairs)?;
                let o = ctx.emit_val(Op::AllocObject { shape });
                ctx.emit(Op::SetObjectWithProto {
                    obj: o,
                    proto: parent_v,
                });
                o
            } else {
                let o = ctx.emit_val(Op::AllocObject {
                    shape: common.empty_obj_shape,
                });
                ctx.emit(Op::SetObjectWithProto {
                    obj: o,
                    proto: parent_v,
                });
                for (k, v) in pairs {
                    if matches!(k, SldValue::PrivateName) {
                        continue;
                    }
                    let val_cid = ctx.backend.intern_sld_value(v)?;
                    let val_v = ctx.emit_const_val(val_cid);
                    if let SldValue::String(sid) = k {
                        let name = ctx.backend.base().sym_of_str_id(sid)?;
                        ctx.emit(Op::StoreOwnPropName {
                            object: o,
                            name,
                            value: val_v,
                            kind: OwnStoreKind::DefineProperty,
                        });
                    } else {
                        let k_cid = ctx.backend.intern_sld_value(k)?;
                        let k_v = ctx.emit_const_val(k_cid);
                        emit_define_non_enum_by_val(ctx, o, k_v, val_v);
                    }
                }
                o
            };
            ctx.obj_shapes.insert(obj, shape_id);
            ctx.write_reg(dst, obj);
        }
        HbcOp::CacheNewObject {
            dst,
            constructor,
            keys_shape_id,
            ..
        } => {
            let this_v = ctx.read_reg(dst);
            let _ = ctx.read_reg(constructor);
            ctx.obj_shapes.insert(this_v, keys_shape_id);
            ctx.write_reg(dst, this_v);
        }
        HbcOp::NewObjectWithParent { dst, parent } => {
            let parent_v = ctx.read_reg(parent);
            let is_null_proto = matches!(ctx.backend.const_of_value(parent_v), Some(Const::Null));
            let obj_ctor = ctx.emit_val(Op::TryGetGlobal {
                name: wk.object_ctor,
                default: None,
            });
            let create_fn = ctx.emit_val(Op::LoadProp {
                object: obj_ctor,
                name: wk.create,
            });
            let res = ctx.emit_val(Op::Call {
                callee: create_fn,
                this: Some(obj_ctor),
                args: vec![parent_v],
                kind: CallKind::Dynamic,
            });
            if is_null_proto {
                ctx.null_proto_key_sets.insert(res, Vec::new());
            }
            ctx.write_reg(dst, res);
        }
        HbcOp::NewArray { dst, size } | HbcOp::NewFastArray { dst, size } => {
            let arr = ctx.emit_val(Op::AllocArray { shape: None });
            if size > 0 && !ctx.facts.dense_new_array[ctx.cur_pc] {
                let sz_cid = ctx.backend.intern_const(Const::Int32(u32::from(size)));
                let sz_val = ctx.emit_const_val(sz_cid);
                ctx.emit(Op::StoreProp {
                    object: arr,
                    name: wk.length,
                    value: sz_val,
                });
            }
            ctx.write_reg(dst, arr);
        }
        HbcOp::NewArrayWithBuffer {
            dst,
            size_hint,
            static_elements,
            array_buf_idx,
        } => {
            let items = ctx
                .file
                .decode_array_literal(array_buf_idx, u32::from(static_elements))
                .map_err(|e| LiftError::InvalidSldLiteral {
                    func_id: ctx.func.id,
                    pc: ctx.cur_pc,
                    detail: e.to_string(),
                })?;
            let mut elems = Vec::with_capacity(items.len());
            for item in items {
                elems.push(ctx.backend.intern_sld_value(item)?);
            }
            let shape = ctx.backend.intern_const(Const::ArrayLiteral(elems));
            let arr = ctx.emit_val(Op::AllocArray { shape: Some(shape) });
            if size_hint > static_elements {
                let sz_cid = ctx.backend.intern_const(Const::Int32(u32::from(size_hint)));
                let sz_val = ctx.emit_const_val(sz_cid);
                ctx.emit(Op::StoreProp {
                    object: arr,
                    name: wk.length,
                    value: sz_val,
                });
            }
            ctx.write_reg(dst, arr);
        }
        HbcOp::FastArrayLength { dst, array } => {
            let arr_v = ctx.read_reg(array);
            let len = ctx.emit_val(Op::LoadProp {
                object: arr_v,
                name: wk.length,
            });
            ctx.write_reg(dst, len);
        }
        HbcOp::FastArrayLoad { dst, array, index } => {
            let arr_v = ctx.read_reg(array);
            let idx_v = ctx.read_reg(index);
            let elem = ctx.emit_val(Op::LoadPropDyn {
                object: arr_v,
                key: idx_v,
            });
            ctx.write_reg(dst, elem);
        }
        HbcOp::FastArrayStore {
            array,
            index,
            value,
        } => {
            let arr_v = ctx.read_reg(array);
            let idx_v = ctx.read_reg(index);
            let val_v = ctx.read_reg(value);
            ctx.invalidate_tracked_obj(val_v);
            ctx.emit(Op::StorePropDyn {
                object: arr_v,
                key: idx_v,
                value: val_v,
            });
        }
        HbcOp::FastArrayPush { array, value } => {
            let arr_v = ctx.read_reg(array);
            let val_v = ctx.read_reg(value);
            ctx.invalidate_tracked_obj(val_v);
            let push_fn = ctx.emit_val(Op::LoadProp {
                object: arr_v,
                name: wk.push,
            });
            let _ = ctx.emit_val(Op::Call {
                callee: push_fn,
                this: Some(arr_v),
                args: vec![val_v],
                kind: CallKind::Dynamic,
            });
        }
        HbcOp::FastArrayAppend {
            dst_array,
            src_array,
        } => {
            let dst_v = ctx.read_reg(dst_array);
            let src_v = ctx.read_reg(src_array);
            let push_fn = ctx.emit_val(Op::LoadProp {
                object: dst_v,
                name: wk.push,
            });
            let _ = ctx.emit_val(Op::Call {
                callee: push_fn,
                this: Some(dst_v),
                args: vec![src_v],
                kind: CallKind::Apply,
            });
        }

        // ── Global Object, Prototype Parent & Property Access ───────────────
        HbcOp::GetGlobalObject { dst } => {
            let v = ctx.emit_val(Op::LoadGlobalObject);
            ctx.global_obj_vals.insert(v);
            ctx.write_reg(dst, v);
        }
        HbcOp::DeclareGlobalVar { name_id } => {
            let _ = ctx.backend.base().sym_of_str_id(name_id)?;
        }
        HbcOp::ThrowIfHasRestrictedGlobalProperty { name_id } => {
            let name = ctx.backend.base().sym_of_str_id(name_id)?;
            let _ = ctx.emit_val(Op::TryGetGlobal {
                name,
                default: None,
            });
        }
        HbcOp::LoadParentNoTraps { dst, obj } | HbcOp::TypedLoadParent { dst, obj } => {
            let obj_v = ctx.read_reg(obj);
            let obj_ctor = ctx.emit_val(Op::TryGetGlobal {
                name: wk.object_ctor,
                default: None,
            });
            let gpo_fn = ctx.emit_val(Op::LoadProp {
                object: obj_ctor,
                name: wk.get_prototype_of,
            });
            let res = ctx.emit_val(Op::Call {
                callee: gpo_fn,
                this: Some(obj_ctor),
                args: vec![obj_v],
                kind: CallKind::Dynamic,
            });
            ctx.write_reg(dst, res);
        }
        HbcOp::GetById {
            dst, obj, name_id, ..
        } => {
            let name = ctx.backend.base().sym_of_str_id(name_id)?;
            let object = ctx.read_reg(obj);
            let res = ctx.emit_val(Op::LoadProp { object, name });
            ctx.write_reg(dst, res);
        }
        HbcOp::GetByIdWithReceiver {
            dst,
            obj,
            receiver,
            name_id,
            ..
        } => {
            let name = ctx.backend.base().sym_of_str_id(name_id)?;
            let obj_v = ctx.read_reg(obj);
            let recv_v = ctx.read_reg(receiver);
            let k_cid = ctx.backend.intern_const(Const::String(name));
            let key_v = ctx.emit_const_val(k_cid);
            let refl = ctx.emit_val(Op::TryGetGlobal {
                name: wk.reflect_ctor,
                default: None,
            });
            let get_fn = ctx.emit_val(Op::LoadProp {
                object: refl,
                name: wk.get,
            });
            let res = ctx.emit_val(Op::Call {
                callee: get_fn,
                this: Some(refl),
                args: vec![obj_v, key_v, recv_v],
                kind: CallKind::Dynamic,
            });
            ctx.write_reg(dst, res);
        }
        HbcOp::TryGetById {
            dst, obj, name_id, ..
        } => {
            let name = ctx.backend.base().sym_of_str_id(name_id)?;
            let object = ctx.read_reg(obj);
            let res = if ctx.global_obj_vals.contains(&object) {
                ctx.emit_val(Op::TryGetGlobal {
                    name,
                    default: None,
                })
            } else {
                ctx.emit_val(Op::LoadProp { object, name })
            };
            ctx.write_reg(dst, res);
        }
        HbcOp::PutById {
            obj,
            value,
            name_id,
            ..
        }
        | HbcOp::PutByIdLoose {
            obj,
            value,
            name_id,
            ..
        }
        | HbcOp::PutByIdStrict {
            obj,
            value,
            name_id,
            ..
        } => {
            let name = ctx.backend.base().sym_of_str_id(name_id)?;
            let object = ctx.read_reg(obj);
            let val = ctx.read_reg(value);
            ctx.invalidate_tracked_obj(object);
            ctx.invalidate_tracked_obj(val);
            if ctx.global_obj_vals.contains(&object)
                && ctx.prescan.declared_global_vars.contains(&name_id)
            {
                ctx.emit(Op::TryStoreGlobal { name, value: val });
            } else {
                ctx.emit(Op::StoreProp {
                    object,
                    name,
                    value: val,
                });
            }
        }
        HbcOp::TryPutById {
            obj,
            value,
            name_id,
            ..
        }
        | HbcOp::TryPutByIdLoose {
            obj,
            value,
            name_id,
            ..
        } => {
            let name = ctx.backend.base().sym_of_str_id(name_id)?;
            let object = ctx.read_reg(obj);
            let val = ctx.read_reg(value);
            ctx.invalidate_tracked_obj(object);
            ctx.invalidate_tracked_obj(val);
            if ctx.global_obj_vals.contains(&object) {
                if ctx.prescan.declared_global_vars.contains(&name_id) {
                    ctx.emit(Op::TryStoreGlobal { name, value: val });
                } else {
                    ctx.emit(Op::StoreGlobal { name, value: val });
                }
            } else {
                ctx.emit(Op::StoreProp {
                    object,
                    name,
                    value: val,
                });
            }
        }
        HbcOp::TryPutByIdStrict {
            obj,
            value,
            name_id,
            ..
        } => {
            let name = ctx.backend.base().sym_of_str_id(name_id)?;
            let object = ctx.read_reg(obj);
            let val = ctx.read_reg(value);
            ctx.invalidate_tracked_obj(object);
            ctx.invalidate_tracked_obj(val);
            if ctx.global_obj_vals.contains(&object) {
                if ctx.prescan.declared_global_vars.contains(&name_id) {
                    ctx.emit(Op::TryStoreGlobal { name, value: val });
                } else {
                    let _ = ctx.emit_val(Op::TryGetGlobal {
                        name,
                        default: None,
                    });
                    ctx.emit(Op::StoreGlobal { name, value: val });
                }
            } else {
                ctx.emit(Op::StoreProp {
                    object,
                    name,
                    value: val,
                });
            }
        }
        HbcOp::PutOwnBySlotIdx {
            obj,
            value,
            slot_idx,
        } => {
            let object = ctx.read_reg(obj);
            let val = ctx.read_reg(value);
            ctx.fresh_plain_objects.remove(&object);
            ctx.invalidate_tracked_obj(val);
            emit_put_own_by_slot_idx(ctx, object, val, slot_idx)?;
        }
        HbcOp::GetOwnBySlotIdx { dst, obj, slot_idx } => {
            let object = ctx.read_reg(obj);
            let res = emit_get_own_by_slot_idx(ctx, object, slot_idx)?;
            ctx.write_reg(dst, res);
        }
        HbcOp::PutNewOwnById {
            obj,
            value,
            name_id,
        }
        | HbcOp::DefineOwnById {
            obj,
            value,
            name_id,
            ..
        } => {
            let name = ctx.backend.base().sym_of_str_id(name_id)?;
            let object = ctx.read_reg(obj);
            let val = ctx.read_reg(value);
            ctx.fresh_plain_objects.remove(&object);
            ctx.invalidate_tracked_obj(val);
            if ctx.null_proto_key_sets.contains_key(&object) {
                let k_cid = ctx.backend.intern_const(Const::String(name));
                if let Some(keys) = ctx.null_proto_key_sets.get_mut(&object) {
                    keys.push(TrackedExclKey::Const(k_cid));
                }
            }
            ctx.emit(Op::StoreOwnPropName {
                object,
                name,
                value: val,
                kind: OwnStoreKind::OwnProp,
            });
        }
        HbcOp::PutNewOwnNEById {
            obj,
            value,
            name_id,
        } => {
            let name = ctx.backend.base().sym_of_str_id(name_id)?;
            let object = ctx.read_reg(obj);
            let val = ctx.read_reg(value);
            ctx.invalidate_tracked_obj(object);
            ctx.invalidate_tracked_obj(val);
            ctx.emit(Op::StoreOwnPropName {
                object,
                name,
                value: val,
                kind: OwnStoreKind::DefineProperty,
            });
        }
        HbcOp::PutOwnByIndex { obj, value, index }
        | HbcOp::DefineOwnByIndex { obj, value, index } => {
            emit_own_by_index(ctx, obj, value, index);
        }
        HbcOp::DefineOwnInDenseArray {
            array,
            value,
            index,
        } => {
            emit_own_by_index(ctx, array, value, u32::from(index));
        }
        HbcOp::PutOwnByVal {
            obj,
            value,
            key,
            is_enumerable,
        } => {
            emit_own_by_val(ctx, obj, value, key, is_enumerable);
        }
        HbcOp::DefineOwnByVal {
            obj,
            value,
            key,
            enumerable,
        } => {
            emit_own_by_val(ctx, obj, value, key, enumerable != 0);
        }
        HbcOp::DelById { dst, obj, name_id } => {
            let name = ctx.backend.base().sym_of_str_id(name_id)?;
            let object = ctx.read_reg(obj);
            ctx.invalidate_tracked_obj(object);
            let k_cid = ctx.backend.intern_const(Const::String(name));
            let k_val = ctx.emit_const_val(k_cid);
            let res = ctx.emit_val(Op::DeleteProp { object, key: k_val });
            ctx.write_reg(dst, res);
        }
        HbcOp::GetByIndex { dst, obj, index } => {
            let object = ctx.read_reg(obj);
            let idx_cid = ctx.backend.intern_const(Const::Int32(u32::from(index)));
            let idx_v = ctx.emit_const_val(idx_cid);
            let res = ctx.emit_val(Op::LoadPropDyn { object, key: idx_v });
            ctx.write_reg(dst, res);
        }
        HbcOp::GetByVal { dst, obj, key } => {
            let object = ctx.read_reg(obj);
            let key_v = ctx.read_reg(key);
            let res = ctx.emit_val(Op::LoadPropDyn { object, key: key_v });
            ctx.write_reg(dst, res);
        }
        HbcOp::GetByValWithReceiver {
            dst,
            obj,
            key,
            receiver,
        } => {
            let obj_v = ctx.read_reg(obj);
            let key_v = ctx.read_reg(key);
            let recv_v = ctx.read_reg(receiver);
            let refl = ctx.emit_val(Op::TryGetGlobal {
                name: wk.reflect_ctor,
                default: None,
            });
            let get_fn = ctx.emit_val(Op::LoadProp {
                object: refl,
                name: wk.get,
            });
            let res = ctx.emit_val(Op::Call {
                callee: get_fn,
                this: Some(refl),
                args: vec![obj_v, key_v, recv_v],
                kind: CallKind::Dynamic,
            });
            ctx.write_reg(dst, res);
        }
        HbcOp::PutByVal { obj, key, value }
        | HbcOp::PutByValLoose { obj, key, value }
        | HbcOp::PutByValStrict { obj, key, value } => {
            let object = ctx.read_reg(obj);
            let key_v = ctx.read_reg(key);
            let val = ctx.read_reg(value);
            ctx.invalidate_tracked_obj(object);
            ctx.invalidate_tracked_obj(val);
            ctx.emit(Op::StorePropDyn {
                object,
                key: key_v,
                value: val,
            });
        }
        HbcOp::PutByValWithReceiver {
            obj,
            key,
            value,
            receiver,
            is_strict,
        } => {
            let obj_v = ctx.read_reg(obj);
            let key_v = ctx.read_reg(key);
            let val_v = ctx.read_reg(value);
            let recv_v = ctx.read_reg(receiver);
            ctx.invalidate_tracked_obj(obj_v);
            ctx.invalidate_tracked_obj(val_v);
            ctx.invalidate_tracked_obj(recv_v);
            if is_strict != 0 {
                let fid = ctx
                    .prescan
                    .helpers
                    .put_with_receiver
                    .expect("put_with_receiver helper reserved in prescan");
                let _ = ctx.emit_helper_call(fid, 4, vec![obj_v, key_v, val_v, recv_v]);
            } else {
                let refl = ctx.emit_val(Op::TryGetGlobal {
                    name: wk.reflect_ctor,
                    default: None,
                });
                let set_fn = ctx.emit_val(Op::LoadProp {
                    object: refl,
                    name: wk.set,
                });
                let _ = ctx.emit_val(Op::Call {
                    callee: set_fn,
                    this: Some(refl),
                    args: vec![obj_v, key_v, val_v, recv_v],
                    kind: CallKind::Dynamic,
                });
            }
        }
        HbcOp::DelByVal { dst, obj, key } | HbcOp::DelByValV98 { dst, obj, key, .. } => {
            let object = ctx.read_reg(obj);
            let key_v = ctx.read_reg(key);
            ctx.invalidate_tracked_obj(object);
            let res = ctx.emit_val(Op::DeleteProp { object, key: key_v });
            ctx.write_reg(dst, res);
        }
        HbcOp::PutOwnGetterSetterByVal {
            obj,
            key,
            getter,
            setter,
            ..
        }
        | HbcOp::DefineOwnGetterSetterByVal {
            obj,
            key,
            getter,
            setter,
            ..
        } => {
            let object = ctx.read_reg(obj);
            let key_v = ctx.read_reg(key);
            let get_v = ctx.read_reg(getter);
            let set_v = ctx.read_reg(setter);
            ctx.invalidate_tracked_obj(object);
            let set_name = ctx.emit_const_val(common.bool_true);
            ctx.emit(Op::DefineGetterSetterByValue {
                obj: object,
                key: key_v,
                getter: get_v,
                setter: set_v,
                set_name,
            });
        }

        // ── Lexical Environments (`ADR-26` §3) & Closures ───────────────────
        HbcOp::GetEnvironment { dst, depth }
        | HbcOp::GetParentEnvironment { dst, level: depth } => {
            let entry_env = ctx
                .entry_env
                .expect("entry_env allocated when has_env_ops is true");
            let v = if depth == 0 {
                entry_env
            } else {
                ctx.emit_val(Op::GetEnv {
                    env: EnvBase::Value(entry_env),
                    level: u16::from(depth),
                })
            };
            ctx.write_reg(dst, v);
        }
        HbcOp::GetEnvironmentV98 { dst, env, level } => {
            let env_v = ctx.read_reg(env);
            let v = if level == 0 {
                env_v
            } else {
                ctx.emit_val(Op::GetEnv {
                    env: EnvBase::Value(env_v),
                    level: u16::from(level),
                })
            };
            ctx.write_reg(dst, v);
        }
        HbcOp::GetClosureEnvironment { dst, closure } => {
            let cls_v = ctx.read_reg(closure);
            let v = ctx
                .resolve_closure_env(cls_v)
                .or(ctx.entry_env)
                .unwrap_or_else(|| {
                    ctx.emit_val(Op::GetEnv {
                        env: EnvBase::Current,
                        level: 0,
                    })
                });
            ctx.write_reg(dst, v);
        }
        HbcOp::CreateEnvironment { dst } => {
            let decl_slots = u16::try_from(ctx.func.environment_size)
                .unwrap_or(u16::MAX)
                .max(ctx.facts.min_env_slots);
            emit_outer_func_env(ctx, dst, decl_slots);
        }
        HbcOp::CreateFunctionEnvironment { dst, size } => {
            let decl_slots = u16::from(size).max(ctx.facts.min_env_slots);
            emit_outer_func_env(ctx, dst, decl_slots);
        }
        HbcOp::CreateTopLevelEnvironment { dst, size } => {
            let v = if ctx.facts.reified_env_op[ctx.cur_pc] == ReifiedEnvOp::Alloc {
                ctx.emit_val(Op::AllocArray { shape: None })
            } else {
                let num_vars = u16::try_from(size)
                    .unwrap_or(u16::MAX)
                    .max(ctx.facts.min_env_slots);
                ctx.emit_val(Op::NewLexEnv {
                    parent: EnvBase::Current,
                    num_vars,
                    kind: LexEnvKind::Plain,
                })
            };
            ctx.write_reg(dst, v);
        }
        HbcOp::CreateInnerEnvironment { dst, parent, size }
        | HbcOp::CreateEnvironmentV98 {
            dst,
            parent_env: parent,
            size,
        } => {
            let v = if ctx.facts.reified_env_op[ctx.cur_pc] == ReifiedEnvOp::Alloc {
                ctx.emit_val(Op::AllocArray { shape: None })
            } else {
                let parent_v = ctx.read_reg(parent);
                let parent_base = if ctx.backend.is_const_undefined(parent_v) {
                    EnvBase::Current
                } else {
                    EnvBase::Value(parent_v)
                };
                let min_slots = u16::try_from(size).unwrap_or(u16::MAX);
                let cur_off = ctx.func.instructions[ctx.cur_pc].byte_offset;
                if let Some((num_vars, scope_names)) =
                    ctx.dbg_ctx
                        .intern_inner_scope_names(cur_off, dst, min_slots, ctx.backend)
                {
                    ctx.emit_val(Op::NewLexEnvWithName {
                        parent: parent_base,
                        num_vars,
                        scope_names,
                    })
                } else {
                    ctx.emit_val(Op::NewLexEnv {
                        parent: parent_base,
                        num_vars: min_slots,
                        kind: LexEnvKind::Plain,
                    })
                }
            };
            ctx.write_reg(dst, v);
        }
        HbcOp::LoadFromEnvironment { dst, env, slot } => {
            let env_v = ctx.read_reg(env);
            let v = if ctx.facts.reified_env_op[ctx.cur_pc] == ReifiedEnvOp::LoadSlot {
                let idx_cid = ctx.backend.intern_const(Const::Int32(u32::from(slot)));
                let idx_v = ctx.emit_const_val(idx_cid);
                ctx.emit_val(Op::LoadPropDyn {
                    object: env_v,
                    key: idx_v,
                })
            } else {
                ctx.emit_val(Op::GetLexVar {
                    env: EnvBase::Value(env_v),
                    level: 0,
                    slot,
                    kind: LexEnvKind::Plain,
                })
            };
            ctx.write_reg(dst, v);
        }
        HbcOp::StoreToEnvironment { env, slot, value }
        | HbcOp::StoreNPToEnvironment { env, slot, value } => {
            let env_v = ctx.read_reg(env);
            let val_v = ctx.read_reg(value);
            ctx.invalidate_tracked_obj(val_v);
            if ctx.facts.reified_env_op[ctx.cur_pc] == ReifiedEnvOp::StoreSlot {
                let idx_cid = ctx.backend.intern_const(Const::Int32(u32::from(slot)));
                let idx_v = ctx.emit_const_val(idx_cid);
                ctx.emit(Op::StorePropDyn {
                    object: env_v,
                    key: idx_v,
                    value: val_v,
                });
            } else {
                ctx.emit(Op::PutLexVar {
                    env: EnvBase::Value(env_v),
                    level: 0,
                    slot,
                    value: val_v,
                    kind: LexEnvKind::Plain,
                });
            }
        }
        HbcOp::CreateClosure { dst, env, func_id }
        | HbcOp::CreateGeneratorClosure { dst, env, func_id }
        | HbcOp::CreateAsyncClosure { dst, env, func_id } => {
            let target_fn = ctx
                .file
                .function(func_id)
                .ok_or(LiftError::InvalidFunctionId {
                    id: func_id,
                    function_count: ctx.file.functions.len(),
                })?;
            let length = u16::try_from(target_fn.explicit_param_count()).unwrap_or(u16::MAX);
            let env_v = ctx.read_reg(env);
            let env_base = if ctx.backend.is_const_undefined(env_v) {
                EnvBase::Current
            } else {
                EnvBase::Value(env_v)
            };
            let def = ctx.emit_val(Op::DefineFunc {
                body: FuncId::new(func_id.0),
                env: env_base,
                captures: Vec::new(),
                length,
            });
            let cls = ctx.emit_val(Op::AllocClosure { func: def });
            if !ctx.backend.is_const_undefined(env_v) {
                ctx.closure_envs.insert(cls, env_v);
            }
            if matches!(op, HbcOp::CreateGeneratorClosure { .. })
                && ctx
                    .prescan
                    .is_async_gen_wrapper
                    .get(func_id.0 as usize)
                    .copied()
                    == Some(true)
            {
                ctx.async_wrapper_closures.insert(cls);
            }
            ctx.write_reg(dst, cls);
        }

        _ => unreachable!("dispatched exclusively to prop_env"),
    }

    Ok(())
}

fn decode_v1_pairs<B: HbcLiftBackend>(
    ctx: &FnLiftCtx<'_, B>,
    shape_id: ShapeId,
    val_buf_idx: u32,
) -> Result<Vec<(SldValue, SldValue)>, LiftError> {
    ctx.file
        .decode_v1_object_literal(shape_id, val_buf_idx)
        .map_err(|e| LiftError::InvalidSldLiteral {
            func_id: ctx.func.id,
            pc: ctx.cur_pc,
            detail: e.to_string(),
        })
}

fn intern_object_literal_shape<B: HbcLiftBackend>(
    ctx: &mut FnLiftCtx<'_, B>,
    pairs: &[(SldValue, SldValue)],
) -> Result<ConstId, LiftError> {
    let mut keys = Vec::with_capacity(pairs.len());
    let mut values = Vec::with_capacity(pairs.len());
    for &(k, v) in pairs {
        if matches!(k, SldValue::PrivateName) {
            continue;
        }
        keys.push(ctx.backend.intern_sld_value(k)?);
        values.push(ctx.backend.intern_sld_value(v)?);
    }
    Ok(ctx
        .backend
        .intern_const(Const::ObjectLiteral { keys, values }))
}

fn emit_outer_func_env<B: HbcLiftBackend>(ctx: &mut FnLiftCtx<'_, B>, dst: Reg, decl_slots: u16) {
    let entry_env = ctx
        .entry_env
        .expect("entry_env allocated when has_env_ops is true");
    let v = if let Some((num_vars, scope_names)) = ctx
        .dbg_ctx
        .intern_outer_scope_names(decl_slots, ctx.backend)
    {
        ctx.outer_scope_names_cid = Some(scope_names);
        ctx.emit_val(Op::NewLexEnvWithName {
            parent: EnvBase::Value(entry_env),
            num_vars,
            scope_names,
        })
    } else {
        ctx.emit_val(Op::NewLexEnv {
            parent: EnvBase::Value(entry_env),
            num_vars: decl_slots,
            kind: LexEnvKind::Plain,
        })
    };
    ctx.write_reg(dst, v);
}

fn emit_own_by_index<B: HbcLiftBackend>(
    ctx: &mut FnLiftCtx<'_, B>,
    obj: Reg,
    value: Reg,
    index: u32,
) {
    let object = ctx.read_reg(obj);
    let val = ctx.read_reg(value);
    ctx.fresh_plain_objects.remove(&object);
    ctx.invalidate_tracked_obj(val);
    let idx_cid = if index <= i32::MAX as u32 {
        ctx.backend.intern_const(Const::Int32(index))
    } else {
        ctx.backend
            .intern_const(Const::Number(f64::from(index).to_bits()))
    };
    if let Some(keys) = ctx.null_proto_key_sets.get_mut(&object) {
        keys.push(TrackedExclKey::Const(idx_cid));
    }
    let idx_val = ctx.emit_const_val(idx_cid);
    ctx.emit(Op::StoreOwnPropIdx {
        object,
        index: idx_val,
        value: val,
        kind: OwnStoreKind::OwnProp,
    });
}

fn emit_own_by_val<B: HbcLiftBackend>(
    ctx: &mut FnLiftCtx<'_, B>,
    obj: Reg,
    value: Reg,
    key: Reg,
    is_enumerable: bool,
) {
    let object = ctx.read_reg(obj);
    let val = ctx.read_reg(value);
    let key_v = ctx.read_reg(key);
    ctx.fresh_plain_objects.remove(&object);
    ctx.invalidate_tracked_obj(val);
    if is_enumerable {
        if let Some(keys) = ctx.null_proto_key_sets.get_mut(&object) {
            keys.push(TrackedExclKey::Dynamic {
                def_bb: ctx.cur_bb,
                val: key_v,
            });
        }
        ctx.emit(Op::StoreOwnPropDyn {
            object,
            key: key_v,
            value: val,
            kind: OwnStoreKind::OwnProp,
        });
    } else {
        ctx.null_proto_key_sets.remove(&object);
        emit_define_non_enum_by_val(ctx, object, key_v, val);
    }
}

fn emit_define_non_enum_by_val<B: HbcLiftBackend>(
    ctx: &mut FnLiftCtx<'_, B>,
    object: ValueId,
    key_v: ValueId,
    val: ValueId,
) {
    let common = ctx.backend.base().common;
    let wk = ctx.backend.base().wk;
    let desc = ctx.emit_val(Op::AllocObject {
        shape: common.non_enum_desc_shape,
    });
    ctx.emit(Op::StoreOwnPropName {
        object: desc,
        name: wk.value,
        value: val,
        kind: OwnStoreKind::OwnProp,
    });
    let obj_ctor = ctx.emit_val(Op::TryGetGlobal {
        name: wk.object_ctor,
        default: None,
    });
    let def_fn = ctx.emit_val(Op::LoadProp {
        object: obj_ctor,
        name: wk.define_property,
    });
    let _ = ctx.emit_val(Op::Call {
        callee: def_fn,
        this: Some(obj_ctor),
        args: vec![object, key_v, desc],
        kind: CallKind::Dynamic,
    });
}

fn emit_put_own_by_slot_idx<B: HbcLiftBackend>(
    ctx: &mut FnLiftCtx<'_, B>,
    object: ValueId,
    val: ValueId,
    slot_idx: u32,
) -> Result<(), LiftError> {
    let (shape_opt, saw_unsealed) = ctx.resolve_obj_shape(object);
    if let Some(sid) = shape_opt
        && let Some(key_sld) = ctx.shape_keys(sid)?.get(slot_idx as usize).copied()
    {
        match key_sld {
            SldValue::String(str_id) => {
                let name = ctx.backend.base().sym_of_str_id(str_id)?;
                ctx.emit(Op::StoreOwnPropName {
                    object,
                    name,
                    value: val,
                    kind: OwnStoreKind::OwnProp,
                });
                return Ok(());
            }
            SldValue::Integer(idx) if idx >= 0 => {
                let idx_cid = ctx.backend.intern_const(Const::Int32(idx as u32));
                let idx_v = ctx.emit_const_val(idx_cid);
                ctx.emit(Op::StoreOwnPropIdx {
                    object,
                    index: idx_v,
                    value: val,
                    kind: OwnStoreKind::OwnProp,
                });
                return Ok(());
            }
            SldValue::PrivateName => {}
            other => {
                let k_cid = ctx.backend.intern_sld_value(other)?;
                let k_v = ctx.emit_const_val(k_cid);
                ctx.emit(Op::StoreOwnPropDyn {
                    object,
                    key: k_v,
                    value: val,
                    kind: OwnStoreKind::OwnProp,
                });
                return Ok(());
            }
        }
    }

    let fb_sym = ctx.backend.intern_str(&format!("__erek_slot_{slot_idx}"));
    let (inst_id, _) = ctx.emit(Op::StoreOwnPropName {
        object,
        name: fb_sym,
        value: val,
        kind: OwnStoreKind::OwnProp,
    });
    if shape_opt.is_none() && saw_unsealed {
        ctx.deferred_slot_ops.push(DeferredSlotOp {
            inst_id,
            obj_val: object,
            slot_idx,
            val_opt: Some(val),
        });
    }
    Ok(())
}

fn emit_get_own_by_slot_idx<B: HbcLiftBackend>(
    ctx: &mut FnLiftCtx<'_, B>,
    object: ValueId,
    slot_idx: u32,
) -> Result<ValueId, LiftError> {
    let (shape_opt, saw_unsealed) = ctx.resolve_obj_shape(object);
    if let Some(sid) = shape_opt
        && let Some(key_sld) = ctx.shape_keys(sid)?.get(slot_idx as usize).copied()
    {
        match key_sld {
            SldValue::String(str_id) => {
                let name = ctx.backend.base().sym_of_str_id(str_id)?;
                return Ok(ctx.emit_val(Op::LoadProp { object, name }));
            }
            SldValue::Integer(idx) if idx >= 0 => {
                let idx_cid = ctx.backend.intern_const(Const::Int32(idx as u32));
                let idx_v = ctx.emit_const_val(idx_cid);
                return Ok(ctx.emit_val(Op::LoadPropDyn { object, key: idx_v }));
            }
            SldValue::PrivateName => {}
            other => {
                let k_cid = ctx.backend.intern_sld_value(other)?;
                let k_v = ctx.emit_const_val(k_cid);
                return Ok(ctx.emit_val(Op::LoadPropDyn { object, key: k_v }));
            }
        }
    }

    let fb_sym = ctx.backend.intern_str(&format!("__erek_slot_{slot_idx}"));
    let (inst_id, Some(res)) = ctx.emit(Op::LoadProp {
        object,
        name: fb_sym,
    }) else {
        unreachable!("LoadProp produces a ValueId");
    };
    if shape_opt.is_none() && saw_unsealed {
        ctx.deferred_slot_ops.push(DeferredSlotOp {
            inst_id,
            obj_val: object,
            slot_idx,
            val_opt: None,
        });
    }
    Ok(res)
}
