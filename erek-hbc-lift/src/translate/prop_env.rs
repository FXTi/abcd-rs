//! Object/array allocation (including `SLD` literal buffers), global/property
//! loads & stores, lexical environments (`ADR-26` §3), and closure allocation.

use erek_hbc_isa::HbcOp;
use erek_ir::{CallKind, Const, ConstId, EnvBase, FuncId, LexEnvKind, Op, OwnStoreKind, ValueId};

use crate::backend::HbcLiftBackend;
use crate::error::LiftError;

use super::FnLiftCtx;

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
        // ── Object & Array Allocation ───────────────────────────────────────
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
            let mut keys = Vec::with_capacity(pairs.len());
            let mut values = Vec::with_capacity(pairs.len());
            for (k, v) in pairs {
                keys.push(ctx.backend.intern_sld_value(k)?);
                values.push(ctx.backend.intern_sld_value(v)?);
            }
            let shape = ctx
                .backend
                .intern_const(Const::ObjectLiteral { keys, values });
            let obj = ctx.emit_val(Op::AllocObject { shape });
            ctx.write_reg(dst, obj);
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
        HbcOp::NewArray { dst, size } => {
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

        // ── Global Object & Property Access ─────────────────────────────────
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
        HbcOp::GetById {
            dst, obj, name_id, ..
        } => {
            let name = ctx.backend.base().sym_of_str_id(name_id)?;
            let object = ctx.read_reg(obj);
            let res = ctx.emit_val(Op::LoadProp { object, name });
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
        HbcOp::PutNewOwnById {
            obj,
            value,
            name_id,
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
        HbcOp::PutOwnByIndex { obj, value, index } => {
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
        HbcOp::PutOwnByVal {
            obj,
            value,
            key,
            is_enumerable,
        } => {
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
        HbcOp::GetByVal { dst, obj, key } => {
            let object = ctx.read_reg(obj);
            let key_v = ctx.read_reg(key);
            let res = ctx.emit_val(Op::LoadPropDyn { object, key: key_v });
            ctx.write_reg(dst, res);
        }
        HbcOp::PutByVal { obj, key, value } => {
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
        HbcOp::DelByVal { dst, obj, key } => {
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
        HbcOp::GetEnvironment { dst, depth } => {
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
        HbcOp::CreateEnvironment { dst } => {
            let entry_env = ctx
                .entry_env
                .expect("entry_env allocated when has_env_ops is true");
            let decl_slots = u16::try_from(ctx.func.environment_size)
                .unwrap_or(u16::MAX)
                .max(ctx.facts.min_env_slots);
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
        HbcOp::CreateInnerEnvironment { dst, parent, size } => {
            let parent_v = ctx.read_reg(parent);
            let parent_base = if ctx.backend.is_const_undefined(parent_v) {
                EnvBase::Current
            } else {
                EnvBase::Value(parent_v)
            };
            let min_slots = u16::try_from(size).unwrap_or(u16::MAX);
            let cur_off = ctx.func.instructions[ctx.cur_pc].byte_offset;
            let v = if let Some((num_vars, scope_names)) =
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
            };
            ctx.write_reg(dst, v);
        }
        HbcOp::LoadFromEnvironment { dst, env, slot } => {
            let env_v = ctx.read_reg(env);
            let v = ctx.emit_val(Op::GetLexVar {
                env: EnvBase::Value(env_v),
                level: 0,
                slot,
                kind: LexEnvKind::Plain,
            });
            ctx.write_reg(dst, v);
        }
        HbcOp::StoreToEnvironment { env, slot, value }
        | HbcOp::StoreNPToEnvironment { env, slot, value } => {
            let env_v = ctx.read_reg(env);
            let val_v = ctx.read_reg(value);
            ctx.invalidate_tracked_obj(val_v);
            ctx.emit(Op::PutLexVar {
                env: EnvBase::Value(env_v),
                level: 0,
                slot,
                value: val_v,
                kind: LexEnvKind::Plain,
            });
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
