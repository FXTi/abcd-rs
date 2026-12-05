//! Property accessors, own-property/spread helpers, `GetTemplateObject`,
//! lexical scope chains (`EnvBase::Value` & `EnvBase::Current`), globals,
//! CommonJS/ESM module slots, and `super` property access (`v99`).

use erek_hbc::isa::{HbcBuiltin, HbcOp, Reg};
use erek_ir::{
    Const, EnvBase, LexEnvKind, Module, ModuleVarKind, Op, OwnStoreKind, PropKey, SuperKey, Sym,
    ValueDef, ValueId,
};

use crate::lower::error::LowerError;
use crate::lower::pool::parse_ecma_array_index;
use crate::lower::regalloc::ISEL_SCRATCH_REGS;

use super::IselCtx;

fn emit_u32_key_reg8(ctx: &mut IselCtx<'_, '_>, idx: u32, dst8: Reg) {
    if idx == 0 {
        ctx.emit(HbcOp::LoadConstZero { dst: dst8 });
    } else if let Ok(i32_v) = i32::try_from(idx) {
        ctx.emit(HbcOp::LoadConstInt {
            dst: dst8,
            value: i32_v,
        });
    } else {
        ctx.emit(HbcOp::LoadConstDouble {
            dst: dst8,
            raw_bits: f64::from(idx).to_bits(),
        });
    }
}

pub(super) fn lower_load_prop(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    object: ValueId,
    name: Sym,
) -> Result<(), LowerError> {
    let obj_r = ctx.read_reg8(object, 1)?;
    if let Some(idx) = ctx.module.sym.as_str(name).and_then(parse_ecma_array_index) {
        if let Ok(idx8) = u8::try_from(idx) {
            let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
            ctx.emit(HbcOp::GetByIndex {
                dst: dst8,
                obj: obj_r,
                index: idx8,
            });
            ctx.finish_dst(wb, dst8);
            return Ok(());
        }
        let s_key = ISEL_SCRATCH_REGS[2];
        emit_u32_key_reg8(ctx, idx, s_key);
        let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
        ctx.emit(HbcOp::GetByVal {
            dst: dst8,
            obj: obj_r,
            key: s_key,
        });
        ctx.finish_dst(wb, dst8);
        return Ok(());
    }

    let name_id = ctx.pool.intern_sym(ctx.module, name, true);
    let cache_idx = ctx.alloc_read_ic();
    let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
    ctx.emit(HbcOp::GetById {
        dst: dst8,
        obj: obj_r,
        cache_idx,
        name_id,
    });
    ctx.finish_dst(wb, dst8);
    Ok(())
}

pub(super) fn lower_store_prop(
    ctx: &mut IselCtx<'_, '_>,
    object: ValueId,
    name: Sym,
    value: ValueId,
) -> Result<(), LowerError> {
    let obj_r = ctx.read_reg8(object, 1)?;
    let val_r = ctx.read_reg8(value, 2)?;
    if let Some(idx) = ctx.module.sym.as_str(name).and_then(parse_ecma_array_index) {
        let s_key = ISEL_SCRATCH_REGS[3];
        emit_u32_key_reg8(ctx, idx, s_key);
        if ctx.is_strict {
            ctx.emit(HbcOp::PutByValStrict {
                obj: obj_r,
                key: s_key,
                value: val_r,
            });
        } else {
            ctx.emit(HbcOp::PutByValLoose {
                obj: obj_r,
                key: s_key,
                value: val_r,
            });
        }
        return Ok(());
    }

    let name_id = ctx.pool.intern_sym(ctx.module, name, true);
    let cache_idx = ctx.alloc_write_ic();
    if ctx.is_strict {
        ctx.emit(HbcOp::PutByIdStrict {
            obj: obj_r,
            value: val_r,
            cache_idx,
            name_id,
        });
    } else {
        ctx.emit(HbcOp::PutByIdLoose {
            obj: obj_r,
            value: val_r,
            cache_idx,
            name_id,
        });
    }
    Ok(())
}

pub(super) fn lower_load_prop_dyn(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    object: ValueId,
    key: ValueId,
) -> Result<(), LowerError> {
    if let Some(idx) = ctx.const_u32_of_val(key)
        && let Ok(idx8) = u8::try_from(idx)
    {
        let obj_r = ctx.read_reg8(object, 1)?;
        let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
        ctx.emit(HbcOp::GetByIndex {
            dst: dst8,
            obj: obj_r,
            index: idx8,
        });
        ctx.finish_dst(wb, dst8);
        return Ok(());
    }
    let obj_r = ctx.read_reg8(object, 1)?;
    let key_r = ctx.read_reg8(key, 2)?;
    let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
    ctx.emit(HbcOp::GetByVal {
        dst: dst8,
        obj: obj_r,
        key: key_r,
    });
    ctx.finish_dst(wb, dst8);
    Ok(())
}

pub(super) fn lower_store_prop_dyn(
    ctx: &mut IselCtx<'_, '_>,
    object: ValueId,
    key: ValueId,
    value: ValueId,
) -> Result<(), LowerError> {
    let obj_r = ctx.read_reg8(object, 1)?;
    let key_r = ctx.read_reg8(key, 2)?;
    let val_r = ctx.read_reg8(value, 3)?;
    if ctx.is_strict {
        ctx.emit(HbcOp::PutByValStrict {
            obj: obj_r,
            key: key_r,
            value: val_r,
        });
    } else {
        ctx.emit(HbcOp::PutByValLoose {
            obj: obj_r,
            key: key_r,
            value: val_r,
        });
    }
    Ok(())
}

pub(super) fn lower_store_own_prop_name(
    ctx: &mut IselCtx<'_, '_>,
    object: ValueId,
    name: Sym,
    value: ValueId,
    kind: OwnStoreKind,
) -> Result<(), LowerError> {
    // Elide lifted `HermesBuiltinInitRegexNamedGroups` `"groups"` own-define on runtime `RegExp`s.
    if kind == OwnStoreKind::DefineProperty
        && ctx.regexp_vals.contains(&object)
        && ctx.module.sym.as_str(name) == Some("groups")
    {
        let _ = ctx.reg_of(object)?;
        let _ = ctx.reg_of(value)?;
        return Ok(());
    }

    let obj_r = ctx.read_reg8(object, 1)?;
    let val_r = ctx.read_reg8(value, 2)?;

    if kind == OwnStoreKind::OwnPropWithNameSet {
        let name_str_id = ctx.pool.intern_sym(ctx.module, name, false);
        let s_name = ISEL_SCRATCH_REGS[3];
        let s_zero = ISEL_SCRATCH_REGS[4];
        ctx.emit(HbcOp::LoadConstString {
            dst: s_name,
            str_id: name_str_id,
        });
        ctx.emit(HbcOp::LoadConstZero { dst: s_zero });
        ctx.emit_call_builtin_regs(
            None,
            HbcBuiltin::HermesBuiltinSetFunctionName,
            &[val_r, s_name, s_zero],
            0,
        )?;
    }

    if kind == OwnStoreKind::DefineProperty {
        let name_str_id = ctx.pool.intern_sym(ctx.module, name, false);
        let s_key = ISEL_SCRATCH_REGS[3];
        ctx.emit(HbcOp::LoadConstString {
            dst: s_key,
            str_id: name_str_id,
        });
        ctx.emit(HbcOp::DefineOwnByVal {
            obj: obj_r,
            value: val_r,
            key: s_key,
            enumerable: 0,
        });
        return Ok(());
    }

    if let Some(idx) = ctx.module.sym.as_str(name).and_then(parse_ecma_array_index) {
        ctx.emit(HbcOp::DefineOwnByIndex {
            obj: obj_r,
            value: val_r,
            index: idx,
        });
        return Ok(());
    }

    let name_id = ctx.pool.intern_sym(ctx.module, name, true);
    let cache_idx = ctx.alloc_write_ic();
    ctx.emit(HbcOp::DefineOwnById {
        obj: obj_r,
        value: val_r,
        cache_idx,
        name_id,
    });
    Ok(())
}
pub(super) fn lower_store_own_prop_dyn(
    ctx: &mut IselCtx<'_, '_>,
    object: ValueId,
    key: ValueId,
    value: ValueId,
    kind: OwnStoreKind,
) -> Result<(), LowerError> {
    let obj_r = ctx.read_reg8(object, 1)?;
    let key_in = ctx.read_reg8(key, 2)?;
    let val_r = ctx.read_reg8(value, 3)?;
    let eff_key = if kind == OwnStoreKind::OwnPropWithNameSet {
        let s_pk = ISEL_SCRATCH_REGS[2];
        let s_zero = ISEL_SCRATCH_REGS[4];
        ctx.emit(HbcOp::ToPropertyKey {
            dst: s_pk,
            src: key_in,
        });
        ctx.emit(HbcOp::LoadConstZero { dst: s_zero });
        ctx.emit_call_builtin_regs(
            None,
            HbcBuiltin::HermesBuiltinSetFunctionName,
            &[val_r, s_pk, s_zero],
            0,
        )?;
        s_pk
    } else {
        key_in
    };
    let enumerable = u8::from(kind != OwnStoreKind::DefineProperty);
    ctx.emit(HbcOp::DefineOwnByVal {
        obj: obj_r,
        value: val_r,
        key: eff_key,
        enumerable,
    });
    Ok(())
}

pub(super) fn lower_store_own_prop_idx(
    ctx: &mut IselCtx<'_, '_>,
    object: ValueId,
    index: ValueId,
    value: ValueId,
    kind: OwnStoreKind,
) -> Result<(), LowerError> {
    if kind != OwnStoreKind::DefineProperty
        && let Some(idx32) = ctx.const_u32_of_val(index)
    {
        let obj_r = ctx.read_reg8(object, 1)?;
        let val_r = ctx.read_reg8(value, 2)?;
        ctx.emit(HbcOp::DefineOwnByIndex {
            obj: obj_r,
            value: val_r,
            index: idx32,
        });
        return Ok(());
    }
    lower_store_own_prop_dyn(ctx, object, index, value, kind)
}

pub(super) fn lower_define_method(
    ctx: &mut IselCtx<'_, '_>,
    object: ValueId,
    name: Sym,
    func: ValueId,
    _length: u16,
) -> Result<(), LowerError> {
    let obj_r = ctx.read_reg8(object, 1)?;
    let fn_r = ctx.read_reg8(func, 2)?;
    if let Some((_, _, mfid, _)) = super::trace_closure_def(ctx.module, func)
        && ctx.has_home_obj(mfid)
    {
        let s_env = ISEL_SCRATCH_REGS[4];
        ctx.emit(HbcOp::GetClosureEnvironment {
            dst: s_env,
            closure: fn_r,
        });
        ctx.emit(HbcOp::StoreToEnvironment {
            env: s_env,
            slot: 1,
            value: obj_r,
        });
    }
    let name_str_id = ctx.pool.intern_sym(ctx.module, name, false);
    let s_key = ISEL_SCRATCH_REGS[3];
    ctx.emit(HbcOp::LoadConstString {
        dst: s_key,
        str_id: name_str_id,
    });
    ctx.emit(HbcOp::DefineOwnByVal {
        obj: obj_r,
        value: fn_r,
        key: s_key,
        enumerable: 0,
    });
    Ok(())
}

pub(super) fn lower_delete_prop(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    object: ValueId,
    key: ValueId,
) -> Result<(), LowerError> {
    let obj_r = ctx.read_reg8(object, 1)?;
    let key_r = ctx.read_reg8(key, 2)?;
    let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
    ctx.emit(HbcOp::DelByValV98 {
        dst: dst8,
        obj: obj_r,
        key: key_r,
        is_strict: u8::from(ctx.is_strict),
    });
    ctx.finish_dst(wb, dst8);
    Ok(())
}

pub(super) fn lower_test_prop(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    object: ValueId,
    key: PropKey,
) -> Result<(), LowerError> {
    let obj_r = ctx.read_reg8(object, 1)?;
    let key_r = match key {
        PropKey::Name(sym) => {
            let sid = ctx.pool.intern_sym(ctx.module, sym, false);
            let s_k = ISEL_SCRATCH_REGS[2];
            ctx.emit(HbcOp::LoadConstString {
                dst: s_k,
                str_id: sid,
            });
            s_k
        }
        PropKey::Index(v) | PropKey::Dynamic(v) => ctx.read_reg8(v, 2)?,
    };
    let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
    ctx.emit(HbcOp::IsIn {
        dst: dst8,
        lhs: key_r,
        rhs: obj_r,
    });
    ctx.finish_dst(wb, dst8);
    Ok(())
}

pub(super) fn lower_copy_data_props(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    dst: ValueId,
    src: ValueId,
) -> Result<(), LowerError> {
    let dst_r = ctx.read_reg8(dst, 1)?;
    let src_r = ctx.read_reg8(src, 2)?;
    ctx.emit_call_builtin_regs(
        res,
        HbcBuiltin::HermesBuiltinCopyDataProperties,
        &[dst_r, src_r],
        0,
    )
}

pub(super) fn lower_set_object_with_proto(
    ctx: &mut IselCtx<'_, '_>,
    proto: ValueId,
    obj: ValueId,
) -> Result<(), LowerError> {
    let obj_r = ctx.read_reg8(obj, 1)?;
    let proto_r = ctx.read_reg8(proto, 2)?;
    ctx.emit_call_builtin_regs(
        None,
        HbcBuiltin::HermesBuiltinSilentSetPrototypeOf,
        &[obj_r, proto_r],
        0,
    )
}

pub(super) fn lower_array_spread(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    dst: ValueId,
    index: ValueId,
    src: ValueId,
) -> Result<(), LowerError> {
    let dst_r = ctx.read_reg8(dst, 1)?;
    let src_r = ctx.read_reg8(src, 2)?;
    let idx_r = ctx.read_reg8(index, 3)?;
    ctx.emit_call_builtin_regs(
        res,
        HbcBuiltin::HermesBuiltinArraySpread,
        &[dst_r, src_r, idx_r],
        0,
    )
}

pub(super) fn lower_create_object_excluded_keys(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    obj: ValueId,
    keys: &[ValueId],
) -> Result<(), LowerError> {
    let s_excl = ISEL_SCRATCH_REGS[1];
    let s_tmp = ISEL_SCRATCH_REGS[2];
    ctx.emit(HbcOp::LoadConstNull { dst: s_tmp });
    ctx.emit(HbcOp::NewObjectWithParent {
        dst: s_excl,
        parent: s_tmp,
    });
    for &k_val in keys {
        let k_r = ctx.read_reg8(k_val, 3)?;
        ctx.emit(HbcOp::LoadConstZero { dst: s_tmp });
        ctx.emit(HbcOp::DefineOwnByVal {
            obj: s_excl,
            value: s_tmp,
            key: k_r,
            enumerable: 1,
        });
    }
    let s_target = ISEL_SCRATCH_REGS[2];
    ctx.emit(HbcOp::NewObject { dst: s_target });
    ctx.stage_call_arg(1, s_target)?;
    ctx.stage_call_val(2, obj)?;
    ctx.stage_call_arg(3, s_excl)?;
    let b_idx = ctx.builtin_idx(HbcBuiltin::HermesBuiltinCopyDataProperties)?;
    let s_out = ISEL_SCRATCH_REGS[0];
    ctx.emit(HbcOp::CallBuiltin {
        dst: s_out,
        builtin_idx: b_idx,
        argc: 4,
    });
    ctx.write_result_reg(res, s_out)
}

pub(super) fn lower_define_getter_setter(
    ctx: &mut IselCtx<'_, '_>,
    obj: ValueId,
    key: ValueId,
    getter: ValueId,
    setter: ValueId,
    _set_name: ValueId,
) -> Result<(), LowerError> {
    let obj_r = ctx.read_reg8(obj, 1)?;
    for acc in [getter, setter] {
        if let Some((_, _, afid, _)) = super::trace_closure_def(ctx.module, acc)
            && ctx.has_home_obj(afid)
        {
            let acc_r = ctx.read_reg8(acc, 2)?;
            let s_env = ISEL_SCRATCH_REGS[0];
            ctx.emit(HbcOp::GetClosureEnvironment {
                dst: s_env,
                closure: acc_r,
            });
            ctx.emit(HbcOp::StoreToEnvironment {
                env: s_env,
                slot: 1,
                value: obj_r,
            });
        }
    }
    let key_r = ctx.read_reg8(key, 2)?;
    let get_r = ctx.read_reg8(getter, 3)?;
    let set_r = ctx.read_reg8(setter, 4)?;
    ctx.emit(HbcOp::DefineOwnGetterSetterByVal {
        obj: obj_r,
        key: key_r,
        getter: get_r,
        setter: set_r,
        enumerable: 1,
    });
    Ok(())
}
/// Return the element count `N` when `literal` is a `[raw_arr, cooked_arr]` template pair
/// (`crate::lift` `build_dense_array` or `Const::ArrayLiteral`), reading only `literal` at
/// runtime so register liveness is strictly respected.
fn extract_template_pair_len(module: &Module, literal: ValueId) -> Option<usize> {
    if let Some(Const::ArrayLiteral(top)) = module.value(literal).and_then(|v| match v.def {
        ValueDef::Const(cid) => module.consts.get(cid),
        ValueDef::Inst(iid) => match &module.inst(iid)?.op {
            Op::LoadConst(cid) => module.consts.get(*cid),
            Op::AllocArray { shape: Some(cid) } => module.consts.get(*cid),
            _ => None,
        },
        _ => None,
    }) && top.len() == 2
        && let (Some(Const::ArrayLiteral(raw)), Some(Const::ArrayLiteral(cooked))) =
            (module.consts.get(top[0]), module.consts.get(top[1]))
        && raw.len() == cooked.len()
    {
        return Some(raw.len());
    }

    let ValueDef::Inst(pair_iid) = module.value(literal)?.def else {
        return None;
    };
    let pair_inst = module.inst(pair_iid)?;
    if !matches!(pair_inst.op, Op::AllocArray { shape: None }) {
        return None;
    }
    let blk = module.block(pair_inst.block)?;
    let collect_dense_elems = |arr_val: ValueId| -> Vec<ValueId> {
        let mut map: std::collections::BTreeMap<u32, ValueId> = std::collections::BTreeMap::new();
        for &iid in &blk.insts {
            if let Some(inst) = module.inst(iid)
                && let Op::StoreOwnPropIdx {
                    object,
                    index,
                    value,
                    ..
                } = inst.op
                && object == arr_val
            {
                let idx_opt = match module.value(index).map(|v| v.def) {
                    Some(ValueDef::Const(cid)) => match module.consts.get(cid) {
                        Some(Const::Int32(u)) => Some(*u),
                        _ => None,
                    },
                    Some(ValueDef::Inst(ciid)) => match module.inst(ciid).map(|i| &i.op) {
                        Some(Op::LoadConst(cid)) => match module.consts.get(*cid) {
                            Some(Const::Int32(u)) => Some(*u),
                            _ => None,
                        },
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(idx) = idx_opt {
                    map.insert(idx, value);
                }
            }
        }
        let n = map.len();
        let mut out = Vec::with_capacity(n);
        for i in 0..(n as u32) {
            let Some(&v) = map.get(&i) else {
                return Vec::new();
            };
            out.push(v);
        }
        out
    };

    let top = collect_dense_elems(literal);
    if top.len() != 2 {
        return None;
    }
    let raw = collect_dense_elems(top[0]);
    let cooked = collect_dense_elems(top[1]);
    if raw.len() != cooked.len() {
        return None;
    }
    Some(raw.len())
}

pub(super) fn estimate_template_strings_argc(module: &Module, literal: ValueId) -> u32 {
    if let Some(n) = extract_template_pair_len(module, literal) {
        (3 + n * 2) as u32
    } else {
        0
    }
}

pub(super) fn lower_get_template_object(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    literal: ValueId,
) -> Result<(), LowerError> {
    if let Some(n) = extract_template_pair_len(ctx.module, literal) {
        let lit_r = ctx.read_reg8(literal, 1)?;
        let s_raw = ISEL_SCRATCH_REGS[2];
        let s_cooked = ISEL_SCRATCH_REGS[3];
        let s_tmp = ISEL_SCRATCH_REGS[4];

        ctx.emit(HbcOp::GetByIndex {
            dst: s_raw,
            obj: lit_r,
            index: 0,
        });
        ctx.emit(HbcOp::GetByIndex {
            dst: s_cooked,
            obj: lit_r,
            index: 1,
        });

        let site_id = *ctx.next_template_id;
        *ctx.next_template_id = ctx.next_template_id.wrapping_add(1);
        emit_u32_key_reg8(ctx, site_id, s_tmp);
        ctx.stage_call_arg(1, s_tmp)?;
        ctx.emit(HbcOp::LoadConstFalse { dst: s_tmp });
        ctx.stage_call_arg(2, s_tmp)?;

        let mut k = 3u32;
        for arr_reg in [s_raw, s_cooked] {
            for idx in 0..n {
                if let Ok(idx8) = u8::try_from(idx) {
                    ctx.emit(HbcOp::GetByIndex {
                        dst: s_tmp,
                        obj: arr_reg,
                        index: idx8,
                    });
                } else {
                    emit_u32_key_reg8(ctx, idx as u32, s_tmp);
                    ctx.emit(HbcOp::GetByVal {
                        dst: s_tmp,
                        obj: arr_reg,
                        key: s_tmp,
                    });
                }
                ctx.stage_call_arg(k, s_tmp)?;
                k += 1;
            }
        }

        let b_idx = ctx.builtin_idx(HbcBuiltin::HermesBuiltinGetTemplateObject)?;
        let s_out = ISEL_SCRATCH_REGS[0];
        ctx.emit(HbcOp::CallBuiltin {
            dst: s_out,
            builtin_idx: b_idx,
            argc: k,
        });
        return ctx.write_result_reg(res, s_out);
    }

    let lit_r = ctx.read_reg8(literal, 1)?;
    ctx.write_result_reg(res, lit_r)
}

/// Resolve `env` + `level` outward hops into a `Reg8` (`<= 255`).
pub(super) fn resolve_env_at_level_reg8(
    ctx: &mut IselCtx<'_, '_>,
    env: EnvBase,
    level: u16,
    scratch_slot: usize,
) -> Result<Reg, LowerError> {
    let s = ISEL_SCRATCH_REGS[scratch_slot];
    match env {
        EnvBase::Value(v) => {
            let base = ctx.read_reg8(v, scratch_slot)?;
            if level == 0 {
                return Ok(base);
            }
            let mut cur = base;
            let mut rem = level;
            while rem > 0 {
                let step = rem.min(255) as u8;
                ctx.emit(HbcOp::GetEnvironmentV98 {
                    dst: s,
                    env: cur,
                    level: step,
                });
                cur = s;
                rem -= u16::from(step);
            }
            Ok(s)
        }
        EnvBase::Current => {
            if let Some(ce) = ctx.alloc.cur_env_reg {
                if level == 0 {
                    return Ok(ce);
                }
                let mut cur = ce;
                let mut rem = level;
                while rem > 0 {
                    let step = rem.min(255) as u8;
                    ctx.emit(HbcOp::GetEnvironmentV98 {
                        dst: s,
                        env: cur,
                        level: step,
                    });
                    cur = s;
                    rem -= u16::from(step);
                }
                return Ok(s);
            }
            if ctx.is_root {
                if level > 0 {
                    return Err(LowerError::UnsupportedInstruction {
                        func: ctx.func_id,
                        message: format!(
                            "EnvBase::Current hop level {level} in root function without enclosing scope"
                        ),
                    });
                }
                ctx.emit(HbcOp::CreateTopLevelEnvironment { dst: s, size: 0 });
                return Ok(s);
            }
            if let Ok(lvl8) = u8::try_from(level) {
                ctx.emit(HbcOp::GetParentEnvironment {
                    dst: s,
                    level: lvl8,
                });
            } else {
                ctx.emit(HbcOp::GetParentEnvironment { dst: s, level: 255 });
                let mut rem = level - 255;
                while rem > 0 {
                    let step = rem.min(255) as u8;
                    ctx.emit(HbcOp::GetEnvironmentV98 {
                        dst: s,
                        env: s,
                        level: step,
                    });
                    rem -= u16::from(step);
                }
            }
            Ok(s)
        }
    }
}

pub(super) fn lower_new_lex_env(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    parent: EnvBase,
    num_vars: u16,
    _kind: LexEnvKind,
) -> Result<(), LowerError> {
    let size = u32::from(num_vars);
    let s_out = ISEL_SCRATCH_REGS[0];
    match parent {
        EnvBase::Value(pv) => {
            if matches!(ctx.const_of_val(pv), Some(Const::Undefined)) {
                ctx.emit(HbcOp::CreateTopLevelEnvironment { dst: s_out, size });
            } else {
                let p_r = ctx.read_reg8(pv, 1)?;
                ctx.emit(HbcOp::CreateEnvironmentV98 {
                    dst: s_out,
                    parent_env: p_r,
                    size,
                });
            }
        }
        EnvBase::Current => {
            if let Some(ce) = ctx.alloc.cur_env_reg {
                ctx.emit(HbcOp::CreateEnvironmentV98 {
                    dst: s_out,
                    parent_env: ce,
                    size,
                });
                ctx.emit_mov(ce, s_out);
            } else if ctx.is_root {
                ctx.emit(HbcOp::CreateTopLevelEnvironment { dst: s_out, size });
            } else if let Ok(sz8) = u8::try_from(num_vars) {
                ctx.emit(HbcOp::CreateFunctionEnvironment {
                    dst: s_out,
                    size: sz8,
                });
            } else {
                let s_par = ISEL_SCRATCH_REGS[1];
                ctx.emit(HbcOp::GetParentEnvironment {
                    dst: s_par,
                    level: 0,
                });
                ctx.emit(HbcOp::CreateEnvironmentV98 {
                    dst: s_out,
                    parent_env: s_par,
                    size,
                });
            }
        }
    }
    ctx.write_result_reg(res, s_out)
}

pub(super) fn lower_pop_lex_env(ctx: &mut IselCtx<'_, '_>) -> Result<(), LowerError> {
    if let Some(ce) = ctx.alloc.cur_env_reg {
        ctx.emit(HbcOp::GetEnvironmentV98 {
            dst: ce,
            env: ce,
            level: 1,
        });
    }
    Ok(())
}

pub(super) fn lower_get_env(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    env: EnvBase,
    level: u16,
) -> Result<(), LowerError> {
    let env_r = resolve_env_at_level_reg8(ctx, env, level, 0)?;
    ctx.write_result_reg(res, env_r)
}

pub(super) fn lower_get_lex_var(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    env: EnvBase,
    level: u16,
    slot: u16,
    _kind: LexEnvKind,
) -> Result<(), LowerError> {
    if matches!(env, EnvBase::Current) && ctx.is_root && ctx.alloc.cur_env_reg.is_none() {
        return Err(LowerError::UnsupportedInstruction {
            func: ctx.func_id,
            message:
                "GetLexVar/PutLexVar on EnvBase::Current in root function without active lexical scope"
                    .into(),
        });
    }
    let env_r = resolve_env_at_level_reg8(ctx, env, level, 1)?;
    let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
    ctx.emit(HbcOp::LoadFromEnvironment {
        dst: dst8,
        env: env_r,
        slot,
    });
    ctx.finish_dst(wb, dst8);
    Ok(())
}

pub(super) fn lower_put_lex_var(
    ctx: &mut IselCtx<'_, '_>,
    env: EnvBase,
    level: u16,
    slot: u16,
    value: ValueId,
    _kind: LexEnvKind,
) -> Result<(), LowerError> {
    if matches!(env, EnvBase::Current) && ctx.is_root && ctx.alloc.cur_env_reg.is_none() {
        return Err(LowerError::UnsupportedInstruction {
            func: ctx.func_id,
            message:
                "GetLexVar/PutLexVar on EnvBase::Current in root function without active lexical scope"
                    .into(),
        });
    }
    let env_r = resolve_env_at_level_reg8(ctx, env, level, 1)?;
    let val_r = ctx.read_reg8(value, 2)?;
    ctx.emit(HbcOp::StoreToEnvironment {
        env: env_r,
        slot,
        value: val_r,
    });
    Ok(())
}
pub(super) fn lower_try_get_global(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    name: Sym,
    default: Option<ValueId>,
) -> Result<(), LowerError> {
    if let Some(def_val) = default {
        let def_r = ctx.read_reg8(def_val, 3)?;
        let s_glob = ISEL_SCRATCH_REGS[1];
        let s_key = ISEL_SCRATCH_REGS[2];
        let s_out = ISEL_SCRATCH_REGS[0];
        let l_def = ctx.alloc_sym_label();
        let l_end = ctx.alloc_sym_label();

        let key_str_id = ctx.pool.intern_sym(ctx.module, name, true);
        let ic = ctx.alloc_read_ic();
        ctx.emit(HbcOp::GetGlobalObject { dst: s_glob });
        ctx.emit(HbcOp::LoadConstString {
            dst: s_key,
            str_id: key_str_id,
        });
        ctx.emit(HbcOp::IsIn {
            dst: s_out,
            lhs: s_key,
            rhs: s_glob,
        });
        ctx.emit(HbcOp::JmpFalse {
            target: l_def,
            cond: s_out,
        });
        ctx.emit(HbcOp::GetById {
            dst: s_out,
            obj: s_glob,
            cache_idx: ic,
            name_id: key_str_id,
        });
        ctx.emit(HbcOp::Jmp { target: l_end });
        ctx.bind_internal_label(l_def);
        ctx.emit_mov(s_out, def_r);
        ctx.bind_internal_label(l_end);
        return ctx.write_result_reg(res, s_out);
    }

    let name_id = ctx.pool.intern_sym(ctx.module, name, true);
    let cache_idx = ctx.alloc_read_ic();
    let s_glob = ISEL_SCRATCH_REGS[1];
    ctx.emit(HbcOp::GetGlobalObject { dst: s_glob });
    let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
    ctx.emit(HbcOp::TryGetById {
        dst: dst8,
        obj: s_glob,
        cache_idx,
        name_id,
    });
    ctx.finish_dst(wb, dst8);
    Ok(())
}

pub(super) fn lower_store_global(
    ctx: &mut IselCtx<'_, '_>,
    name: Sym,
    value: ValueId,
) -> Result<(), LowerError> {
    let val_r = ctx.read_reg8(value, 2)?;
    let s_glob = ISEL_SCRATCH_REGS[1];
    let name_id = ctx.pool.intern_sym(ctx.module, name, true);
    let cache_idx = ctx.alloc_write_ic();
    ctx.emit(HbcOp::GetGlobalObject { dst: s_glob });
    if ctx.is_strict {
        ctx.emit(HbcOp::TryPutByIdStrict {
            obj: s_glob,
            value: val_r,
            cache_idx,
            name_id,
        });
    } else {
        ctx.emit(HbcOp::TryPutByIdLoose {
            obj: s_glob,
            value: val_r,
            cache_idx,
            name_id,
        });
    }
    Ok(())
}

pub(super) fn lower_try_store_global(
    ctx: &mut IselCtx<'_, '_>,
    name: Sym,
    value: ValueId,
) -> Result<(), LowerError> {
    let val_r = ctx.read_reg8(value, 2)?;
    let s_glob = ISEL_SCRATCH_REGS[1];
    let name_id = ctx.pool.intern_sym(ctx.module, name, true);
    let cache_idx = ctx.alloc_write_ic();
    ctx.emit(HbcOp::GetGlobalObject { dst: s_glob });
    ctx.emit(HbcOp::PutByIdLoose {
        obj: s_glob,
        value: val_r,
        cache_idx,
        name_id,
    });
    Ok(())
}

fn ensure_global_mod_table_reg8(ctx: &mut IselCtx<'_, '_>, dst_tbl: Reg) {
    let s_glob = ISEL_SCRATCH_REGS[4];
    let l_ready = ctx.alloc_sym_label();
    let tbl_name = ctx
        .pool
        .intern_str_lit(ctx.module, "__erek_module_vars", true);
    let r_ic = ctx.alloc_read_ic();
    let w_ic = ctx.alloc_write_ic();
    ctx.emit(HbcOp::GetGlobalObject { dst: s_glob });
    ctx.emit(HbcOp::GetById {
        dst: dst_tbl,
        obj: s_glob,
        cache_idx: r_ic,
        name_id: tbl_name,
    });
    ctx.emit(HbcOp::JmpTrue {
        target: l_ready,
        cond: dst_tbl,
    });
    ctx.emit(HbcOp::NewObject { dst: dst_tbl });
    ctx.emit(HbcOp::DefineOwnById {
        obj: s_glob,
        value: dst_tbl,
        cache_idx: w_ic,
        name_id: tbl_name,
    });
    ctx.bind_internal_label(l_ready);
}

pub(super) fn lower_load_module_var(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    index: u32,
    _kind: ModuleVarKind,
) -> Result<(), LowerError> {
    let s_tbl = ISEL_SCRATCH_REGS[1];
    let s_key = ISEL_SCRATCH_REGS[2];
    ensure_global_mod_table_reg8(ctx, s_tbl);
    emit_u32_key_reg8(ctx, index, s_key);
    let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
    ctx.emit(HbcOp::GetByVal {
        dst: dst8,
        obj: s_tbl,
        key: s_key,
    });
    ctx.finish_dst(wb, dst8);
    Ok(())
}

pub(super) fn lower_store_module_var(
    ctx: &mut IselCtx<'_, '_>,
    index: u32,
    value: ValueId,
) -> Result<(), LowerError> {
    let val_r = ctx.read_reg8(value, 3)?;
    let s_tbl = ISEL_SCRATCH_REGS[1];
    let s_key = ISEL_SCRATCH_REGS[2];
    ensure_global_mod_table_reg8(ctx, s_tbl);
    emit_u32_key_reg8(ctx, index, s_key);
    ctx.emit(HbcOp::PutByValLoose {
        obj: s_tbl,
        key: s_key,
        value: val_r,
    });
    Ok(())
}

pub(super) fn lower_get_module_namespace(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    _index: u32,
) -> Result<(), LowerError> {
    let s_tbl = ISEL_SCRATCH_REGS[0];
    ensure_global_mod_table_reg8(ctx, s_tbl);
    ctx.write_result_reg(res, s_tbl)
}

pub(super) fn lower_require_module(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    specifier: ValueId,
) -> Result<(), LowerError> {
    if let Some(Const::String(sym)) = ctx.const_of_val(specifier)
        && let Some(&mod_id) = ctx.info.metro_module_ids.get(sym)
    {
        let s_id = ISEL_SCRATCH_REGS[1];
        emit_u32_key_reg8(ctx, mod_id, s_id);
        return ctx.emit_call_builtin_regs(res, HbcBuiltin::HermesBuiltinRequireFast, &[s_id], 0);
    }

    let spec_r = ctx.read_reg8(specifier, 3)?;
    let req_name = ctx.pool.intern_str_lit(ctx.module, "require", true);
    let ic = ctx.alloc_read_ic();
    let s_req = ISEL_SCRATCH_REGS[1];
    let s_u = ISEL_SCRATCH_REGS[2];
    let s_out = ISEL_SCRATCH_REGS[0];
    ctx.emit(HbcOp::GetGlobalObject { dst: s_req });
    ctx.emit(HbcOp::TryGetById {
        dst: s_req,
        obj: s_req,
        cache_idx: ic,
        name_id: req_name,
    });
    ctx.emit(HbcOp::LoadConstUndefined { dst: s_u });
    ctx.emit(HbcOp::Call2 {
        dst: s_out,
        callee: s_req,
        arg0: s_u,
        arg1: spec_r,
    });
    ctx.write_result_reg(res, s_out)
}

pub(super) fn lower_dynamic_import(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    specifier: ValueId,
) -> Result<(), LowerError> {
    let spec_r = ctx.read_reg8(specifier, 3)?;
    let prom_name = ctx.pool.intern_str_lit(ctx.module, "Promise", true);
    let res_name = ctx.pool.intern_str_lit(ctx.module, "resolve", true);
    let ic1 = ctx.alloc_read_ic();
    let ic2 = ctx.alloc_read_ic();
    let s_prom = ISEL_SCRATCH_REGS[1];
    let s_fn = ISEL_SCRATCH_REGS[2];
    let s_out = ISEL_SCRATCH_REGS[0];
    ctx.emit(HbcOp::GetGlobalObject { dst: s_prom });
    ctx.emit(HbcOp::TryGetById {
        dst: s_prom,
        obj: s_prom,
        cache_idx: ic1,
        name_id: prom_name,
    });
    ctx.emit(HbcOp::GetById {
        dst: s_fn,
        obj: s_prom,
        cache_idx: ic2,
        name_id: res_name,
    });
    ctx.emit(HbcOp::Call2 {
        dst: s_out,
        callee: s_fn,
        arg0: s_prom,
        arg1: spec_r,
    });
    ctx.write_result_reg(res, s_out)
}

pub(super) fn lower_load_super(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    key: SuperKey,
    this_value: ValueId,
) -> Result<(), LowerError> {
    let Some(cls_reg) = ctx
        .alloc
        .cls_env_reg
        .filter(|_| ctx.has_home_obj(ctx.func_id))
    else {
        return Err(LowerError::UnsupportedInstruction {
            func: ctx.func_id,
            message: "super property access outside method with bound HomeObject".into(),
        });
    };
    let this_r = ctx.read_reg8(this_value, 1)?;
    let s_proto = ISEL_SCRATCH_REGS[2];
    ctx.emit(HbcOp::LoadFromEnvironment {
        dst: s_proto,
        env: cls_reg,
        slot: 1,
    });
    ctx.emit(HbcOp::LoadParentNoTraps {
        dst: s_proto,
        obj: s_proto,
    });
    match key {
        SuperKey::Name(sym) => {
            if ctx
                .module
                .sym
                .as_str(sym)
                .and_then(parse_ecma_array_index)
                .is_none()
            {
                let name_id = ctx.pool.intern_sym(ctx.module, sym, true);
                let cache_idx = ctx.alloc_read_ic();
                let s_out = ISEL_SCRATCH_REGS[0];
                ctx.emit(HbcOp::GetByIdWithReceiver {
                    dst: s_out,
                    obj: s_proto,
                    cache_idx,
                    receiver: this_r,
                    name_id,
                });
                return ctx.write_result_reg(res, s_out);
            }
            let sid = ctx.pool.intern_sym(ctx.module, sym, false);
            let s_key = ISEL_SCRATCH_REGS[3];
            let s_out = ISEL_SCRATCH_REGS[0];
            ctx.emit(HbcOp::LoadConstString {
                dst: s_key,
                str_id: sid,
            });
            ctx.emit(HbcOp::GetByValWithReceiver {
                dst: s_out,
                obj: s_proto,
                key: s_key,
                receiver: this_r,
            });
            ctx.write_result_reg(res, s_out)
        }
        SuperKey::Dynamic(kv) => {
            let key_r = ctx.read_reg8(kv, 3)?;
            let s_out = ISEL_SCRATCH_REGS[0];
            ctx.emit(HbcOp::GetByValWithReceiver {
                dst: s_out,
                obj: s_proto,
                key: key_r,
                receiver: this_r,
            });
            ctx.write_result_reg(res, s_out)
        }
    }
}

pub(super) fn lower_store_super(
    ctx: &mut IselCtx<'_, '_>,
    key: SuperKey,
    this_value: ValueId,
    value: ValueId,
) -> Result<(), LowerError> {
    let Some(cls_reg) = ctx
        .alloc
        .cls_env_reg
        .filter(|_| ctx.has_home_obj(ctx.func_id))
    else {
        return Err(LowerError::UnsupportedInstruction {
            func: ctx.func_id,
            message: "super property access outside method with bound HomeObject".into(),
        });
    };
    let this_r = ctx.read_reg8(this_value, 1)?;
    let val_r = ctx.read_reg8(value, 2)?;
    let s_proto = ISEL_SCRATCH_REGS[3];
    ctx.emit(HbcOp::LoadFromEnvironment {
        dst: s_proto,
        env: cls_reg,
        slot: 1,
    });
    ctx.emit(HbcOp::LoadParentNoTraps {
        dst: s_proto,
        obj: s_proto,
    });
    let key_r = match key {
        SuperKey::Name(sym) => {
            let sid = ctx.pool.intern_sym(ctx.module, sym, false);
            let s_k = ISEL_SCRATCH_REGS[4];
            ctx.emit(HbcOp::LoadConstString {
                dst: s_k,
                str_id: sid,
            });
            s_k
        }
        SuperKey::Dynamic(kv) => ctx.read_reg8(kv, 4)?,
    };
    ctx.emit(HbcOp::PutByValWithReceiver {
        obj: s_proto,
        key: key_r,
        value: val_r,
        receiver: this_r,
        is_strict: u8::from(ctx.is_strict),
    });
    Ok(())
}
