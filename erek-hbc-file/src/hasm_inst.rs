//! Instruction operand formatting, string escaping, and float formatting for `.hasm`.

use core::fmt::Write as _;
use std::io::Write as IoWrite;

use erek_hbc_isa::{
    BigIntId, DecodedInst, FunctionId, HbcBuiltin, HbcOp, HbcVersion, StringId, UnlinkedInst,
};

use crate::model::{HbcFile, ProhibitInvoke};
use crate::strings::HbcString;

pub(crate) fn func_tag_prefix_for(version: HbcVersion, prohibit: ProhibitInvoke) -> &'static str {
    match prohibit {
        ProhibitInvoke::ProhibitCall => {
            if version.is_v1() {
                "Constructor"
            } else {
                "CFunction"
            }
        }
        ProhibitInvoke::ProhibitConstruct => "NCFunction",
        ProhibitInvoke::ProhibitNone | ProhibitInvoke::Reserved3 => "Function",
    }
}

pub(crate) fn write_func_ref(out: &mut String, file: &HbcFile, func_id: FunctionId) {
    if let Some(f) = file.function(func_id) {
        let prefix = func_tag_prefix_for(file.version, f.flags.prohibit_invoke);
        let name = file.string_lossy(f.name_id).unwrap_or_else(|| "?".into());
        let _ = write!(out, "{prefix}<{name}>{}", func_id.0);
    } else {
        let _ = write!(out, "Function<?>{}", func_id.0);
    }
}

pub(crate) fn emit_forensic_unlinked<W: IoWrite>(
    out: &mut W,
    unlinked: &[UnlinkedInst],
) -> std::io::Result<()> {
    for inst in unlinked {
        write!(out, "    {:<17}", inst.raw_mnemonic.name())?;
        for (idx, op) in inst.operands().iter().enumerate() {
            out.write_all(if idx == 0 { b" " } else { b", " })?;
            write!(out, "{op:?}")?;
        }
        out.write_all(b"\n")?;
    }
    Ok(())
}

pub(crate) fn emit_decoded_inst<W: IoWrite>(
    out: &mut W,
    file: &HbcFile,
    inst: &DecodedInst,
    labels: &[u32],
    ops_buf: &mut String,
) -> std::io::Result<()> {
    let mnem = inst.raw_mnemonic.name();
    ops_buf.clear();
    format_op_operands(ops_buf, file, &inst.op, labels);
    if ops_buf.is_empty() {
        writeln!(out, "    {mnem}")?;
    } else {
        writeln!(out, "    {mnem:<17} {ops_buf}")?;
    }
    if ops_buf.capacity() > 4096 {
        ops_buf.shrink_to(4096);
    }
    match &inst.op {
        HbcOp::SwitchImm { cases, .. } | HbcOp::UIntSwitchImm { cases, .. } => {
            for &(val, lbl) in cases {
                let lnum = labels.get(lbl.0 as usize).copied().unwrap_or(0);
                writeln!(out, "      ; case {val}: L{lnum}")?;
            }
        }
        HbcOp::StringSwitchImm { cases, .. } => {
            let mut str_tmp = Vec::with_capacity(64);
            for &(sid, lbl) in cases {
                let lnum = labels.get(lbl.0 as usize).copied().unwrap_or(0);
                out.write_all(b"      ; case \"")?;
                if let Some(s) = file.string(sid) {
                    str_tmp.clear();
                    let _ = write_escaped_hbc_string(&mut str_tmp, s, Some(32));
                    out.write_all(&str_tmp)?;
                } else {
                    write!(out, "<s{}>", sid.0)?;
                }
                writeln!(out, "\": L{lnum}")?;
            }
        }
        _ => {}
    }
    Ok(())
}

pub(crate) fn format_op_operands(out: &mut String, file: &HbcFile, op: &HbcOp, labels: &[u32]) {
    let lbl_str = |l: erek_hbc_isa::Label| -> String {
        let n = labels.get(l.0 as usize).copied().unwrap_or(0);
        format!("L{n}")
    };
    let write_str_op = |buf: &mut String, sid: StringId| {
        buf.push('"');
        if let Some(s) = file.string(sid) {
            let mut tmp = Vec::with_capacity(64);
            let _ = write_escaped_hbc_string(&mut tmp, s, Some(32));
            buf.push_str(core::str::from_utf8(&tmp).unwrap_or_default());
        } else {
            let _ = write!(buf, "<s{}>", sid.0);
        }
        buf.push('"');
    };
    let write_bi_op = |buf: &mut String, bid: BigIntId| {
        if let Some(bi) = file.bigint(bid) {
            let _ = write!(buf, "{}n", bi.to_decimal_string());
        } else {
            let _ = write!(buf, "bi{}", bid.0);
        }
    };
    let write_builtin = |buf: &mut String, idx: u8| {
        if let Some(b) = HbcBuiltin::from_index(file.version, idx) {
            let _ = write!(buf, "\"{}\"", b.canonical_name());
        } else {
            let _ = write!(buf, "{idx}");
        }
    };

    match *op {
        HbcOp::Unreachable
        | HbcOp::Debugger
        | HbcOp::AsyncBreakCheck
        | HbcOp::StartGenerator
        | HbcOp::CompleteGenerator => {}

        HbcOp::NewObjectWithBuffer {
            dst,
            size_hint,
            static_elements,
            key_buf_idx,
            val_buf_idx,
        } => {
            let _ = write!(
                out,
                "{dst}, {size_hint}, {static_elements}, {key_buf_idx}, {val_buf_idx}"
            );
        }
        HbcOp::NewObjectWithBufferV98 {
            dst,
            shape_id,
            val_buf_idx,
        } => {
            let _ = write!(out, "{dst}, {shape_id}, {val_buf_idx}");
        }
        HbcOp::NewObjectWithBufferAndParent {
            dst,
            parent,
            shape_id,
            val_buf_idx,
        } => {
            let _ = write!(out, "{dst}, {parent}, {shape_id}, {val_buf_idx}");
        }
        HbcOp::NewTypedObjectWithBuffer {
            dst,
            parent,
            shape_id,
            val_buf_idx,
            non_enumerable,
        } => {
            let _ = write!(
                out,
                "{dst}, {parent}, {shape_id}, {val_buf_idx}, {non_enumerable}"
            );
        }
        HbcOp::CacheNewObject {
            dst,
            constructor,
            keys_shape_id,
            cache_idx,
        } => {
            let _ = write!(out, "{dst}, {constructor}, {keys_shape_id}, {cache_idx}");
        }
        HbcOp::NewArrayWithBuffer {
            dst,
            size_hint,
            static_elements,
            array_buf_idx,
        } => {
            let _ = write!(
                out,
                "{dst}, {size_hint}, {static_elements}, {array_buf_idx}"
            );
        }
        HbcOp::NewObject { dst }
        | HbcOp::GetGlobalObject { dst }
        | HbcOp::GetNewTarget { dst }
        | HbcOp::CreateEnvironment { dst }
        | HbcOp::Catch { dst }
        | HbcOp::LoadConstEmpty { dst }
        | HbcOp::LoadConstUndefined { dst }
        | HbcOp::LoadConstNull { dst }
        | HbcOp::LoadConstTrue { dst }
        | HbcOp::LoadConstFalse { dst }
        | HbcOp::LoadConstZero { dst }
        | HbcOp::LoadThisNS { dst } => {
            let _ = write!(out, "{dst}");
        }
        HbcOp::Ret { value: r }
        | HbcOp::Throw { value: r }
        | HbcOp::ThrowIfThisInitialized { checked_this: r }
        | HbcOp::ReifyArguments { lazy_reg: r }
        | HbcOp::ReifyArgumentsStrict { lazy_reg: r }
        | HbcOp::ReifyArgumentsLoose { lazy_reg: r } => {
            let _ = write!(out, "{r}");
        }
        HbcOp::NewArray { dst, size } | HbcOp::NewFastArray { dst, size } => {
            let _ = write!(out, "{dst}, {size}");
        }
        HbcOp::ProfilePoint { point_idx } => {
            let _ = write!(out, "{point_idx}");
        }
        HbcOp::GetEnvironment { dst, depth: level }
        | HbcOp::GetParentEnvironment { dst, level }
        | HbcOp::CreateFunctionEnvironment { dst, size: level } => {
            let _ = write!(out, "{dst}, {level}");
        }
        HbcOp::GetEnvironmentV98 { dst, env, level } => {
            let _ = write!(out, "{dst}, {env}, {level}");
        }
        HbcOp::CreateTopLevelEnvironment { dst, size } => {
            let _ = write!(out, "{dst}, {size}");
        }
        HbcOp::CreateInnerEnvironment { dst, parent, size }
        | HbcOp::CreateEnvironmentV98 {
            dst,
            parent_env: parent,
            size,
        } => {
            let _ = write!(out, "{dst}, {parent}, {size}");
        }
        HbcOp::StoreToEnvironment { env, slot, value }
        | HbcOp::StoreNPToEnvironment { env, slot, value } => {
            let _ = write!(out, "{env}, {slot}, {value}");
        }
        HbcOp::LoadFromEnvironment { dst, env, slot } => {
            let _ = write!(out, "{dst}, {env}, {slot}");
        }
        HbcOp::DeclareGlobalVar { name_id }
        | HbcOp::ThrowIfHasRestrictedGlobalProperty { name_id } => {
            write_str_op(out, name_id);
        }
        HbcOp::CreatePrivateName { dst, desc_id } => {
            let _ = write!(out, "{dst}, ");
            write_str_op(out, desc_id);
        }
        HbcOp::GetById {
            dst,
            obj,
            cache_idx,
            name_id,
        }
        | HbcOp::TryGetById {
            dst,
            obj,
            cache_idx,
            name_id,
        } => {
            let _ = write!(out, "{dst}, {obj}, {cache_idx}, ");
            write_str_op(out, name_id);
        }
        HbcOp::GetByIdWithReceiver {
            dst,
            obj,
            cache_idx,
            receiver,
            name_id,
        } => {
            let _ = write!(out, "{dst}, {obj}, {cache_idx}, {receiver}, ");
            write_str_op(out, name_id);
        }
        HbcOp::PutById {
            obj,
            value,
            cache_idx,
            name_id,
        }
        | HbcOp::PutByIdLoose {
            obj,
            value,
            cache_idx,
            name_id,
        }
        | HbcOp::PutByIdStrict {
            obj,
            value,
            cache_idx,
            name_id,
        }
        | HbcOp::TryPutById {
            obj,
            value,
            cache_idx,
            name_id,
        }
        | HbcOp::TryPutByIdLoose {
            obj,
            value,
            cache_idx,
            name_id,
        }
        | HbcOp::TryPutByIdStrict {
            obj,
            value,
            cache_idx,
            name_id,
        }
        | HbcOp::DefineOwnById {
            obj,
            value,
            cache_idx,
            name_id,
        } => {
            let _ = write!(out, "{obj}, {value}, {cache_idx}, ");
            write_str_op(out, name_id);
        }
        HbcOp::PutNewOwnById {
            obj,
            value,
            name_id,
        }
        | HbcOp::PutNewOwnNEById {
            obj,
            value,
            name_id,
        } => {
            let _ = write!(out, "{obj}, {value}, ");
            write_str_op(out, name_id);
        }
        HbcOp::DelById { dst, obj, name_id } => {
            let _ = write!(out, "{dst}, {obj}, ");
            write_str_op(out, name_id);
        }
        HbcOp::PutOwnByIndex { obj, value, index }
        | HbcOp::DefineOwnByIndex { obj, value, index }
        | HbcOp::PutOwnBySlotIdx {
            obj,
            value,
            slot_idx: index,
        } => {
            let _ = write!(out, "{obj}, {value}, {index}");
        }
        HbcOp::GetOwnBySlotIdx { dst, obj, slot_idx } => {
            let _ = write!(out, "{dst}, {obj}, {slot_idx}");
        }
        HbcOp::GetByIndex { dst, obj, index } => {
            let _ = write!(out, "{dst}, {obj}, {index}");
        }
        HbcOp::DefineOwnInDenseArray {
            array,
            value,
            index,
        } => {
            let _ = write!(out, "{array}, {value}, {index}");
        }
        HbcOp::PutOwnByVal {
            obj,
            value,
            key,
            is_enumerable,
        } => {
            let _ = write!(out, "{obj}, {value}, {key}, {}", u8::from(is_enumerable));
        }
        HbcOp::DefineOwnByVal {
            obj,
            value,
            key,
            enumerable,
        } => {
            let _ = write!(out, "{obj}, {value}, {key}, {enumerable}");
        }
        HbcOp::GetByValWithReceiver {
            dst,
            obj,
            key,
            receiver,
        }
        | HbcOp::CallWithNewTargetLong {
            dst,
            callee: obj,
            new_target: key,
            argc_reg: receiver,
        } => {
            let _ = write!(out, "{dst}, {obj}, {key}, {receiver}");
        }
        HbcOp::PutByValWithReceiver {
            obj,
            key,
            value,
            receiver,
            is_strict,
        } => {
            let _ = write!(out, "{obj}, {key}, {value}, {receiver}, {is_strict}");
        }
        HbcOp::DelByValV98 {
            dst,
            obj,
            key,
            is_strict,
        } => {
            let _ = write!(out, "{dst}, {obj}, {key}, {is_strict}");
        }
        HbcOp::PrivateIsIn {
            dst,
            sym,
            obj,
            cache_idx,
        } => {
            let _ = write!(out, "{dst}, {sym}, {obj}, {cache_idx}");
        }
        HbcOp::GetOwnPrivateBySym {
            dst,
            obj,
            cache_idx,
            sym,
        } => {
            let _ = write!(out, "{dst}, {obj}, {cache_idx}, {sym}");
        }
        HbcOp::PutOwnPrivateBySym {
            obj,
            value,
            cache_idx,
            sym,
        } => {
            let _ = write!(out, "{obj}, {value}, {cache_idx}, {sym}");
        }
        HbcOp::PutOwnGetterSetterByVal {
            obj,
            key,
            getter,
            setter,
            is_enumerable,
        } => {
            let _ = write!(
                out,
                "{obj}, {key}, {getter}, {setter}, {}",
                u8::from(is_enumerable)
            );
        }
        HbcOp::DefineOwnGetterSetterByVal {
            obj,
            key,
            getter,
            setter,
            enumerable,
        } => {
            let _ = write!(out, "{obj}, {key}, {getter}, {setter}, {enumerable}");
        }
        HbcOp::GetPNameList {
            prop_list,
            obj,
            iter_idx,
            list_size,
        } => {
            let _ = write!(out, "{prop_list}, {obj}, {iter_idx}, {list_size}");
        }
        HbcOp::GetNextPName {
            dst,
            prop_list,
            obj,
            iter_idx,
            list_size,
        } => {
            let _ = write!(out, "{dst}, {prop_list}, {obj}, {iter_idx}, {list_size}");
        }
        HbcOp::Call { dst, callee, argc }
        | HbcOp::Construct { dst, callee, argc }
        | HbcOp::CallRequire {
            dst,
            callee,
            mod_idx: argc,
        } => {
            let _ = write!(out, "{dst}, {callee}, {argc}");
        }
        HbcOp::CallWithNewTarget {
            dst,
            callee,
            new_target,
            argc,
        }
        | HbcOp::CreateThisForSuper {
            dst,
            super_ctor: callee,
            new_target,
            cache_idx: argc,
        } => {
            let _ = write!(out, "{dst}, {callee}, {new_target}, {argc}");
        }
        HbcOp::CreateThisForNew {
            dst,
            closure,
            cache_idx,
        } => {
            let _ = write!(out, "{dst}, {closure}, {cache_idx}");
        }
        HbcOp::Call1 { dst, callee, arg0 } => {
            let _ = write!(out, "{dst}, {callee}, {arg0}");
        }
        HbcOp::Call2 {
            dst,
            callee,
            arg0,
            arg1,
        } => {
            let _ = write!(out, "{dst}, {callee}, {arg0}, {arg1}");
        }
        HbcOp::Call3 {
            dst,
            callee,
            arg0,
            arg1,
            arg2,
        } => {
            let _ = write!(out, "{dst}, {callee}, {arg0}, {arg1}, {arg2}");
        }
        HbcOp::Call4 {
            dst,
            callee,
            arg0,
            arg1,
            arg2,
            arg3,
        } => {
            let _ = write!(out, "{dst}, {callee}, {arg0}, {arg1}, {arg2}, {arg3}");
        }
        HbcOp::CallDirect { dst, argc, func_id } => {
            let _ = write!(out, "{dst}, {argc}, ");
            write_func_ref(out, file, func_id);
        }
        HbcOp::CallBuiltin {
            dst,
            builtin_idx,
            argc,
        } => {
            let _ = write!(out, "{dst}, ");
            write_builtin(out, builtin_idx);
            let _ = write!(out, ", {argc}");
        }
        HbcOp::GetBuiltinClosure { dst, builtin_idx } => {
            let _ = write!(out, "{dst}, ");
            write_builtin(out, builtin_idx);
        }
        HbcOp::DirectEval {
            dst,
            eval_text,
            is_strict,
        } => {
            if let Some(st) = is_strict {
                let _ = write!(out, "{dst}, {eval_text}, {}", u8::from(st));
            } else {
                let _ = write!(out, "{dst}, {eval_text}");
            }
        }
        HbcOp::CreateClosure { dst, env, func_id }
        | HbcOp::CreateGeneratorClosure { dst, env, func_id }
        | HbcOp::CreateAsyncClosure { dst, env, func_id }
        | HbcOp::CreateGenerator { dst, env, func_id } => {
            let _ = write!(out, "{dst}, {env}, ");
            write_func_ref(out, file, func_id);
        }
        HbcOp::CreateBaseClass {
            dst_closure,
            dst_home_obj,
            env,
            func_id,
        } => {
            let _ = write!(out, "{dst_closure}, {dst_home_obj}, {env}, ");
            write_func_ref(out, file, func_id);
        }
        HbcOp::CreateDerivedClass {
            dst_closure,
            dst_home_obj,
            env,
            super_class,
            func_id,
        } => {
            let _ = write!(out, "{dst_closure}, {dst_home_obj}, {env}, {super_class}, ");
            write_func_ref(out, file, func_id);
        }
        HbcOp::LoadParam { dst, param_idx } => {
            let _ = write!(out, "{dst}, {param_idx}");
        }
        HbcOp::LoadConstInt { dst, value } => {
            let _ = write!(out, "{dst}, {value}");
        }
        HbcOp::LoadConstDouble { dst, raw_bits } => {
            let _ = write!(out, "{dst}, {}", format_f64_deterministic(raw_bits));
        }
        HbcOp::LoadConstBigInt { dst, bigint_id } => {
            let _ = write!(out, "{dst}, ");
            write_bi_op(out, bigint_id);
        }
        HbcOp::LoadConstString { dst, str_id } => {
            let _ = write!(out, "{dst}, ");
            write_str_op(out, str_id);
        }
        HbcOp::CreateRegExp {
            dst,
            pattern_id,
            flags_id,
            regexp_id,
        } => {
            let _ = write!(out, "{dst}, ");
            write_str_op(out, pattern_id);
            out.push_str(", ");
            write_str_op(out, flags_id);
            let _ = write!(out, ", {}", regexp_id.0);
        }
        HbcOp::TypeOfIs {
            dst,
            src,
            types_mask,
        } => {
            let _ = write!(out, "{dst}, {src}, {types_mask:#06x}");
        }
        HbcOp::IteratorClose {
            iter_or_idx,
            ignore_inner_exception,
        } => {
            let _ = write!(out, "{iter_or_idx}, {}", u8::from(ignore_inner_exception));
        }
        HbcOp::SwitchImm {
            val,
            table_offset,
            default_target,
            min,
            max,
            ..
        } => {
            let _ = write!(
                out,
                "{val}, {table_offset}, {}, {min}, {max}",
                lbl_str(default_target)
            );
        }
        HbcOp::UIntSwitchImm {
            val,
            default_target,
            min,
            max,
            ..
        } => {
            let _ = write!(out, "{val}, {}, {min}, {max}", lbl_str(default_target));
        }
        HbcOp::StringSwitchImm {
            val,
            table_id,
            default_target,
            ref cases,
        } => {
            let _ = write!(
                out,
                "{val}, {table_id}, {}, {}",
                lbl_str(default_target),
                cases.len()
            );
        }
        HbcOp::Jmp { target } | HbcOp::SaveGenerator { target } => {
            out.push_str(&lbl_str(target));
        }
        HbcOp::JmpTrue { target, cond }
        | HbcOp::JmpFalse { target, cond }
        | HbcOp::JmpUndefined { target, cond } => {
            let _ = write!(out, "{}, {cond}", lbl_str(target));
        }
        HbcOp::JmpTypeOfIs {
            target,
            cond,
            types_mask,
        } => {
            let _ = write!(out, "{}, {cond}, {types_mask:#06x}", lbl_str(target));
        }
        HbcOp::JmpBuiltinIs {
            target,
            builtin_idx,
            cond,
        }
        | HbcOp::JmpBuiltinIsNot {
            target,
            builtin_idx,
            cond,
        } => {
            let _ = write!(out, "{}, ", lbl_str(target));
            write_builtin(out, builtin_idx);
            let _ = write!(out, ", {cond}");
        }
        HbcOp::JLess { target, lhs, rhs }
        | HbcOp::JNotLess { target, lhs, rhs }
        | HbcOp::JLessN { target, lhs, rhs }
        | HbcOp::JNotLessN { target, lhs, rhs }
        | HbcOp::JLessEqual { target, lhs, rhs }
        | HbcOp::JNotLessEqual { target, lhs, rhs }
        | HbcOp::JLessEqualN { target, lhs, rhs }
        | HbcOp::JNotLessEqualN { target, lhs, rhs }
        | HbcOp::JGreater { target, lhs, rhs }
        | HbcOp::JNotGreater { target, lhs, rhs }
        | HbcOp::JGreaterN { target, lhs, rhs }
        | HbcOp::JNotGreaterN { target, lhs, rhs }
        | HbcOp::JGreaterEqual { target, lhs, rhs }
        | HbcOp::JNotGreaterEqual { target, lhs, rhs }
        | HbcOp::JGreaterEqualN { target, lhs, rhs }
        | HbcOp::JNotGreaterEqualN { target, lhs, rhs }
        | HbcOp::JEqual { target, lhs, rhs }
        | HbcOp::JNotEqual { target, lhs, rhs }
        | HbcOp::JStrictEqual { target, lhs, rhs }
        | HbcOp::JStrictNotEqual { target, lhs, rhs } => {
            let _ = write!(out, "{}, {lhs}, {rhs}", lbl_str(target));
        }
        HbcOp::NewObjectWithParent { dst: a, parent: b }
        | HbcOp::FastArrayLength { dst: a, array: b }
        | HbcOp::FastArrayPush { array: a, value: b }
        | HbcOp::FastArrayAppend {
            dst_array: a,
            src_array: b,
        }
        | HbcOp::Mov { dst: a, src: b }
        | HbcOp::Negate { dst: a, src: b }
        | HbcOp::Not { dst: a, src: b }
        | HbcOp::BitNot { dst: a, src: b }
        | HbcOp::TypeOf { dst: a, src: b }
        | HbcOp::Inc { dst: a, src: b }
        | HbcOp::Dec { dst: a, src: b }
        | HbcOp::GetClosureEnvironment { dst: a, closure: b }
        | HbcOp::LoadParentNoTraps { dst: a, obj: b }
        | HbcOp::TypedLoadParent { dst: a, obj: b }
        | HbcOp::ThrowIfEmpty { dst: a, src: b }
        | HbcOp::ThrowIfUndefined { dst: a, src: b }
        | HbcOp::CoerceThisNS { dst: a, src: b }
        | HbcOp::ToNumber { dst: a, src: b }
        | HbcOp::ToNumeric { dst: a, src: b }
        | HbcOp::ToInt32 { dst: a, src: b }
        | HbcOp::ToUint32 { dst: a, src: b }
        | HbcOp::ToPropertyKey { dst: a, src: b }
        | HbcOp::AddEmptyString { dst: a, src: b }
        | HbcOp::GetArgumentsLength {
            dst: a,
            lazy_reg: b,
        }
        | HbcOp::ResumeGenerator {
            dst: a,
            is_return: b,
        }
        | HbcOp::IteratorBegin {
            iter_or_idx: a,
            source_or_next: b,
        } => {
            let _ = write!(out, "{a}, {b}");
        }
        HbcOp::FastArrayLoad {
            dst: a,
            array: b,
            index: c,
        }
        | HbcOp::FastArrayStore {
            array: a,
            index: b,
            value: c,
        }
        | HbcOp::Eq {
            dst: a,
            lhs: b,
            rhs: c,
        }
        | HbcOp::StrictEq {
            dst: a,
            lhs: b,
            rhs: c,
        }
        | HbcOp::Neq {
            dst: a,
            lhs: b,
            rhs: c,
        }
        | HbcOp::StrictNeq {
            dst: a,
            lhs: b,
            rhs: c,
        }
        | HbcOp::Less {
            dst: a,
            lhs: b,
            rhs: c,
        }
        | HbcOp::LessEq {
            dst: a,
            lhs: b,
            rhs: c,
        }
        | HbcOp::Greater {
            dst: a,
            lhs: b,
            rhs: c,
        }
        | HbcOp::GreaterEq {
            dst: a,
            lhs: b,
            rhs: c,
        }
        | HbcOp::Add {
            dst: a,
            lhs: b,
            rhs: c,
        }
        | HbcOp::AddN {
            dst: a,
            lhs: b,
            rhs: c,
        }
        | HbcOp::AddS {
            dst: a,
            lhs: b,
            rhs: c,
        }
        | HbcOp::Mul {
            dst: a,
            lhs: b,
            rhs: c,
        }
        | HbcOp::MulN {
            dst: a,
            lhs: b,
            rhs: c,
        }
        | HbcOp::Div {
            dst: a,
            lhs: b,
            rhs: c,
        }
        | HbcOp::DivN {
            dst: a,
            lhs: b,
            rhs: c,
        }
        | HbcOp::Mod {
            dst: a,
            lhs: b,
            rhs: c,
        }
        | HbcOp::Sub {
            dst: a,
            lhs: b,
            rhs: c,
        }
        | HbcOp::SubN {
            dst: a,
            lhs: b,
            rhs: c,
        }
        | HbcOp::LShift {
            dst: a,
            lhs: b,
            rhs: c,
        }
        | HbcOp::RShift {
            dst: a,
            lhs: b,
            rhs: c,
        }
        | HbcOp::URshift {
            dst: a,
            lhs: b,
            rhs: c,
        }
        | HbcOp::BitAnd {
            dst: a,
            lhs: b,
            rhs: c,
        }
        | HbcOp::BitXor {
            dst: a,
            lhs: b,
            rhs: c,
        }
        | HbcOp::BitOr {
            dst: a,
            lhs: b,
            rhs: c,
        }
        | HbcOp::InstanceOf {
            dst: a,
            lhs: b,
            rhs: c,
        }
        | HbcOp::IsIn {
            dst: a,
            lhs: b,
            rhs: c,
        }
        | HbcOp::GetByVal {
            dst: a,
            obj: b,
            key: c,
        }
        | HbcOp::PutByVal {
            obj: a,
            key: b,
            value: c,
        }
        | HbcOp::PutByValLoose {
            obj: a,
            key: b,
            value: c,
        }
        | HbcOp::PutByValStrict {
            obj: a,
            key: b,
            value: c,
        }
        | HbcOp::DelByVal {
            dst: a,
            obj: b,
            key: c,
        }
        | HbcOp::AddOwnPrivateBySym {
            obj: a,
            value: b,
            sym: c,
        }
        | HbcOp::CreateThis {
            dst: a,
            prototype: b,
            closure: c,
        }
        | HbcOp::SelectObject {
            dst: a,
            this_obj: b,
            constructed: c,
        }
        | HbcOp::GetArgumentsPropByVal {
            dst: a,
            index: b,
            lazy_reg: c,
        }
        | HbcOp::GetArgumentsPropByValLoose {
            dst: a,
            index: b,
            lazy_reg: c,
        }
        | HbcOp::GetArgumentsPropByValStrict {
            dst: a,
            index: b,
            lazy_reg: c,
        }
        | HbcOp::IteratorNext {
            dst: a,
            iter_or_idx: b,
            source_or_next: c,
        } => {
            let _ = write!(out, "{a}, {b}, {c}");
        }
    }
}

pub(crate) fn write_escaped_hbc_string<W: IoWrite>(
    out: &mut W,
    s: &HbcString,
    max_units: Option<usize>,
) -> std::io::Result<()> {
    if let Some(text) = &s.utf8
        && !s.is_utf16
    {
        for (count, ch) in text.chars().enumerate() {
            if let Some(limit) = max_units
                && count >= limit
            {
                out.write_all(b"...")?;
                return Ok(());
            }
            match ch {
                '\\' => out.write_all(b"\\\\")?,
                '"' => out.write_all(b"\\\"")?,
                '\n' => out.write_all(b"\\n")?,
                '\r' => out.write_all(b"\\r")?,
                '\t' => out.write_all(b"\\t")?,
                c if (' '..='~').contains(&c) => out.write_all(&[c as u8])?,
                c => write!(out, "\\x{:02X}", c as u32)?,
            }
        }
        return Ok(());
    }

    if let Some(text) = &s.utf8 {
        for (count, u) in text.encode_utf16().enumerate() {
            if let Some(limit) = max_units
                && count >= limit
            {
                out.write_all(b"...")?;
                return Ok(());
            }
            write_u16_escaped(out, u)?;
        }
        return Ok(());
    }

    let units = s.to_utf16_units();
    let limit = max_units.unwrap_or(units.len());
    for &u in units.iter().take(limit) {
        write_u16_escaped(out, u)?;
    }
    if units.len() > limit {
        out.write_all(b"...")?;
    }
    Ok(())
}

#[inline]
fn write_u16_escaped<W: IoWrite>(out: &mut W, u: u16) -> std::io::Result<()> {
    if (0x20..=0x7E).contains(&u) && u != u16::from(b'\\') && u != u16::from(b'"') {
        out.write_all(&[u as u8])
    } else if u == u16::from(b'\\') {
        out.write_all(b"\\\\")
    } else if u == u16::from(b'"') {
        out.write_all(b"\\\"")
    } else {
        write!(out, "\\u{u:04X}")
    }
}

pub(crate) fn format_f64_deterministic(bits: u64) -> String {
    let val = f64::from_bits(bits);
    if val.is_nan() {
        return "NaN".to_owned();
    }
    if val.is_infinite() {
        return if val.is_sign_negative() {
            "-Infinity".to_owned()
        } else {
            "Infinity".to_owned()
        };
    }
    if bits == (-0.0f64).to_bits() {
        return "-0".to_owned();
    }
    let mut s = format!("{val}");
    if !s.contains('.') && !s.contains('e') && !s.contains('E') {
        s.push_str(".0");
    }
    s
}
