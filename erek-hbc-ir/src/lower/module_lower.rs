//! Module-level SSA [`erek_ir::Module`] → Hermes V1 (`v99`) [`HbcBuilder`] orchestration
//! (`ADR-26` §2.2, `#111`).

use std::collections::{BTreeMap, HashMap, HashSet};

use erek_hbc::isa::{FunctionId, HbcOp, HbcVersion, Reg, encode as encode_isa};
use erek_hbc::{
    CjsModuleEntry, DebugFileRegion, DebugSourceLocation, FuncKind, FunctionDebugOffsets,
    FunctionSourceLocations, FunctionSpec, HbcBuilder, HbcDebugInfo, HbcString, ProhibitInvoke,
};
use erek_ir::cfg::compute_rpo;
use erek_ir::{
    ClassRole, Const, EnvBase, FuncId, FuncRole, FunctionKind, Loc, Modifiers, Module,
    ModuleRecordKind, Op, Sym, ValueId,
};

use crate::lower::coroutine_lower::{MARKER_CREATE_GEN, MARKER_SPAWN_ASYNC, lower_coroutines};
use crate::lower::error::{LowerError, LowerOptions, LowerStats};
use crate::lower::isel::{self, ModuleLowerInfo, extract_class_member_fids, trace_closure_def};
use crate::lower::pool::PoolInterner;
use crate::lower::regalloc::{
    allocate_registers, allocate_registers_ext, needs_mutable_cur_env_reg,
};

/// Lower `module` into a finished Hermes V1 (`v99`) `.hbc` byte buffer using default options.
pub fn lower_to_hbc_v99(module: &Module) -> Result<Vec<u8>, LowerError> {
    let (bytes, _stats) = lower_to_hbc_v99_with_options(module, &LowerOptions::default())?;
    Ok(bytes)
}

/// Lower `module` into a finished Hermes V1 (`v99`) `.hbc` byte buffer and return [`LowerStats`].
pub fn lower_to_hbc_v99_with_options(
    module: &Module,
    opts: &LowerOptions,
) -> Result<(Vec<u8>, LowerStats), LowerError> {
    let (builder, mut stats) = lower_to_hbc_builder_v99(module, opts)?;
    let bytes = builder.build()?;
    stats.bytes_emitted = bytes.len();
    Ok((bytes, stats))
}

fn sleb128_encoded_len(mut val: i64) -> u32 {
    let mut n = 0u32;
    loop {
        let byte = (val as u8) & 0x7F;
        val >>= 7;
        let sign_bit = (byte & 0x40) != 0;
        let done = (val == 0 && !sign_bit) || (val == -1 && sign_bit);
        n += 1;
        if done {
            return n;
        }
    }
}

fn v1_debug_block_byte_len(blk: &FunctionSourceLocations) -> u32 {
    let mut len = 0u32;
    len += sleb128_encoded_len(i64::from(blk.function_id));
    len += sleb128_encoded_len(i64::from(blk.start_line));
    len += sleb128_encoded_len(i64::from(blk.start_column));
    len += sleb128_encoded_len(i64::from(blk.start_env_idx));

    let mut prev_addr = 0i64;
    let mut prev_line = i64::from(blk.start_line);
    let mut prev_col = i64::from(blk.start_column);
    let mut prev_stmt = 0i64;
    let mut prev_env = i64::from(blk.start_env_idx);

    for loc in &blk.locations {
        let bc_delta = i64::from(loc.address) - prev_addr;
        if loc.line == 0 && loc.column == 0 {
            len += sleb128_encoded_len(bc_delta);
            len += sleb128_encoded_len(0);
            prev_addr = i64::from(loc.address);
            continue;
        }
        let line_delta = i64::from(loc.line) - prev_line;
        let col_delta = i64::from(loc.column) - prev_col;
        let stmt_delta = i64::from(loc.statement) - prev_stmt;
        let env_delta = i64::from(loc.env_idx) - prev_env;
        let has_stmt = stmt_delta != 0;
        let has_env = env_delta != 0;
        let ltag =
            (line_delta << 3) | (if has_env { 4 } else { 0 }) | (if has_stmt { 2 } else { 0 }) | 1;
        len += sleb128_encoded_len(bc_delta);
        len += sleb128_encoded_len(ltag);
        len += sleb128_encoded_len(col_delta);
        if has_stmt {
            len += sleb128_encoded_len(stmt_delta);
        }
        if has_env {
            len += sleb128_encoded_len(env_delta);
        }
        prev_addr = i64::from(loc.address);
        prev_line = i64::from(loc.line);
        prev_col = i64::from(loc.column);
        prev_stmt = i64::from(loc.statement);
        prev_env = i64::from(loc.env_idx);
    }
    len + sleb128_encoded_len(-1)
}

fn const_contains_method_ref(m: &Module, root: erek_ir::ConstId) -> bool {
    let mut stack = vec![root];
    let mut visited: HashSet<erek_ir::ConstId> = HashSet::new();
    while let Some(cid) = stack.pop() {
        if !visited.insert(cid) {
            continue;
        }
        match m.consts.get(cid) {
            Some(Const::MethodRef { .. }) => return true,
            Some(Const::ObjectLiteral { keys, values }) => {
                stack.extend(keys.iter().copied());
                stack.extend(values.iter().copied());
            }
            Some(Const::ArrayLiteral(elems)) => {
                stack.extend(elems.iter().copied());
            }
            _ => {}
        }
    }
    false
}

fn op_reads_enclosing_env(m: &Module, op: &Op) -> bool {
    if matches!(
        op,
        Op::GetEnv {
            env: EnvBase::Current,
            ..
        } | Op::GetLexVar {
            env: EnvBase::Current,
            ..
        } | Op::PutLexVar {
            env: EnvBase::Current,
            ..
        } | Op::NewLexEnv {
            parent: EnvBase::Current,
            ..
        } | Op::NewLexEnvWithName {
            parent: EnvBase::Current,
            ..
        } | Op::DefineFunc {
            env: EnvBase::Current,
            ..
        } | Op::DefineClass(_)
            | Op::DefineSendableClass(_)
            | Op::CreatePrivateNames { .. }
            | Op::LoadPrivate { .. }
            | Op::StorePrivate { .. }
            | Op::DefinePrivate { .. }
            | Op::TestPrivate { .. }
    ) {
        return true;
    }
    if let Op::LoadConst(cid) | Op::AllocObject { shape: cid } | Op::AllocArray { shape: Some(cid) } =
        op
        && const_contains_method_ref(m, *cid)
    {
        return true;
    }
    let mut has_mref = false;
    op.for_each_operand(|v| {
        if !has_mref
            && let Some(erek_ir::ValueDef::Const(cid)) = m.value(v).map(|vd| vd.def)
            && const_contains_method_ref(m, cid)
        {
            has_mref = true;
        }
    });
    has_mref
}

fn scan_const_method_sites(
    m: &Module,
    root: erek_ir::ConstId,
    home_bound_sites: &mut [usize],
    self_only_sites: &mut [usize],
) {
    if let Some(Const::MethodRef { func, .. }) = m.consts.get(root) {
        if let Some(s) = self_only_sites.get_mut(func.index()) {
            *s += 1;
        }
        return;
    }
    let mut stack = vec![root];
    let mut visited: HashSet<erek_ir::ConstId> = HashSet::new();
    while let Some(cid) = stack.pop() {
        if !visited.insert(cid) {
            continue;
        }
        match m.consts.get(cid) {
            Some(Const::ObjectLiteral { keys, values }) => {
                for &k_cid in keys {
                    if let Some(Const::MethodRef { func, .. }) = m.consts.get(k_cid)
                        && let Some(s) = self_only_sites.get_mut(func.index())
                    {
                        *s += 1;
                    }
                }
                for &v_cid in values {
                    match m.consts.get(v_cid) {
                        Some(Const::MethodRef { func, .. }) => {
                            if let Some(s) = home_bound_sites.get_mut(func.index()) {
                                *s += 1;
                            }
                        }
                        Some(Const::ObjectLiteral { .. } | Const::ArrayLiteral(_)) => {
                            stack.push(v_cid);
                        }
                        _ => {}
                    }
                }
            }
            Some(Const::ArrayLiteral(elems)) => {
                for &e_cid in elems {
                    match m.consts.get(e_cid) {
                        Some(Const::MethodRef { func, .. }) => {
                            if let Some(s) = self_only_sites.get_mut(func.index()) {
                                *s += 1;
                            }
                        }
                        Some(Const::ObjectLiteral { .. } | Const::ArrayLiteral(_)) => {
                            stack.push(e_cid);
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
}

fn is_exclusive_home_bound_def(m: &Module, rpo: &[erek_ir::BlockId], def_v: ValueId) -> bool {
    let mut aliases: HashSet<ValueId> = HashSet::new();
    aliases.insert(def_v);
    let mut changed = true;
    while changed {
        changed = false;
        for &bb in rpo {
            let Some(blk) = m.block(bb) else {
                continue;
            };
            for &iid in &blk.insts {
                if let Some(inst) = m.inst(iid)
                    && let Op::AllocClosure { func: u } | Op::Mov { src: u } = &inst.op
                    && aliases.contains(u)
                    && let Some(r) = inst.result
                    && aliases.insert(r)
                {
                    changed = true;
                }
            }
        }
    }

    let mut bound_count = 0usize;
    let mut other_use = false;
    for &bb in rpo {
        let Some(blk) = m.block(bb) else {
            continue;
        };
        for &iid in &blk.insts {
            let Some(inst) = m.inst(iid) else {
                continue;
            };
            if matches!(
                &inst.op,
                Op::AllocClosure { func: u } | Op::Mov { src: u } if aliases.contains(u)
            ) {
                continue;
            }
            if let Op::DefineMethod { object, func, .. } = &inst.op
                && aliases.contains(func)
            {
                if !aliases.contains(object)
                    && trace_closure_def(m, *func).is_some_and(|(_, dv, _, _)| dv == def_v)
                {
                    bound_count += 1;
                    continue;
                }
                other_use = true;
                break;
            }
            if let Op::DefineGetterSetterByValue {
                obj,
                key,
                getter,
                setter,
                set_name,
            } = &inst.op
                && (aliases.contains(getter) || aliases.contains(setter))
            {
                let valid_get = aliases.contains(getter)
                    && trace_closure_def(m, *getter).is_some_and(|(_, dv, _, _)| dv == def_v);
                let valid_set = aliases.contains(setter)
                    && trace_closure_def(m, *setter).is_some_and(|(_, dv, _, _)| dv == def_v);
                if (valid_get ^ valid_set)
                    && !aliases.contains(obj)
                    && !aliases.contains(key)
                    && !aliases.contains(set_name)
                {
                    bound_count += 1;
                    continue;
                }
                other_use = true;
                break;
            }
            let mut refs_alias = false;
            inst.op.for_each_operand(|v| {
                if aliases.contains(&v) {
                    refs_alias = true;
                }
            });
            if refs_alias {
                other_use = true;
                break;
            }
        }
        if other_use {
            break;
        }
    }
    !other_use && bound_count == 1
}

fn select_global_func_id(m: &Module, cjs_entries: &HashSet<FuncId>) -> FuncId {
    for (idx, fd) in m.functions.iter().enumerate() {
        let fid = FuncId::new(idx as u32);
        if !fd.is_external
            && !cjs_entries.contains(&fid)
            && fd.role == FuncRole::ModuleInit
            && m.class(fd.class_id)
                .is_some_and(|c| c.role == ClassRole::Global)
        {
            return fid;
        }
    }
    for (idx, fd) in m.functions.iter().enumerate() {
        let fid = FuncId::new(idx as u32);
        if !fd.is_external && !cjs_entries.contains(&fid) && fd.role == FuncRole::ModuleInit {
            return fid;
        }
    }
    for (idx, fd) in m.functions.iter().enumerate() {
        let fid = FuncId::new(idx as u32);
        if !fd.is_external && !cjs_entries.contains(&fid) {
            return fid;
        }
    }
    FuncId::new(0)
}
#[allow(
    clippy::too_many_lines,
    reason = "single linear module pre-scan + per-function lowering + DebugInfo assembly pass"
)]
/// Lower `module` into an unbuilt [`HbcBuilder`] targeting `HbcVersion::V99` and return [`LowerStats`].
pub fn lower_to_hbc_builder_v99(
    module: &Module,
    opts: &LowerOptions,
) -> Result<(HbcBuilder, LowerStats), LowerError> {
    let prepared = lower_coroutines(module)?;
    let m: &Module = &prepared.module;

    if m.functions.is_empty() {
        let mut builder = HbcBuilder::new(HbcVersion::V99);
        let name_id = builder.add_string("global");
        let ops = vec![
            HbcOp::LoadConstUndefined { dst: Reg(0) },
            HbcOp::Ret { value: Reg(0) },
        ];
        let _ = builder.add_function(FunctionSpec::new(name_id, 1, 1, ops));
        return Ok((
            builder,
            LowerStats {
                functions_lowered: 1,
                coroutines_lowered: 0,
                instructions_emitted: 2,
                bytes_emitted: 0,
            },
        ));
    }

    let fn_count = m.functions.len();
    let mut cjs_entries: HashSet<FuncId> = HashSet::new();
    let mut use_static_cjs = false;
    let mut metro_module_ids: BTreeMap<Sym, u32> = BTreeMap::new();

    for rec in &m.module_records {
        if let Some(ef) = rec.entry_func
            && ef.index() < fn_count
        {
            cjs_entries.insert(ef);
        }
        match rec.kind {
            ModuleRecordKind::Metro { module_id } => {
                use_static_cjs = true;
                metro_module_ids.insert(rec.name, module_id);
            }
            ModuleRecordKind::Cjs {
                module_id: Some(module_id),
            } => {
                use_static_cjs = true;
                metro_module_ids.insert(rec.name, module_id);
            }
            _ => {}
        }
    }

    let global_fid = select_global_func_id(m, &cjs_entries);
    let mut is_root_func = vec![false; fn_count];
    is_root_func[global_fid.index()] = true;
    for &ef in &cjs_entries {
        is_root_func[ef.index()] = true;
    }

    let mut create_gen_fids: Vec<FuncId> = Vec::new();
    let mut spawn_async_fids: Vec<FuncId> = Vec::new();
    let mut check_this_uninit_fids: Vec<FuncId> = Vec::new();
    for (idx, fd) in m.functions.iter().enumerate() {
        let fid = FuncId::new(idx as u32);
        if let Some(name_str) = m.sym.as_str(fd.name) {
            if name_str == MARKER_CREATE_GEN || name_str == "__erek_hbc_create_generator" {
                create_gen_fids.push(fid);
            } else if name_str == MARKER_SPAWN_ASYNC || name_str == "__erek_hbc_spawn_async" {
                spawn_async_fids.push(fid);
            } else if name_str == "__erek_hbc_check_this_uninit" {
                check_this_uninit_fids.push(fid);
            }
        }
    }

    let mut func_uses_enclosing_env = vec![false; fn_count];
    let mut func_needs_parent_env = vec![false; fn_count];
    let mut func_needs_env_wrap = vec![false; fn_count];
    let mut is_class_ctor = vec![false; fn_count];
    let mut is_ir_base_class_ctor = vec![false; fn_count];
    let mut is_non_constructible_member = vec![false; fn_count];
    let mut is_gen_step = vec![false; fn_count];
    let mut home_bound_sites = vec![0usize; fn_count];
    let mut self_only_sites = vec![0usize; fn_count];
    let mut calls_create_gen = vec![false; fn_count];
    let mut calls_spawn_async = vec![false; fn_count];
    let mut func_rpos: Vec<Vec<erek_ir::BlockId>> = Vec::with_capacity(fn_count);

    for (fi, fd) in m.functions.iter().enumerate() {
        let fid = FuncId::new(fi as u32);
        let rpo = if fd.blocks.is_empty() || fd.is_external {
            Vec::new()
        } else {
            compute_rpo(m, fid)
        };
        let mut seen_cval: HashSet<ValueId> = HashSet::new();
        for &vid in &fd.frame_init_consts {
            if let Some(erek_ir::ValueDef::Const(cid)) = m.value(vid).map(|v| v.def) {
                if const_contains_method_ref(m, cid) {
                    func_uses_enclosing_env[fi] = true;
                }
                if seen_cval.insert(vid) {
                    scan_const_method_sites(m, cid, &mut home_bound_sites, &mut self_only_sites);
                }
            }
        }
        let mut used_in_rpo: HashSet<ValueId> = HashSet::new();
        let mut load_fn_results: Vec<ValueId> = Vec::new();
        let mut has_super_prop = false;

        for &bb in &rpo {
            let Some(blk) = m.block(bb) else {
                continue;
            };
            for &iid in &blk.insts {
                let Some(inst) = m.inst(iid) else {
                    continue;
                };
                inst.op.for_each_operand(|v| {
                    used_in_rpo.insert(v);
                    if let Some(erek_ir::ValueDef::Const(cid)) = m.value(v).map(|vd| vd.def)
                        && seen_cval.insert(v)
                    {
                        scan_const_method_sites(
                            m,
                            cid,
                            &mut home_bound_sites,
                            &mut self_only_sites,
                        );
                    }
                });
                if !func_uses_enclosing_env[fi] && op_reads_enclosing_env(m, &inst.op) {
                    func_uses_enclosing_env[fi] = true;
                }
                match &inst.op {
                    Op::LoadFunction => {
                        if let Some(rv) = inst.result {
                            load_fn_results.push(rv);
                        }
                    }
                    Op::LoadSuper { .. } | Op::StoreSuper { .. } => {
                        has_super_prop = true;
                    }
                    Op::LoadConst(cid)
                    | Op::AllocObject { shape: cid }
                    | Op::AllocArray { shape: Some(cid) } => {
                        scan_const_method_sites(
                            m,
                            *cid,
                            &mut home_bound_sites,
                            &mut self_only_sites,
                        );
                    }
                    Op::DefineClass(data) | Op::DefineSendableClass(data) => {
                        if let Some(slot) = is_class_ctor.get_mut(data.ctor.index()) {
                            *slot = true;
                        }
                        if let Some(s) = home_bound_sites.get_mut(data.ctor.index()) {
                            *s += 1;
                        }
                        let is_base = data.heritage.is_none_or(|hv| {
                            m.value(hv).is_some_and(|v| match v.def {
                                erek_ir::ValueDef::Const(cid) => {
                                    matches!(m.consts.get(cid), Some(Const::Hole))
                                }
                                erek_ir::ValueDef::Inst(ci) => {
                                    matches!(m.inst(ci).map(|i| &i.op), Some(Op::LoadConst(cid)) if matches!(m.consts.get(*cid), Some(Const::Hole)))
                                }
                                _ => false,
                            })
                        });
                        if is_base
                            && let Some(slot) = is_ir_base_class_ctor.get_mut(data.ctor.index())
                        {
                            *slot = true;
                        }
                        for m_fid in extract_class_member_fids(m, data) {
                            if let Some(slot) = is_non_constructible_member.get_mut(m_fid.index()) {
                                *slot = true;
                            }
                            if let Some(s) = home_bound_sites.get_mut(m_fid.index()) {
                                *s += 1;
                            }
                        }
                    }
                    Op::DefineMethod { func, .. } => {
                        if let Some((_, _, mfid, _)) = trace_closure_def(m, *func)
                            && let Some(slot) = is_non_constructible_member.get_mut(mfid.index())
                        {
                            *slot = true;
                        }
                    }
                    Op::DefineGetterSetterByValue { getter, setter, .. } => {
                        for &acc in [getter, setter] {
                            if let Some((_, _, afid, _)) = trace_closure_def(m, acc)
                                && let Some(slot) =
                                    is_non_constructible_member.get_mut(afid.index())
                            {
                                *slot = true;
                            }
                        }
                    }
                    Op::CreateGenerator { func } => {
                        if let Some((_, _, step_fid, _)) = trace_closure_def(m, *func)
                            && let Some(s) = is_gen_step.get_mut(step_fid.index())
                        {
                            *s = true;
                        }
                    }
                    Op::Call { callee, args, .. } => {
                        if let Some((_, _, cfid, _)) = trace_closure_def(m, *callee) {
                            if create_gen_fids.contains(&cfid) {
                                calls_create_gen[fi] = true;
                                if let Some(&arg0) = args.first()
                                    && let Some((_, _, step_fid, _)) = trace_closure_def(m, arg0)
                                    && let Some(s) = is_gen_step.get_mut(step_fid.index())
                                {
                                    *s = true;
                                }
                            } else if spawn_async_fids.contains(&cfid) {
                                calls_spawn_async[fi] = true;
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        let uses_slot_func =
            fd.frame_abi.slots.func && fd.params.first().is_some_and(|p| used_in_rpo.contains(p));
        let uses_load_fn = load_fn_results.iter().any(|rv| used_in_rpo.contains(rv));
        func_needs_env_wrap[fi] = uses_slot_func || uses_load_fn || has_super_prop;
        func_needs_parent_env[fi] =
            func_uses_enclosing_env[fi] || needs_mutable_cur_env_reg(m, &rpo);
        func_rpos.push(rpo);
    }

    for rpo in &func_rpos {
        for &bb in rpo {
            let Some(blk) = m.block(bb) else {
                continue;
            };
            for &iid in &blk.insts {
                let Some(inst) = m.inst(iid) else {
                    continue;
                };
                if let Op::DefineFunc { body, .. } = &inst.op {
                    let b_idx = body.index();
                    if b_idx >= fn_count
                        || create_gen_fids.contains(body)
                        || spawn_async_fids.contains(body)
                        || check_this_uninit_fids.contains(body)
                        || is_gen_step[b_idx]
                    {
                        continue;
                    }
                    if inst
                        .result
                        .is_some_and(|dv| is_exclusive_home_bound_def(m, rpo, dv))
                    {
                        home_bound_sites[b_idx] += 1;
                    } else {
                        self_only_sites[b_idx] += 1;
                    }
                }
            }
        }
    }

    let mut has_self_env = vec![false; fn_count];
    let mut has_home_obj = vec![false; fn_count];
    for fi in 0..fn_count {
        let wrap = func_needs_env_wrap[fi]
            && !is_root_func[fi]
            && !prepared.func_overrides.contains_key(&fi)
            && !is_gen_step[fi]
            && (home_bound_sites[fi] + self_only_sites[fi] > 0);
        has_self_env[fi] = wrap;
        has_home_obj[fi] = wrap && home_bound_sites[fi] > 0 && self_only_sites[fi] == 0;
    }

    build_v99_container(
        m,
        opts,
        prepared.lowered_coro_count,
        &prepared.func_overrides,
        prepared.marker_create_gen_fid,
        prepared.marker_spawn_async_fid,
        global_fid,
        use_static_cjs,
        &is_root_func,
        &is_class_ctor,
        &is_ir_base_class_ctor,
        &is_non_constructible_member,
        &calls_create_gen,
        &calls_spawn_async,
        &func_needs_parent_env,
        &has_self_env,
        &has_home_obj,
        &create_gen_fids,
        &spawn_async_fids,
        &check_this_uninit_fids,
        &metro_module_ids,
    )
}
fn hbc_string_from_sym(m: &Module, sym: Option<Sym>) -> HbcString {
    if let Some(s) = sym
        && let Some(utf8) = m.sym.as_str(s)
    {
        if utf8.is_ascii() {
            return HbcString::from_latin1(utf8.as_bytes(), false, None);
        }
        let units: Vec<u16> = utf8.encode_utf16().collect();
        return HbcString::from_utf16_units(&units, false, None);
    }
    HbcString::from_latin1(b"<unknown>", false, None)
}

#[allow(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "cohesive module container + DebugInfo assembly over pre-scanned tables"
)]
fn build_v99_container(
    m: &Module,
    opts: &LowerOptions,
    coroutines_lowered: usize,
    func_overrides: &HashMap<usize, (FuncKind, ProhibitInvoke)>,
    marker_create_gen_fid: Option<FuncId>,
    marker_spawn_async_fid: Option<FuncId>,
    global_fid: FuncId,
    use_static_cjs: bool,
    is_root_func: &[bool],
    is_class_ctor: &[bool],
    is_ir_base_class_ctor: &[bool],
    is_non_constructible_member: &[bool],
    calls_create_gen: &[bool],
    calls_spawn_async: &[bool],
    func_needs_parent_env: &[bool],
    has_self_env: &[bool],
    has_home_obj: &[bool],
    create_gen_fids: &[FuncId],
    spawn_async_fids: &[FuncId],
    check_this_uninit_fids: &[FuncId],
    metro_module_ids: &BTreeMap<Sym, u32>,
) -> Result<(HbcBuilder, LowerStats), LowerError> {
    let mut pool = PoolInterner::new(m);
    pool.builder
        .set_global_code_index(FunctionId(global_fid.index() as u32));

    let max_explicit = m
        .module_records
        .iter()
        .filter(|rec| {
            rec.entry_func
                .is_some_and(|ef| ef.index() < m.functions.len())
        })
        .filter_map(|rec| match rec.kind {
            ModuleRecordKind::Metro { module_id }
            | ModuleRecordKind::Cjs {
                module_id: Some(module_id),
            } => Some(module_id),
            _ => None,
        })
        .max();
    let mut next_auto_mod_id: Option<u32> = max_explicit.map_or(Some(0u32), |mx| mx.checked_add(1));
    let mut seen_static_mod_ids: HashSet<u32> = HashSet::new();
    for rec in &m.module_records {
        let Some(ef) = rec.entry_func else {
            continue;
        };
        if ef.index() >= m.functions.len() {
            continue;
        }
        let function_id = FunctionId(ef.index() as u32);
        if use_static_cjs {
            let module_id = match rec.kind {
                ModuleRecordKind::Metro { module_id }
                | ModuleRecordKind::Cjs {
                    module_id: Some(module_id),
                } => module_id,
                _ => {
                    let id =
                        next_auto_mod_id.ok_or_else(|| LowerError::UnsupportedInstruction {
                            func: ef,
                            message: "static CJS module_id overflow".into(),
                        })?;
                    next_auto_mod_id = id.checked_add(1);
                    id
                }
            };
            if !seen_static_mod_ids.insert(module_id) {
                return Err(LowerError::UnsupportedInstruction {
                    func: ef,
                    message: format!("duplicate static CJS module_id {module_id}"),
                });
            }
            pool.builder.add_cjs_module(CjsModuleEntry::Static {
                module_id,
                function_id,
            });
        } else {
            let filename_id = pool.intern_sym(m, rec.name, false);
            pool.builder.add_cjs_module(CjsModuleEntry::Dynamic {
                filename_id,
                function_id,
            });
        }
    }

    let info = ModuleLowerInfo {
        is_root_func,
        is_ir_base_class_ctor,
        func_needs_parent_env,
        has_self_env,
        has_home_obj,
        create_gen_fids,
        spawn_async_fids,
        check_this_uninit_fids,
        metro_module_ids,
    };

    let mut next_template_id = 0u32;
    let mut next_string_switch_id = 0u32;
    let mut total_insts = 0usize;

    let mut dbg_filenames: Vec<HbcString> = Vec::new();
    let mut dbg_fname_ids: BTreeMap<Option<Sym>, u32> = BTreeMap::new();
    let mut dbg_regions: Vec<DebugFileRegion> = Vec::new();
    let mut dbg_blocks: Vec<FunctionSourceLocations> = Vec::new();
    let mut dbg_cursor_bytes = 0u32;

    for (fi, fd) in m.functions.iter().enumerate() {
        let fid = FuncId::new(idx_u32(fi)?);
        let name_id = pool.intern_sym(m, fd.name, false);
        let (kind, prohibit_invoke) = if let Some(&ov) = func_overrides.get(&fi) {
            ov
        } else if !is_root_func[fi] && calls_spawn_async[fi] {
            (FuncKind::Async, ProhibitInvoke::ProhibitConstruct)
        } else if !is_root_func[fi] && calls_create_gen[fi] {
            (FuncKind::Generator, ProhibitInvoke::ProhibitConstruct)
        } else if fd.kind == FunctionKind::Constructor || is_class_ctor[fi] {
            (FuncKind::Normal, ProhibitInvoke::ProhibitCall)
        } else if matches!(
            fd.kind,
            FunctionKind::Arrow | FunctionKind::Getter | FunctionKind::Setter
        ) || is_non_constructible_member[fi]
        {
            (FuncKind::Normal, ProhibitInvoke::ProhibitConstruct)
        } else if fd.kind == FunctionKind::Generator {
            (FuncKind::Generator, ProhibitInvoke::ProhibitConstruct)
        } else if matches!(fd.kind, FunctionKind::Async | FunctionKind::AsyncArrow) {
            (FuncKind::Async, ProhibitInvoke::ProhibitConstruct)
        } else {
            (FuncKind::Normal, ProhibitInvoke::ProhibitNone)
        };

        let is_stub = fd.is_external
            || marker_create_gen_fid == Some(fid)
            || marker_spawn_async_fid == Some(fid);

        let (ops, frame_size, param_count_incl_this, eh_labels, inst_locs) = if is_stub {
            (
                vec![
                    HbcOp::LoadConstUndefined { dst: Reg(0) },
                    HbcOp::Ret { value: Reg(0) },
                ],
                1u32,
                1u32,
                Vec::new(),
                Vec::new(),
            )
        } else {
            let alloc = if has_self_env[fi] {
                allocate_registers_ext(m, fid, true, func_needs_parent_env[fi])?
            } else {
                allocate_registers(m, fid)?
            };
            let out = isel::lower_function(
                m,
                &info,
                &mut pool,
                fid,
                fd,
                &alloc,
                &mut next_template_id,
                &mut next_string_switch_id,
            )?;
            (
                out.layout.ops,
                out.frame_size,
                out.param_count_incl_this,
                out.layout.label_exception_handlers,
                out.layout.inst_locs,
            )
        };

        total_insts += ops.len();
        if let Some(src_txt) = fd.debug.as_ref().and_then(|d| d.source_code.as_deref()) {
            let src_sid = pool.intern_str_lit(m, src_txt, false);
            pool.builder
                .add_function_source(FunctionId(fid.index() as u32), src_sid);
        }

        let mut debug_offsets = None;
        let src_file_sym = fd
            .debug
            .as_ref()
            .and_then(|d| d.source_file)
            .or_else(|| m.class(fd.class_id).and_then(|c| c.source_file));
        if opts.emit_debug_info
            && let Some(blk) = build_func_debug_block(
                m,
                fid,
                src_file_sym,
                &ops,
                &inst_locs,
                dbg_cursor_bytes,
                &mut dbg_filenames,
                &mut dbg_fname_ids,
            )?
        {
            if dbg_regions
                .last()
                .is_none_or(|r| r.filename_id != blk.filename_id)
            {
                dbg_regions.push(DebugFileRegion {
                    from_address: dbg_cursor_bytes,
                    filename_id: blk.filename_id,
                    source_mapping_url_id: erek_hbc::DEBUG_V1_INVALID_SOURCE_MAPPING_URL_ID,
                });
            }
            debug_offsets = Some(FunctionDebugOffsets::source_only(dbg_cursor_bytes));
            dbg_cursor_bytes = dbg_cursor_bytes.saturating_add(v1_debug_block_byte_len(&blk));
            dbg_blocks.push(blk);
        }

        let mut spec = FunctionSpec::new(name_id, param_count_incl_this, frame_size, ops);
        spec.strict_mode = fd.modifiers.contains(Modifiers::STRICT);
        spec.kind = kind;
        spec.prohibit_invoke = prohibit_invoke;
        spec.label_exception_handlers = eh_labels;
        spec.debug_offsets = debug_offsets;
        let _ = pool.builder.add_function(spec);
    }

    let mut out_builder = pool.builder;
    if opts.emit_debug_info && !dbg_blocks.is_empty() {
        out_builder.set_debug_info(HbcDebugInfo {
            filenames: dbg_filenames,
            file_regions: dbg_regions,
            function_locations: dbg_blocks,
            ..HbcDebugInfo::default()
        });
    }

    let v1_coro_count = calls_create_gen
        .iter()
        .zip(calls_spawn_async.iter())
        .filter(|&(g, a)| *g || *a)
        .count();

    Ok((
        out_builder,
        LowerStats {
            functions_lowered: m.functions.len(),
            coroutines_lowered: coroutines_lowered.max(v1_coro_count),
            instructions_emitted: total_insts,
            bytes_emitted: 0,
        },
    ))
}
fn idx_u32(idx: usize) -> Result<u32, LowerError> {
    u32::try_from(idx).map_err(|_| LowerError::RegisterOverflow(FuncId::new(u32::MAX)))
}

#[allow(
    clippy::too_many_arguments,
    reason = "cohesive per-function DebugSourceLocation encoder"
)]
fn build_func_debug_block(
    m: &Module,
    fid: FuncId,
    src_sym: Option<Sym>,
    ops: &[HbcOp],
    inst_locs: &[(usize, Loc)],
    block_offset: u32,
    dbg_filenames: &mut Vec<HbcString>,
    dbg_fname_ids: &mut BTreeMap<Option<Sym>, u32>,
) -> Result<Option<FunctionSourceLocations>, LowerError> {
    if inst_locs.is_empty() {
        return Ok(None);
    }

    let enc = encode_isa(HbcVersion::V99, ops, 0).map_err(|source| {
        LowerError::ContainerEncode(erek_hbc::Error::BuilderIsaEncode {
            func_id: fid.index() as u32,
            source,
        })
    })?;

    let filename_id = if let Some(&existing) = dbg_fname_ids.get(&src_sym) {
        existing
    } else {
        let id = dbg_filenames.len() as u32;
        dbg_filenames.push(hbc_string_from_sym(m, src_sym));
        dbg_fname_ids.insert(src_sym, id);
        id
    };

    let mut locations: Vec<DebugSourceLocation> = Vec::with_capacity(inst_locs.len());
    for &(inst_idx, loc) in inst_locs {
        let Some(&addr) = enc.inst_offsets.get(inst_idx) else {
            continue;
        };
        let line = loc.line.max(1);
        let column = loc.column.unwrap_or(1).max(1);
        if let Some(last) = locations.last_mut() {
            if last.address == addr {
                last.line = line;
                last.column = column;
                continue;
            }
            if addr < last.address || (last.line == line && last.column == column) {
                continue;
            }
        }
        locations.push(DebugSourceLocation {
            address: addr,
            filename_id,
            line,
            column,
            statement: 0,
            scope_address: None,
            env_reg: None,
            env_idx: 0,
        });
    }

    let Some(first) = locations.first().copied() else {
        return Ok(None);
    };

    Ok(Some(FunctionSourceLocations {
        offset: block_offset,
        function_id: fid.index() as u32,
        filename_id,
        start_line: first.line,
        start_column: first.column,
        start_env_idx: 0,
        locations,
    }))
}
