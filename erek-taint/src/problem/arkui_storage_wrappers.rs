//! Call-site constant-key specialization for pure thin `AppStorage` /
//! `LocalStorage` forwarding wrappers (`StorageUtil.setOrCreate`,
//! `StorageUtil.get`, multi-branch `has`/`set`/`setOrCreate`, etc.; `#97`, `#99`).

use std::collections::{BTreeMap, BTreeSet, HashSet};

use erek_analysis::dataflow::ifds::CallGraphOracle;
use erek_analysis::dataflow::{ParamBinding, param_binding};
use erek_ir::op::UnOp;
use erek_ir::{
    CallKind, ClassId, Const, ConstId, FuncId, FunctionKind, InstId, LexEnvKind, Module, Op, Sym,
    ValueDef, ValueId,
};

use crate::names::callee_name_candidates_indexed;

use super::arkui_ohos::{
    APP_STORAGE_ANY_SYM, LOCAL_STORAGE_ANY_SYM, StorageChannel, is_sdk_storage_ident,
    member_call_recv_and_name, peel_movs_and_hole_checks, storage_sym,
};
use super::{SiteClass, TaintProblem};

#[derive(Clone, Debug, PartialEq, Eq)]
enum ThinStorageWrapper {
    Writer {
        ch: StorageChannel,
        inner_calls: Vec<InstId>,
        key_arg_idx: usize,
        val_arg_idx: usize,
    },
    Reader {
        ch: StorageChannel,
        inner_calls: Vec<InstId>,
        key_arg_idx: usize,
        default_arg_idx: Option<usize>,
    },
}

impl ThinStorageWrapper {
    #[inline]
    fn inner_calls(&self) -> &[InstId] {
        match self {
            Self::Writer { inner_calls, .. } | Self::Reader { inner_calls, .. } => inner_calls,
        }
    }
}

#[inline]
fn is_nullish_or_bool_const(module: &Module, cid: ConstId) -> bool {
    matches!(
        module.consts.get(cid),
        Some(Const::Hole | Const::Null | Const::LitNull(_) | Const::Undefined | Const::Bool(_))
    )
}

#[inline]
fn is_pure_literal_const(module: &Module, cid: ConstId) -> bool {
    matches!(
        module.consts.get(cid),
        Some(
            Const::Hole
                | Const::Null
                | Const::LitNull(_)
                | Const::Undefined
                | Const::Bool(_)
                | Const::Int8(_)
                | Const::Int32(_)
                | Const::Int64(_)
                | Const::UInt64(_)
                | Const::Float32(_)
                | Const::Number(_)
                | Const::String(_)
                | Const::BigInt(_)
        )
    )
}

#[inline]
fn is_pure_hilog_or_console_name(cand: &str) -> bool {
    let is_hilog_m = |m: &str| {
        matches!(
            m,
            "debug" | "info" | "warn" | "error" | "fatal" | "isLoggable"
        )
    };
    let is_console_m = |m: &str| matches!(m, "debug" | "log" | "info" | "warn" | "error");
    cand.strip_prefix("@ohos.hilog.").is_some_and(is_hilog_m)
        || cand
            .strip_prefix("@kit.PerformanceAnalysisKit.hilog.")
            .is_some_and(is_hilog_m)
        || cand
            .strip_prefix("@kit.PerformanceAnalysisKit.")
            .is_some_and(is_hilog_m)
        || cand.strip_prefix("console.").is_some_and(is_console_m)
}

/// Verify iteratively (zero recursion) that `root` evaluates exclusively to
/// nullish/boolean constants or boolean/void results of `inner_calls` / `has_calls`
/// across `Mov`, `ThrowUndefinedIfHole*`, and `Phi`.
fn check_writer_return_val(
    module: &Module,
    root: ValueId,
    inner_calls: &[InstId],
    has_calls: &[InstId],
) -> bool {
    let mut stack = vec![root];
    let mut seen: Vec<ValueId> = Vec::new();
    let mut saw_leaf = false;
    while let Some(cur) = stack.pop() {
        let pv = peel_movs_and_hole_checks(module, cur);
        if seen.contains(&pv) {
            continue;
        }
        if seen.len() >= 32 {
            return false;
        }
        seen.push(pv);
        let Some(vinfo) = module.value(pv) else {
            return false;
        };
        match vinfo.def {
            ValueDef::Const(cid) if is_nullish_or_bool_const(module, cid) => {
                saw_leaf = true;
            }
            ValueDef::Inst(iid) if inner_calls.contains(&iid) || has_calls.contains(&iid) => {
                saw_leaf = true;
            }
            ValueDef::Inst(iid) => match module.inst(iid).map(|i| &i.op) {
                Some(Op::LoadConst(cid)) if is_nullish_or_bool_const(module, *cid) => {
                    saw_leaf = true;
                }
                Some(Op::Phi { entries }) if !entries.is_empty() => {
                    for (_, inc) in entries {
                        if *inc != pv {
                            stack.push(*inc);
                        }
                    }
                }
                _ => return false,
            },
            _ => return false,
        }
    }
    saw_leaf
}

/// Verify iteratively (zero recursion) that `root` evaluates exclusively to a
/// `Mov`/`Phi` combination of `inner_calls` results, nullish/primitive literal
/// constants, and at most one optional default formal parameter `formals[default_idx]`.
fn check_reader_return_val(
    module: &Module,
    root: ValueId,
    inner_calls: &[InstId],
    formals: &[ValueId],
    default_arg_idx: &mut Option<usize>,
    saw_inner_result: &mut bool,
) -> bool {
    let mut stack = vec![root];
    let mut seen: Vec<ValueId> = Vec::new();
    let mut saw_leaf = false;
    while let Some(cur) = stack.pop() {
        let pv = peel_movs_and_hole_checks(module, cur);
        if seen.contains(&pv) {
            continue;
        }
        if seen.len() >= 32 {
            return false;
        }
        seen.push(pv);
        let Some(vinfo) = module.value(pv) else {
            return false;
        };
        match vinfo.def {
            ValueDef::Const(cid) if is_pure_literal_const(module, cid) => {
                saw_leaf = true;
            }
            ValueDef::Inst(iid) if inner_calls.contains(&iid) => {
                *saw_inner_result = true;
                saw_leaf = true;
            }
            ValueDef::Inst(iid) => match module.inst(iid).map(|i| &i.op) {
                Some(Op::LoadConst(cid)) if is_pure_literal_const(module, *cid) => {
                    saw_leaf = true;
                }
                Some(Op::Phi { entries }) if !entries.is_empty() => {
                    for (_, inc) in entries {
                        if *inc != pv {
                            stack.push(*inc);
                        }
                    }
                }
                _ => return false,
            },
            ValueDef::Param(_) => {
                let Some(di) = formals.iter().position(|&p| p == pv) else {
                    return false;
                };
                if let Some(prev) = *default_arg_idx
                    && prev != di
                {
                    return false;
                }
                *default_arg_idx = Some(di);
                saw_leaf = true;
            }
            _ => return false,
        }
    }
    saw_leaf
}

impl<'m> TaintProblem<'m> {
    fn is_compile_time_const_arg(&self, val: ValueId, allowed_loads: &mut HashSet<InstId>) -> bool {
        let mut stack = vec![val];
        let mut seen: Vec<ValueId> = Vec::new();
        let mut saw_leaf = false;
        while let Some(cur) = stack.pop() {
            let pv = peel_movs_and_hole_checks(self.module, cur);
            if seen.contains(&pv) {
                continue;
            }
            if seen.len() >= 16 {
                return false;
            }
            seen.push(pv);
            let Some(vinfo) = self.module.value(pv) else {
                return false;
            };
            match vinfo.def {
                ValueDef::Const(cid) if is_pure_literal_const(self.module, cid) => {
                    saw_leaf = true;
                }
                ValueDef::Inst(iid) => match self.module.inst(iid).map(|i| &i.op) {
                    Some(Op::LoadConst(cid)) if is_pure_literal_const(self.module, *cid) => {
                        saw_leaf = true;
                    }
                    Some(Op::LoadProp { .. })
                        if self
                            .arkui
                            .prop_index()
                            .and_then(|pi| pi.resolve_const_string_sym(self.module, pv))
                            .is_some() =>
                    {
                        allowed_loads.insert(iid);
                        saw_leaf = true;
                    }
                    Some(Op::Phi { entries }) if !entries.is_empty() => {
                        for (_, inc) in entries {
                            if *inc != pv {
                                stack.push(*inc);
                            }
                        }
                    }
                    _ => return false,
                },
                _ => return false,
            }
        }
        saw_leaf
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "borrows pre-fetched wrapper parameters and allowed-load accumulator"
    )]
    fn verify_aux_logging_call(
        &self,
        wfid: FuncId,
        f_cid: ClassId,
        call_iid: InstId,
        call_inst: &erek_ir::Inst,
        formals: &[ValueId],
        this_val: Option<ValueId>,
        allowed_loads: &mut HashSet<InstId>,
    ) -> bool {
        let Op::Call {
            callee,
            this: inner_this,
            args: inner_args,
            kind: CallKind::Direct | CallKind::Dynamic,
        } = &call_inst.op
        else {
            return false;
        };

        let mut local_loads: Vec<InstId> = Vec::new();
        let mut allowed_recv_vals: Vec<ValueId> = Vec::new();
        {
            let mut stack = vec![*callee];
            let mut visited: Vec<ValueId> = Vec::new();
            let mut any_leaf = false;
            while let Some(raw_v) = stack.pop() {
                let cur = peel_movs_and_hole_checks(self.module, raw_v);
                if visited.contains(&cur) {
                    continue;
                }
                if visited.len() >= 16 {
                    return false;
                }
                visited.push(cur);
                let Some(ValueDef::Inst(diid)) = self.module.value(cur).map(|v| v.def) else {
                    return false;
                };
                match self.module.inst(diid).map(|i| &i.op) {
                    Some(Op::LoadProp { object, .. }) => {
                        local_loads.push(diid);
                        allowed_recv_vals.push(peel_movs_and_hole_checks(self.module, *object));
                        stack.push(*object);
                    }
                    Some(Op::Phi { entries }) if !entries.is_empty() => {
                        for (_, inc) in entries {
                            stack.push(*inc);
                        }
                    }
                    Some(Op::TryGetGlobal { name, .. }) => {
                        if self.global_stores.contains_key(name)
                            || (self.has_dyn_global_store
                                && !matches!(
                                    self.module.sym.resolve(*name),
                                    Some(
                                        "console"
                                            | "AppStorage"
                                            | "LocalStorage"
                                            | "Environment"
                                            | "PersistentStorage"
                                    )
                                ))
                        {
                            return false;
                        }
                        any_leaf = true;
                    }
                    Some(Op::LoadModuleVar { index, kind }) if !kind.is_local() => {
                        if !self
                            .links
                            .external_load(f_cid, *index)
                            .is_some_and(|t| t.slots.is_empty() && t.namespace_classes.is_empty())
                        {
                            return false;
                        }
                        any_leaf = true;
                    }
                    Some(Op::GetModuleNamespace { index }) => {
                        if self.links.namespace_target(f_cid, *index).is_some() {
                            return false;
                        }
                        any_leaf = true;
                    }
                    _ => return false,
                }
            }
            if !any_leaf {
                return false;
            }
        }

        if let Some(tv) = *inner_this {
            let ptv = peel_movs_and_hole_checks(self.module, tv);
            if !allowed_recv_vals.contains(&ptv)
                && !self.is_compile_time_const_arg(tv, allowed_loads)
            {
                return false;
            }
        }

        let cands = callee_name_candidates_indexed(
            self.module,
            &self.links,
            Some(&self.prop_stores),
            wfid,
            *callee,
        );
        if cands.is_empty() || !cands.iter().all(|c| is_pure_hilog_or_console_name(c)) {
            return false;
        }

        let matches_sink = self.call_matches_sink_leaf(wfid, call_iid, call_inst);
        for &arg_v in inner_args {
            if self.is_compile_time_const_arg(arg_v, allowed_loads) {
                continue;
            }
            if matches_sink {
                // Soundness invariant: never bypass a configured logging sink
                // (`@ohos.hilog.*` in `ohos_preset()`) when any argument is dynamic!
                return false;
            }
            let pa = peel_movs_and_hole_checks(self.module, arg_v);
            if Some(pa) == this_val || !formals.contains(&pa) {
                return false;
            }
        }

        allowed_loads.extend(local_loads);
        true
    }

    fn extract_storage_recv_load(
        &self,
        wfid: FuncId,
        callee: ValueId,
        inner_this: Option<ValueId>,
        this_val: Option<ValueId>,
        allowed_loads: &mut HashSet<InstId>,
        recv_specs: &mut Vec<(ValueId, Sym)>,
    ) -> Option<ValueId> {
        let pcal = peel_movs_and_hole_checks(self.module, callee);
        let ValueDef::Inst(method_load_iid) = self.module.value(pcal)?.def else {
            return None;
        };
        let Op::LoadProp {
            object: raw_recv, ..
        } = &self.module.inst(method_load_iid)?.op
        else {
            return None;
        };
        let recv_obj = peel_movs_and_hole_checks(self.module, *raw_recv);
        if inner_this.is_some_and(|t| peel_movs_and_hole_checks(self.module, t) != recv_obj) {
            return None;
        }
        if let ValueDef::Inst(riid) = self.module.value(recv_obj)?.def
            && let Some(Op::LoadProp {
                object: rbase,
                name: rprop,
            }) = self.module.inst(riid).map(|i| &i.op)
        {
            if !self.callgraph.callees_of_call_at(riid).is_empty() {
                return None;
            }
            let pb = peel_movs_and_hole_checks(self.module, *rbase);
            if Some(pb) == this_val
                && let Some(prop_idx) = self.arkui.prop_index()
                && let Some(csite) = self.arkui.func_class_site(wfid)
                && prop_idx.bridge_for(csite, *rprop).is_some()
            {
                return None;
            }
            let spec = (pb, *rprop);
            if !recv_specs.contains(&spec) {
                recv_specs.push(spec);
            }
            allowed_loads.insert(riid);
        }
        allowed_loads.insert(method_load_iid);
        Some(recv_obj)
    }

    fn recognize_thin_storage_wrapper(&self, wfid: FuncId) -> Option<ThinStorageWrapper> {
        if Some(wfid) == self.harness.fid
            || self.direct_zero_sources.get(wfid.index())
            || self.variadic_ops.contains_key(&wfid)
            || self.param_seeds.iter().any(|&(f, _)| f == wfid)
        {
            return None;
        }
        let fd = self.module.func(wfid)?;
        if fd.is_external
            || fd.blocks.is_empty()
            || !matches!(
                fd.kind,
                FunctionKind::Function
                    | FunctionKind::Arrow
                    | FunctionKind::Getter
                    | FunctionKind::Setter
            )
        {
            return None;
        }
        let ParamBinding::Precise {
            this_slot,
            formal_base,
        } = param_binding(self.module, wfid)
        else {
            return None;
        };
        let formals = fd.params.get(formal_base..)?;
        if formals.is_empty() {
            return None;
        }
        let this_val = this_slot.and_then(|s| fd.params.get(s).copied());
        let f_cid = self.links.func_class(wfid).unwrap_or(fd.class_id);

        let mut all_calls: Vec<InstId> = Vec::new();
        for &b in &fd.blocks {
            let bb = self.module.block(b)?;
            for &iid in &bb.insts {
                let inst = self.module.inst(iid)?;
                if matches!(inst.op, Op::Call { .. }) {
                    all_calls.push(iid);
                }
            }
        }
        if all_calls.is_empty() {
            return None;
        }

        let mut allowed_loads: HashSet<InstId> = HashSet::new();
        let mut recv_specs: Vec<(ValueId, Sym)> = Vec::new();
        let mut write_specs: Vec<(InstId, StorageChannel, usize, usize)> = Vec::new();
        let mut read_specs: Vec<(InstId, StorageChannel, usize)> = Vec::new();
        let mut has_calls: Vec<InstId> = Vec::new();
        let mut pending_has_calls: Vec<InstId> = Vec::new();
        let mut aux_calls: HashSet<InstId> = HashSet::new();

        for &call_iid in &all_calls {
            let call_inst = self.module.inst(call_iid)?;
            if !self.callgraph.callees_of_call_at(call_iid).is_empty()
                || self.gap_edges.contains_key(&call_iid)
                || self.source_cb_edges.contains_key(&call_iid)
                || self.call_return_sources.contains(&call_iid)
            {
                return None;
            }
            let Op::Call {
                callee,
                this: inner_this,
                args: inner_args,
                kind: CallKind::Direct | CallKind::Dynamic,
            } = &call_inst.op
            else {
                return None;
            };

            if let Some(&ch) = self.arkui.confirmed_storage_writes.get(&call_iid) {
                if self.call_matches_sink_leaf(wfid, call_iid, call_inst) || inner_args.len() != 2 {
                    return None;
                }
                let _ = self.extract_storage_recv_load(
                    wfid,
                    *callee,
                    *inner_this,
                    this_val,
                    &mut allowed_loads,
                    &mut recv_specs,
                )?;
                let pk = peel_movs_and_hole_checks(self.module, inner_args[0]);
                let pv = peel_movs_and_hole_checks(self.module, inner_args[1]);
                if Some(pk) == this_val || Some(pv) == this_val {
                    return None;
                }
                let key_idx = formals.iter().position(|&p| p == pk)?;
                let val_idx = formals.iter().position(|&p| p == pv)?;
                if key_idx == val_idx {
                    return None;
                }
                write_specs.push((call_iid, ch, key_idx, val_idx));
                continue;
            }

            if let Some(&ch) = self.arkui.confirmed_storage_reads.get(&call_iid) {
                if self.call_matches_sink_leaf(wfid, call_iid, call_inst) || inner_args.len() != 1 {
                    return None;
                }
                let _ = self.extract_storage_recv_load(
                    wfid,
                    *callee,
                    *inner_this,
                    this_val,
                    &mut allowed_loads,
                    &mut recv_specs,
                )?;
                let pk = peel_movs_and_hole_checks(self.module, inner_args[0]);
                if Some(pk) == this_val {
                    return None;
                }
                let key_idx = formals.iter().position(|&p| p == pk)?;
                read_specs.push((call_iid, ch, key_idx));
                continue;
            }

            if !self.call_matches_sink_leaf(wfid, call_iid, call_inst)
                && inner_args.len() == 1
                && let Some((_, "has" | "Has" | "hasProp" | "HasProp")) =
                    member_call_recv_and_name(self.module, *callee, *inner_this)
            {
                let pk = peel_movs_and_hole_checks(self.module, inner_args[0]);
                let valid_key = (Some(pk) != this_val && formals.contains(&pk))
                    || self.is_compile_time_const_arg(inner_args[0], &mut allowed_loads);
                if valid_key {
                    pending_has_calls.push(call_iid);
                    has_calls.push(call_iid);
                    aux_calls.insert(call_iid);
                    continue;
                }
            }

            if self.verify_aux_logging_call(
                wfid,
                f_cid,
                call_iid,
                call_inst,
                formals,
                this_val,
                &mut allowed_loads,
            ) {
                aux_calls.insert(call_iid);
                continue;
            }

            return None;
        }

        // Validate every `has` / `hasProp` call targets an unshadowed SDK `AppStorage` /
        // `LocalStorage` identifier or the exact same storage receiver property as the
        // confirmed read/write call.
        for &has_iid in &pending_has_calls {
            let has_inst = self.module.inst(has_iid)?;
            let Op::Call {
                callee,
                this: inner_this,
                ..
            } = &has_inst.op
            else {
                return None;
            };
            let pcal = peel_movs_and_hole_checks(self.module, *callee);
            let ValueDef::Inst(mload_iid) = self.module.value(pcal)?.def else {
                return None;
            };
            let (recv_obj, _) = member_call_recv_and_name(self.module, *callee, *inner_this)?;
            let is_sdk = matches!(
                is_sdk_storage_ident(
                    self.module,
                    &self.links,
                    &self.global_stores,
                    f_cid,
                    recv_obj
                ),
                Some("AppStorage" | "LocalStorage")
            );
            let matches_recv_spec = if !is_sdk
                && let ValueDef::Inst(riid) = self.module.value(recv_obj)?.def
                && let Some(Op::LoadProp {
                    object: rbase,
                    name: rprop,
                }) = self.module.inst(riid).map(|i| &i.op)
                && self.callgraph.callees_of_call_at(riid).is_empty()
            {
                let pb = peel_movs_and_hole_checks(self.module, *rbase);
                if recv_specs.contains(&(pb, *rprop)) {
                    allowed_loads.insert(riid);
                    true
                } else {
                    false
                }
            } else {
                false
            };
            if !is_sdk && !matches_recv_spec {
                return None;
            }
            allowed_loads.insert(mload_iid);
        }

        let is_pure_setup_inst = |iid: InstId, op: &Op| -> bool {
            match op {
                Op::LoadConst(_)
                | Op::Mov { .. }
                | Op::Phi { .. }
                | Op::Compare { .. }
                | Op::CondBranch { .. }
                | Op::Branch { .. }
                | Op::Switch(_)
                | Op::ThrowUndefinedIfHole { .. }
                | Op::ThrowUndefinedIfHoleWithName { .. }
                | Op::LoadGlobalObject
                | Op::LoadModuleVar { .. }
                | Op::GetModuleNamespace { .. }
                | Op::GetEnv { .. }
                | Op::NewLexEnv { .. }
                | Op::NewLexEnvWithName { .. }
                | Op::PopLexEnv => true,
                Op::UnaryOp { op: uop, .. } => {
                    uop.is_boolean_result() || matches!(uop, UnOp::TypeOf | UnOp::Void)
                }
                Op::TryGetGlobal { name, .. } => !self.global_sources.contains(name),
                Op::GetLexVar { kind, .. } => *kind != LexEnvKind::Patch,
                Op::LoadProp { object, name } => {
                    allowed_loads.contains(&iid)
                        || recv_specs
                            .contains(&(peel_movs_and_hole_checks(self.module, *object), *name))
                }
                _ => false,
            }
        };

        if !write_specs.is_empty() && read_specs.is_empty() {
            let (_, ch, key_arg_idx, val_arg_idx) = write_specs[0];
            if !write_specs[1..]
                .iter()
                .all(|&(_, c, k, v)| (c, k, v) == (ch, key_arg_idx, val_arg_idx))
            {
                return None;
            }
            let inner_calls: Vec<InstId> = write_specs.iter().map(|&(iid, ..)| iid).collect();
            for &b in &fd.blocks {
                let bb = self.module.block(b)?;
                for &iid in &bb.insts {
                    if inner_calls.contains(&iid) || aux_calls.contains(&iid) {
                        continue;
                    }
                    let inst = self.module.inst(iid)?;
                    match &inst.op {
                        Op::Return { value: None } => {}
                        Op::Return { value: Some(rv) } => {
                            if !check_writer_return_val(self.module, *rv, &inner_calls, &has_calls)
                            {
                                return None;
                            }
                        }
                        op if is_pure_setup_inst(iid, op) => {}
                        _ => return None,
                    }
                }
            }
            return Some(ThinStorageWrapper::Writer {
                ch,
                inner_calls,
                key_arg_idx,
                val_arg_idx,
            });
        }

        if !read_specs.is_empty() && write_specs.is_empty() {
            let (_, ch, key_arg_idx) = read_specs[0];
            if !read_specs[1..]
                .iter()
                .all(|&(_, c, k)| (c, k) == (ch, key_arg_idx))
            {
                return None;
            }
            let inner_calls: Vec<InstId> = read_specs.iter().map(|&(iid, ..)| iid).collect();
            let mut default_arg_idx: Option<usize> = None;
            let mut saw_inner_result = false;
            for &b in &fd.blocks {
                let bb = self.module.block(b)?;
                for &iid in &bb.insts {
                    if inner_calls.contains(&iid) || aux_calls.contains(&iid) {
                        continue;
                    }
                    let inst = self.module.inst(iid)?;
                    match &inst.op {
                        Op::Return { value: None } => {}
                        Op::Return { value: Some(rv) } => {
                            if !check_reader_return_val(
                                self.module,
                                *rv,
                                &inner_calls,
                                formals,
                                &mut default_arg_idx,
                                &mut saw_inner_result,
                            ) {
                                return None;
                            }
                        }
                        op if is_pure_setup_inst(iid, op) => {}
                        _ => return None,
                    }
                }
            }
            if !saw_inner_result {
                return None;
            }
            return Some(ThinStorageWrapper::Reader {
                ch,
                inner_calls,
                key_arg_idx,
                default_arg_idx,
            });
        }

        None
    }

    /// Specialize resolved constant-key call sites to pure thin `AppStorage` /
    /// `LocalStorage` forwarding wrappers and prune `ANY_SYM` footprints of
    /// IFDS-unreachable wrapper bodies (`#97`, `#99`).
    pub(super) fn specialize_thin_arkui_storage_wrappers(&mut self) {
        if self.arkui.confirmed_storage_writes.is_empty()
            && self.arkui.confirmed_storage_reads.is_empty()
        {
            return;
        }

        let mut cand_wfids: BTreeSet<FuncId> = BTreeSet::new();
        for &iid in self
            .arkui
            .confirmed_storage_writes
            .keys()
            .chain(self.arkui.confirmed_storage_reads.keys())
        {
            if let Some(fid) = self.links.inst_func(self.module, iid) {
                cand_wfids.insert(fid);
            }
        }

        let mut wrappers: BTreeMap<FuncId, ThinStorageWrapper> = BTreeMap::new();
        for wfid in cand_wfids {
            if let Some(spec) = self.recognize_thin_storage_wrapper(wfid) {
                wrappers.insert(wfid, spec);
            }
        }
        if wrappers.is_empty() {
            return;
        }

        let has_extra_summaries = !self.config.extra_summaries.is_empty();
        let mut new_writes: Vec<(InstId, Sym, ValueId)> = Vec::new();
        let mut new_reads: Vec<(InstId, FuncId, Sym, Option<ValueId>)> = Vec::new();
        let mut specialized_sites: HashSet<InstId> = HashSet::new();

        for (&wfid, spec) in &wrappers {
            let mut caller_sites: Vec<InstId> = self.callgraph.callers_of(wfid).to_vec();
            caller_sites.sort_unstable();
            caller_sites.dedup();

            for call_iid in caller_sites {
                let Some(call_inst) = self.module.inst(call_iid) else {
                    continue;
                };
                let Some(caller_fid) = self.links.func_of_block(call_inst.block) else {
                    continue;
                };
                if Some(caller_fid) == self.harness.fid {
                    continue;
                }
                let Op::Call {
                    args,
                    kind: CallKind::Direct | CallKind::Dynamic,
                    ..
                } = &call_inst.op
                else {
                    continue;
                };
                if self.callgraph.callees_of_call_at(call_iid) != [wfid]
                    || self.call_resolution_incomplete(call_iid)
                    || self.gap_edges.contains_key(&call_iid)
                    || self.arkui.has_custom_call_flow(call_iid)
                    || self.source_cb_edges.contains_key(&call_iid)
                    || self.call_return_sources.contains(&call_iid)
                    || self.call_matches_sink_leaf(caller_fid, call_iid, call_inst)
                {
                    continue;
                }
                if has_extra_summaries
                    && matches!(
                        self.compute_class(call_iid, true).0,
                        SiteClass::Summary { .. }
                    )
                {
                    continue;
                }
                let Some(prop_idx) = self.arkui.prop_index() else {
                    continue;
                };
                match spec {
                    ThinStorageWrapper::Writer {
                        ch,
                        key_arg_idx,
                        val_arg_idx,
                        ..
                    } => {
                        let Some(&kv) = args.get(*key_arg_idx) else {
                            continue;
                        };
                        let Some(&val_v) = args.get(*val_arg_idx) else {
                            continue;
                        };
                        let Some(const_k) = prop_idx.resolve_const_string_sym(self.module, kv)
                        else {
                            continue;
                        };
                        let ssym = storage_sym(*ch, const_k);
                        new_writes.push((call_iid, ssym, val_v));
                        specialized_sites.insert(call_iid);
                    }
                    ThinStorageWrapper::Reader {
                        ch,
                        key_arg_idx,
                        default_arg_idx,
                        ..
                    } => {
                        let Some(&kv) = args.get(*key_arg_idx) else {
                            continue;
                        };
                        let Some(const_k) = prop_idx.resolve_const_string_sym(self.module, kv)
                        else {
                            continue;
                        };
                        let ssym = storage_sym(*ch, const_k);
                        let def_v = default_arg_idx.and_then(|di| args.get(di).copied());
                        new_reads.push((call_iid, caller_fid, ssym, def_v));
                        specialized_sites.insert(call_iid);
                    }
                }
            }
        }

        if specialized_sites.is_empty() {
            return;
        }

        for &(call_iid, ssym, val_v) in &new_writes {
            let list = self.arkui.channel_write_calls.entry(call_iid).or_default();
            if !list.contains(&(ssym, val_v)) {
                list.push((ssym, val_v));
            }
            self.arkui
                .channel_value_operands
                .push((ssym, call_iid, val_v));
        }
        for &(call_iid, caller_fid, ssym, def_opt) in &new_reads {
            self.arkui.channel_read_calls.insert(call_iid, ssym);
            self.arkui.provide_global_readers.push((ssym, caller_fid));
            if let Some(def_v) = def_opt {
                self.arkui.wrapper_init_args.insert(call_iid, def_v);
            }
        }
        self.arkui
            .specialized_thin_storage_calls
            .extend(specialized_sites.iter().copied());

        // Prune internal `inner_calls` `ANY_SYM` footprints for wrapper bodies that
        // are 100% IFDS-unreachable: not in `initial_seeds` (`direct_zero_sources` /
        // `param_seeds`; pure external leaf calls guarantee `zero_needed[wfid] == false`),
        // zero `rev_gap_callers`, and 100% of `callgraph.callers_of(wfid)` specialized
        // (including rejecting harness callers via line 455).
        let mut pruned_wfids: BTreeSet<FuncId> = BTreeSet::new();
        let mut pruned_inner_calls: HashSet<InstId> = HashSet::new();
        for (&wfid, spec) in &wrappers {
            let callers = self.callgraph.callers_of(wfid);
            if callers.is_empty()
                || self.rev_gap_callers.contains_key(&wfid)
                || self.direct_zero_sources.get(wfid.index())
                || self.param_seeds.iter().any(|&(f, _)| f == wfid)
            {
                continue;
            }
            if callers
                .iter()
                .all(|cs| self.arkui.specialized_thin_storage_calls.contains(cs))
            {
                pruned_wfids.insert(wfid);
                pruned_inner_calls.extend(spec.inner_calls().iter().copied());
            }
        }

        for &inner_call in &pruned_inner_calls {
            self.arkui.channel_write_calls.remove(&inner_call);
            self.arkui.channel_read_calls.remove(&inner_call);
            self.arkui.confirmed_storage_writes.remove(&inner_call);
            self.arkui.confirmed_storage_reads.remove(&inner_call);
            self.arkui
                .pruned_thin_storage_inner_calls
                .insert(inner_call);
        }

        if !pruned_inner_calls.is_empty() {
            self.arkui
                .channel_value_operands
                .retain(|&(_, iid, _)| !pruned_inner_calls.contains(&iid));
            self.arkui
                .post_read_dyn_loads
                .retain(|&(iid, _)| !pruned_inner_calls.contains(&iid));
        }
        self.arkui
            .channel_value_operands
            .sort_by_key(|&(s, i, v)| (s, i, v));
        self.arkui.channel_value_operands.dedup();

        self.arkui.channel_writes_by_sym.clear();
        for &(sym, iid, val) in &self.arkui.channel_value_operands {
            self.arkui
                .channel_writes_by_sym
                .entry(sym)
                .or_default()
                .push((iid, val));
        }

        if !pruned_wfids.is_empty() {
            self.arkui
                .provide_global_readers
                .retain(|&(_, fid)| !pruned_wfids.contains(&fid));
        }
        self.arkui.provide_global_readers.sort_unstable();
        self.arkui.provide_global_readers.dedup();

        if !pruned_wfids.is_empty() || !pruned_inner_calls.is_empty() {
            self.arkui.dynamic_app_storage_reader_funcs = self
                .arkui
                .provide_global_readers
                .iter()
                .filter_map(|&(sym, fid)| (sym == APP_STORAGE_ANY_SYM).then_some(fid))
                .collect();
            self.arkui.dynamic_local_storage_reader_funcs = self
                .arkui
                .provide_global_readers
                .iter()
                .filter_map(|&(sym, fid)| (sym == LOCAL_STORAGE_ANY_SYM).then_some(fid))
                .collect();

            let mut dyn_app_w = false;
            let mut dyn_local_w = !self.arkui.local_storage_new_inits.is_empty();
            for &(csym, _, _) in &self.arkui.channel_value_operands {
                if csym == APP_STORAGE_ANY_SYM {
                    dyn_app_w = true;
                } else if csym == LOCAL_STORAGE_ANY_SYM {
                    dyn_local_w = true;
                }
            }
            for &(_, csym) in &self.arkui.post_read_dyn_loads {
                if csym == APP_STORAGE_ANY_SYM {
                    dyn_app_w = true;
                } else if csym == LOCAL_STORAGE_ANY_SYM {
                    dyn_local_w = true;
                }
            }
            self.arkui.has_dynamic_app_storage_writer = dyn_app_w;
            self.arkui.has_dynamic_local_storage_writer = dyn_local_w;
        }
    }
}
