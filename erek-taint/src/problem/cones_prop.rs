//! Property touch/read/write/unknown-read cones (`PropTouchIndex`) and `this`
//! return/escape bitmask propagation (`ensure_this_ret_or_esc`) for [`TaintProblem`].

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

use erek_analysis::dataflow::const_string_sym;
use erek_analysis::dataflow::heap::{AllocSiteSet, FieldKey};
use erek_analysis::dataflow::ifds::CallGraphOracle;
use erek_ir::op::SuperKey;
use erek_ir::{CallKind, FuncId, InstId, Op, Sym, ValueId};

use crate::names::call_base_value;
use crate::oracle::Oracle;

use super::indexes::is_any_index_compatible_prop_str;
use super::lex_env::is_synthetic_slot_sym;
use super::{FuncBitSet, ParamBinding, SiteClass, TaintProblem, param_binding};

pub(super) const MAX_FORMALS: usize = 15;

pub(super) struct PropTouchIndex {
    pub(super) by_prop: HashMap<Sym, Vec<FuncId>>,
    pub(super) readers_by_prop: HashMap<Sym, Vec<FuncId>>,
    pub(super) writers_by_prop: HashMap<Sym, Vec<FuncId>>,
    pub(super) unk_readers_by_prop: HashMap<Sym, Vec<FuncId>>,
    #[cfg(test)]
    pub(super) unk_named_wild_funcs: Vec<FuncId>,
    pub(super) dyn_touch_cone: FuncBitSet,
    pub(super) dyn_idx_touch_cone: FuncBitSet,
    pub(super) dyn_read_cone: FuncBitSet,
    pub(super) dyn_idx_read_cone: FuncBitSet,
    pub(super) unk_wild_cone: FuncBitSet,
    pub(super) unk_wild_idx_cone: FuncBitSet,
    pub(super) indirect_param_write_cone: FuncBitSet,
}

impl<'m> TaintProblem<'m> {
    pub(super) fn ensure_this_ret_or_esc(&self) {
        if self.param_ret_or_esc.borrow().is_some() {
            return;
        }
        let n_funcs = self.module.functions.len();
        let mut func_ret_mask = vec![0u16; n_funcs];
        let mut func_esc_mask = vec![0u16; n_funcs];
        let mut queue = VecDeque::with_capacity(n_funcs);
        let mut in_queue = vec![false; n_funcs];

        for (fi, fd) in self.module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            if Some(fid) == self.harness.fid || fd.is_external || fd.blocks.is_empty() {
                continue;
            }
            if matches!(param_binding(self.module, fid), ParamBinding::OverApproxAll) {
                func_ret_mask[fi] = u16::MAX;
                func_esc_mask[fi] = u16::MAX;
                continue;
            }
            in_queue[fi] = true;
            queue.push_back(fid);
        }

        while let Some(cur_fid) = queue.pop_front() {
            let fi = cur_fid.index();
            in_queue[fi] = false;
            let Some(fd) = self.module.func(cur_fid) else {
                continue;
            };
            let ParamBinding::Precise {
                this_slot,
                formal_base,
            } = param_binding(self.module, cur_fid)
            else {
                continue;
            };
            let mut val_mask: HashMap<ValueId, u16> = HashMap::new();
            if let Some(ts) = this_slot
                && let Some(&tv) = fd.params.get(ts)
            {
                val_mask.insert(tv, 1u16);
            }
            for (i, &pv) in fd
                .params
                .iter()
                .skip(formal_base)
                .take(MAX_FORMALS)
                .enumerate()
            {
                val_mask
                    .entry(pv)
                    .and_modify(|m| *m |= 1u16 << (1 + i))
                    .or_insert(1u16 << (1 + i));
            }
            if val_mask.is_empty() {
                continue;
            }

            let mut local_changed = true;
            while local_changed {
                local_changed = false;
                for &b in &fd.blocks {
                    let Some(bb) = self.module.block(b) else {
                        continue;
                    };
                    for &iid in &bb.insts {
                        let Some(inst) = self.module.inst(iid) else {
                            continue;
                        };
                        let Some(res) = inst.result else {
                            continue;
                        };
                        let mut add_m = 0u16;
                        match &inst.op {
                            Op::Mov { src }
                            | Op::Await { value: src }
                            | Op::AwaitUncaught { value: src, .. } => {
                                add_m |= val_mask.get(src).copied().unwrap_or(0);
                            }
                            Op::Phi { entries } => {
                                for (_, inc) in entries {
                                    add_m |= val_mask.get(inc).copied().unwrap_or(0);
                                }
                            }
                            Op::ResumeGenerator { genobj } => {
                                for av in self.coroutine_idx.awaited_values(iid) {
                                    add_m |= val_mask.get(av).copied().unwrap_or(0);
                                }
                                if self.coroutine_idx.is_pairing_incomplete(iid) {
                                    add_m |= val_mask.get(genobj).copied().unwrap_or(0);
                                    for av in self.incomplete_coro_suspend_vals(cur_fid) {
                                        add_m |= val_mask.get(av).copied().unwrap_or(0);
                                    }
                                }
                            }
                            Op::Call {
                                this, args, kind, ..
                            } => {
                                if let Some(own_this) = self.reactive.sdk_super_ctor_this(iid) {
                                    add_m |= val_mask.get(&own_this).copied().unwrap_or(0);
                                    if this_slot.is_some() {
                                        add_m |= 1u16;
                                    }
                                } else if self.reactive.is_specialized_thin_channel_call(iid) {
                                    if let Some(init_v) = self.reactive.wrapper_init_arg(iid) {
                                        add_m |= val_mask.get(&init_v).copied().unwrap_or(0);
                                    }
                                } else {
                                    let base_m = call_base_value(self.module, inst)
                                        .and_then(|bv| val_mask.get(&bv).copied())
                                        .unwrap_or(0);
                                    let mut all_ops_m = base_m;
                                    inst.op.for_each_operand(|ov| {
                                        all_ops_m |= val_mask.get(&ov).copied().unwrap_or(0);
                                    });
                                    if all_ops_m != 0
                                        && !self.reactive.suppresses_native_identity(iid)
                                    {
                                        let site_cls = self.compute_class(iid, true).0;
                                        if let SiteClass::Summary { name, .. } = site_cls {
                                            let ret_flow =
                                                self.registry.peek(&name, args.len()).is_some_and(
                                                    |sum| {
                                                        sum.flows.iter().any(|f| {
                                                            matches!(
                                                                f.to,
                                                                crate::summary::Endpoint::Return
                                                                    | crate::summary::Endpoint::ReturnField(_)
                                                            )
                                                        }) || sum.callback.as_ref().is_some_and(
                                                            |g| g.return_to_result.is_some(),
                                                        )
                                                    },
                                                );
                                            if ret_flow
                                                || (self.call_has_body_callee(iid)
                                                    && self.call_resolution_incomplete(iid)
                                                    && self.config.native_identity)
                                            {
                                                add_m |= all_ops_m;
                                            }
                                        } else if self.call_has_body_callee(iid)
                                            && !self.call_resolution_incomplete(iid)
                                            && !self.gap_edges.contains_key(&iid)
                                            && !self.source_cb_edges.contains_key(&iid)
                                            && !matches!(
                                                kind,
                                                CallKind::Apply
                                                    | CallKind::SuperSpread
                                                    | CallKind::NewSpread
                                            )
                                        {
                                            for &sub_fid in self.callgraph.callees_of_call_at(iid) {
                                                let sr = func_ret_mask
                                                    .get(sub_fid.index())
                                                    .copied()
                                                    .unwrap_or(0);
                                                if sr == 0 {
                                                    continue;
                                                }
                                                if (sr & 1) != 0
                                                    && !matches!(
                                                        kind,
                                                        CallKind::New | CallKind::NewSpread
                                                    )
                                                {
                                                    let tm = this
                                                        .and_then(|t| val_mask.get(&t).copied())
                                                        .unwrap_or(0)
                                                        | base_m;
                                                    add_m |= tm;
                                                    if *kind == CallKind::SuperForwardAllArgs {
                                                        if this_slot.is_some() {
                                                            add_m |= 1u16;
                                                        }
                                                        if let Some(&a0) = args.first() {
                                                            add_m |= val_mask
                                                                .get(&a0)
                                                                .copied()
                                                                .unwrap_or(0);
                                                        }
                                                    }
                                                }
                                                for i in 0..MAX_FORMALS {
                                                    if (sr & (1u16 << (1 + i))) == 0 {
                                                        continue;
                                                    }
                                                    if *kind == CallKind::SuperForwardAllArgs {
                                                        add_m |= 1u16 << (1 + i);
                                                    } else if let Some(&av) = args.get(i) {
                                                        add_m |=
                                                            val_mask.get(&av).copied().unwrap_or(0);
                                                    }
                                                }
                                            }
                                        } else if self.config.native_identity {
                                            add_m |= all_ops_m;
                                        }
                                    }
                                }
                            }
                            _ => {}
                        }
                        if add_m != 0 {
                            let entry = val_mask.entry(res).or_insert(0);
                            if (*entry | add_m) != *entry {
                                *entry |= add_m;
                                local_changed = true;
                            }
                        }
                    }
                }
            }

            let mask_of = |v: ValueId| -> u16 { val_mask.get(&v).copied().unwrap_or(0) };
            let mut ret_m = func_ret_mask[fi];
            let mut esc_m = func_esc_mask[fi];
            for &b in &fd.blocks {
                let Some(bb) = self.module.block(b) else {
                    continue;
                };
                for &iid in &bb.insts {
                    let Some(inst) = self.module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::Return { value: Some(rv) }
                        | Op::AsyncResolve { value: rv, .. }
                        | Op::AsyncGeneratorResolve { value: rv, .. } => {
                            ret_m |= mask_of(*rv);
                        }
                        Op::Return { value: None }
                        | Op::Mov { .. }
                        | Op::Phi { .. }
                        | Op::Await { .. }
                        | Op::AwaitUncaught { .. }
                        | Op::ResumeGenerator { .. }
                        | Op::LoadConst(_)
                        | Op::Branch { .. }
                        | Op::CondBranch { .. }
                        | Op::Switch(_)
                        | Op::ThrowUndefinedIfHole { .. }
                        | Op::ThrowUndefinedIfHoleWithName { .. }
                        | Op::ThrowIfNotObject { .. }
                        | Op::NewLexEnv { .. }
                        | Op::NewLexEnvWithName { .. }
                        | Op::PopLexEnv
                        | Op::GetEnv { .. }
                        | Op::GetLexVar { .. }
                        | Op::LoadModuleVar { .. }
                        | Op::GetModuleNamespace { .. }
                        | Op::TryGetGlobal { .. }
                        | Op::LoadGlobalObject
                        | Op::AsyncFunctionEnter
                        | Op::Unreachable
                        | Op::LoadProp { .. }
                        | Op::LoadPropIdx { .. }
                        | Op::LoadPrivate { .. }
                        | Op::LoadSuper {
                            key: SuperKey::Name(_),
                            ..
                        }
                        | Op::GetIterator { .. }
                        | Op::GetAsyncIterator { .. }
                        | Op::GetPropIterator { .. } => {}
                        Op::LoadPropDyn { key, .. }
                        | Op::LoadSuper {
                            key: SuperKey::Dynamic(key),
                            ..
                        } => {
                            esc_m |= mask_of(*key);
                        }
                        Op::Call {
                            callee,
                            this,
                            args,
                            kind,
                        } => {
                            if let Some(reactive_esc) = self.reactive_call_this_esc_mask(
                                iid,
                                inst,
                                &val_mask,
                                &func_esc_mask,
                            ) {
                                esc_m |= reactive_esc;
                                continue;
                            }
                            let opaque = !self.call_has_body_callee(iid)
                                || self.call_resolution_incomplete(iid)
                                || self.call_matches_sink_leaf(cur_fid, iid, inst)
                                || self.gap_edges.contains_key(&iid)
                                || self.source_cb_edges.contains_key(&iid)
                                || matches!(
                                    self.compute_class(iid, true).0,
                                    SiteClass::Summary { .. }
                                )
                                || matches!(
                                    kind,
                                    CallKind::Apply | CallKind::SuperSpread | CallKind::NewSpread
                                );
                            if opaque {
                                if let Some(bv) = call_base_value(self.module, inst) {
                                    esc_m |= mask_of(bv);
                                }
                                inst.op.for_each_operand(|ov| esc_m |= mask_of(ov));
                            } else {
                                esc_m |= mask_of(*callee);
                                let base_m = call_base_value(self.module, inst).map_or(0, mask_of);
                                for &sub_fid in self.callgraph.callees_of_call_at(iid) {
                                    let se = func_esc_mask
                                        .get(sub_fid.index())
                                        .copied()
                                        .unwrap_or(u16::MAX);
                                    if let Some(vops) = self.variadic_ops.get(&sub_fid) {
                                        for (ai, &av) in args.iter().enumerate() {
                                            if vops
                                                .iter()
                                                .any(|&(_, ms)| ms.is_none_or(|s| ai >= s as usize))
                                            {
                                                esc_m |= mask_of(av);
                                            }
                                        }
                                    }
                                    if *kind == CallKind::SuperForwardAllArgs {
                                        if (se & 1) != 0 {
                                            if this_slot.is_some() {
                                                esc_m |= 1u16;
                                            }
                                            esc_m |= this.map_or(0, mask_of)
                                                | args.first().copied().map_or(0, mask_of);
                                        }
                                        for i in 0..MAX_FORMALS {
                                            if (se & (1u16 << (1 + i))) != 0 {
                                                esc_m |= 1u16 << (1 + i);
                                            }
                                        }
                                    } else {
                                        if !matches!(kind, CallKind::New | CallKind::NewSpread)
                                            && (se & 1) != 0
                                        {
                                            esc_m |= this.map_or(0, mask_of) | base_m;
                                        }
                                        for (i, &av) in args.iter().enumerate() {
                                            let m = mask_of(av);
                                            if m != 0
                                                && (i >= MAX_FORMALS
                                                    || (se & (1u16 << (1 + i))) != 0)
                                            {
                                                esc_m |= m;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        _ => {
                            inst.op.for_each_operand(|ov| esc_m |= mask_of(ov));
                        }
                    }
                }
            }
            if ret_m != func_ret_mask[fi] || esc_m != func_esc_mask[fi] {
                func_ret_mask[fi] = ret_m;
                func_esc_mask[fi] = esc_m;
                for &call_iid in self.callgraph.callers_of(cur_fid) {
                    if let Some(cinst) = self.module.inst(call_iid)
                        && let Some(cf) = self.links.func_of_block(cinst.block)
                        && Some(cf) != self.harness.fid
                        && cf.index() < n_funcs
                        && !in_queue[cf.index()]
                    {
                        in_queue[cf.index()] = true;
                        queue.push_back(cf);
                    }
                }
            }
        }

        let mut combined = Vec::with_capacity(n_funcs);
        for fi in 0..n_funcs {
            combined.push(func_ret_mask[fi] | func_esc_mask[fi]);
        }
        *self.param_ret_or_esc.borrow_mut() = Some(combined.into_boxed_slice());
    }

    pub(super) fn can_callee_touch_this_prop(&self, prop: Sym, callee: FuncId) -> bool {
        if self.in_path_replay
            || is_synthetic_slot_sym(prop)
            || Some(callee) == self.harness.fid
            || self.can_callee_touch_prop(prop, callee)
        {
            return true;
        }
        self.ensure_this_ret_or_esc();
        self.param_ret_or_esc
            .borrow()
            .as_ref()
            .and_then(|masks| masks.get(callee.index()))
            .is_none_or(|&m| (m & 1) != 0)
    }

    pub(super) fn can_callee_touch_param_prop(
        &self,
        prop: Sym,
        callee: FuncId,
        arg_idx: usize,
    ) -> bool {
        if self.in_path_replay
            || arg_idx >= MAX_FORMALS
            || is_synthetic_slot_sym(prop)
            || Some(callee) == self.harness.fid
            || self.variadic_ops.contains_key(&callee)
            || self.can_callee_touch_prop(prop, callee)
        {
            return true;
        }
        self.ensure_this_ret_or_esc();
        self.param_ret_or_esc
            .borrow()
            .as_ref()
            .and_then(|masks| masks.get(callee.index()))
            .is_none_or(|&m| ((m >> (1 + arg_idx)) & 1) != 0)
    }

    pub(super) fn ensure_prop_touch_index(&self) {
        if self.prop_touch_index.borrow().is_some() {
            return;
        }
        let is_rung0 = matches!(*self.oracle.borrow(), Oracle::Rung0(_));
        let is_rung2 = matches!(*self.oracle.borrow(), Oracle::Rung2(..));
        let mut by_prop: HashMap<Sym, Vec<FuncId>> = HashMap::new();
        let mut readers_by_prop: HashMap<Sym, Vec<FuncId>> = HashMap::new();
        let mut writers_by_prop: HashMap<Sym, Vec<FuncId>> = HashMap::new();
        let mut dyn_funcs: Vec<FuncId> = Vec::new();
        let mut dyn_read_funcs: Vec<FuncId> = Vec::new();
        let mut idx_funcs: Vec<FuncId> = Vec::new();
        let mut idx_read_funcs: Vec<FuncId> = Vec::new();
        let mut unk_readers_by_prop: HashMap<Sym, Vec<FuncId>> = HashMap::new();
        let mut unk_named_wild_funcs: Vec<FuncId> = Vec::new();
        let mut unk_idx_funcs: Vec<FuncId> = Vec::new();
        let mut indirect_param_write_funcs: Vec<FuncId> = Vec::new();
        let mut pending_unk_spreads: Vec<(FuncId, AllocSiteSet, Vec<Sym>)> = Vec::new();
        let push_prop_fn = |map: &mut HashMap<Sym, Vec<FuncId>>, sym: Sym, fid: FuncId| {
            let list = map.entry(sym).or_default();
            if !list.contains(&fid) {
                list.push(fid);
            }
        };
        let recv_has_unknown = |recv: ValueId, iid: InstId| -> bool {
            is_rung0
                || (self.oracle.borrow().site_info_at(recv, iid).has_unknown
                    && !self.cannot_be_user_heap_site(recv)
                    && self.fresh_result_site(recv).is_none()
                    && !self.has_closed_non_unknown_param_sites(recv))
        };
        for (fi, f) in self.module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            if Some(fid) == self.harness.fid || f.blocks.is_empty() || !self.active_funcs.get(fi) {
                continue;
            }
            let mut has_dyn = false;
            let mut has_dyn_read = false;
            let mut has_idx = false;
            let mut has_idx_read = false;
            let mut has_unk_named_wild = false;
            let mut has_unk_idx = false;
            let mut has_indirect_param_write = false;
            for &b in &f.blocks {
                let Some(bb) = self.module.block(b) else {
                    continue;
                };
                for &iid in &bb.insts {
                    let Some(inst) = self.module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::LoadProp { object: recv, name } => {
                            if !self.is_immutable_builtin_numeric_load(iid) {
                                push_prop_fn(&mut by_prop, *name, fid);
                                push_prop_fn(&mut readers_by_prop, *name, fid);
                                if recv_has_unknown(*recv, iid) {
                                    push_prop_fn(&mut unk_readers_by_prop, *name, fid);
                                }
                            }
                        }
                        Op::LoadSuper {
                            key: SuperKey::Name(name),
                            this_value: recv,
                        } => {
                            push_prop_fn(&mut by_prop, *name, fid);
                            push_prop_fn(&mut readers_by_prop, *name, fid);
                            if recv_has_unknown(*recv, iid) {
                                push_prop_fn(&mut unk_readers_by_prop, *name, fid);
                            }
                        }
                        Op::StoreProp { name, .. }
                        | Op::StoreOwnPropName { name, .. }
                        | Op::StoreSuper {
                            key: SuperKey::Name(name),
                            ..
                        } => {
                            push_prop_fn(&mut by_prop, *name, fid);
                            push_prop_fn(&mut writers_by_prop, *name, fid);
                        }
                        Op::LoadPrivate { obj, .. } => {
                            let unk = recv_has_unknown(*obj, iid);
                            for &psym in self.private_fields.syms_at(iid) {
                                push_prop_fn(&mut by_prop, psym, fid);
                                push_prop_fn(&mut readers_by_prop, psym, fid);
                                if unk {
                                    push_prop_fn(&mut unk_readers_by_prop, psym, fid);
                                }
                            }
                        }
                        Op::StorePrivate { .. } | Op::DefinePrivate { .. } => {
                            for &psym in self.private_fields.syms_at(iid) {
                                push_prop_fn(&mut by_prop, psym, fid);
                                push_prop_fn(&mut writers_by_prop, psym, fid);
                            }
                        }
                        Op::LoadPropDyn { object: recv, key } => {
                            match self.classify_dyn_prop_key_precise(*key) {
                                FieldKey::Named(name) => {
                                    push_prop_fn(&mut by_prop, name, fid);
                                    push_prop_fn(&mut readers_by_prop, name, fid);
                                    if recv_has_unknown(*recv, iid) {
                                        push_prop_fn(&mut unk_readers_by_prop, name, fid);
                                    }
                                }
                                FieldKey::AnyIndex => {
                                    has_idx = true;
                                    has_idx_read = true;
                                    if !has_unk_idx && recv_has_unknown(*recv, iid) {
                                        has_unk_idx = true;
                                    }
                                }
                                FieldKey::AnyDynamic => {
                                    has_dyn = true;
                                    has_dyn_read = true;
                                    if !has_unk_named_wild && recv_has_unknown(*recv, iid) {
                                        has_unk_named_wild = true;
                                    }
                                }
                            }
                        }
                        Op::StorePropDyn { key, .. } | Op::StoreOwnPropDyn { key, .. } => {
                            match self.classify_dyn_prop_key_precise(*key) {
                                FieldKey::Named(name) => {
                                    push_prop_fn(&mut by_prop, name, fid);
                                    push_prop_fn(&mut writers_by_prop, name, fid);
                                }
                                FieldKey::AnyIndex => has_idx = true,
                                FieldKey::AnyDynamic => has_dyn = true,
                            }
                        }
                        Op::StorePropIdx { .. } | Op::StoreOwnPropIdx { .. } => {
                            has_idx = true;
                        }
                        Op::LoadSuper {
                            key: SuperKey::Dynamic(_),
                            this_value: recv,
                        } => {
                            has_dyn = true;
                            has_dyn_read = true;
                            if !has_unk_named_wild && recv_has_unknown(*recv, iid) {
                                has_unk_named_wild = true;
                            }
                        }
                        Op::CopyDataProps { dst, src: recv } => {
                            has_dyn = true;
                            has_dyn_read = true;
                            has_indirect_param_write = true;
                            if !has_unk_named_wild && recv_has_unknown(*recv, iid) {
                                if is_rung2 {
                                    let dst_info = self.oracle.borrow().site_info_at(*dst, iid);
                                    if !dst_info.has_unknown && !dst_info.sites.is_empty() {
                                        pending_unk_spreads.push((fid, dst_info.sites, Vec::new()));
                                    } else {
                                        has_unk_named_wild = true;
                                    }
                                } else {
                                    has_unk_named_wild = true;
                                }
                            }
                        }
                        Op::CreateObjectWithExcludedKeys { obj: recv, keys } => {
                            has_dyn = true;
                            has_dyn_read = true;
                            if !has_unk_named_wild && recv_has_unknown(*recv, iid) {
                                if is_rung2 {
                                    if inst.result.is_some() {
                                        let excluded: Vec<Sym> = keys
                                            .iter()
                                            .filter_map(|&kv| const_string_sym(self.module, kv))
                                            .collect();
                                        pending_unk_spreads.push((
                                            fid,
                                            AllocSiteSet::one(iid),
                                            excluded,
                                        ));
                                    }
                                } else {
                                    has_unk_named_wild = true;
                                }
                            }
                        }
                        Op::LoadPropIdx { object: recv, .. }
                        | Op::GetIterator { obj: recv }
                        | Op::ArraySpread { src: recv, .. } => {
                            has_idx = true;
                            has_idx_read = true;
                            if !has_unk_idx && recv_has_unknown(*recv, iid) {
                                has_unk_idx = true;
                            }
                        }
                        Op::Call { args, .. } => {
                            self.reactive.record_prop_touch_at_call(
                                iid,
                                fid,
                                &mut by_prop,
                                &mut writers_by_prop,
                                &mut has_dyn,
                            );
                            if self.call_matches_sink_leaf(fid, iid, inst) {
                                has_dyn = true;
                            } else if let SiteClass::Summary { name, .. } =
                                self.compute_class(iid, true).0
                                && let Some(sum) = self.registry.peek(&name, args.len())
                            {
                                if !sum.flows.is_empty()
                                    || sum.callback.as_ref().is_some_and(|g| !g.enter.is_empty())
                                {
                                    has_dyn = true;
                                }
                                for fl in &sum.flows {
                                    match &fl.to {
                                        crate::summary::Endpoint::Base
                                        | crate::summary::Endpoint::Param(_)
                                        | crate::summary::Endpoint::AnyParamFrom(_) => {
                                            has_indirect_param_write = true;
                                        }
                                        crate::summary::Endpoint::Field(p) => {
                                            match p.elements().first() {
                                                Some(&FieldKey::Named(s)) => {
                                                    push_prop_fn(&mut by_prop, s, fid);
                                                    push_prop_fn(&mut writers_by_prop, s, fid);
                                                }
                                                None => has_indirect_param_write = true,
                                                Some(FieldKey::AnyIndex | FieldKey::AnyDynamic) => {
                                                }
                                            }
                                        }
                                        crate::summary::Endpoint::Return
                                        | crate::summary::Endpoint::ReturnField(_) => {}
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            if has_dyn {
                dyn_funcs.push(fid);
            }
            if has_dyn_read {
                dyn_read_funcs.push(fid);
            }
            if has_idx {
                idx_funcs.push(fid);
            }
            if has_idx_read {
                idx_read_funcs.push(fid);
            }
            if has_unk_named_wild {
                unk_named_wild_funcs.push(fid);
            }
            if has_unk_idx {
                unk_idx_funcs.push(fid);
            }
            if has_indirect_param_write {
                indirect_param_write_funcs.push(fid);
            }
        }

        if !pending_unk_spreads.is_empty() {
            self.refine_unk_spread_funcs(
                &pending_unk_spreads,
                &mut unk_readers_by_prop,
                &mut unk_named_wild_funcs,
                &mut unk_idx_funcs,
            );
        }

        // Mirror `prop <-> backing_prop` reactive bridges symmetrically across
        // may-read property cones (`by_prop`, `readers_by_prop`, and `unk_readers_by_prop`).
        for map in [&mut by_prop, &mut readers_by_prop, &mut unk_readers_by_prop] {
            let mut keys: Vec<Sym> = map.keys().copied().collect();
            keys.sort_unstable();
            let mut additions: Vec<(Sym, Vec<FuncId>)> = Vec::new();
            for prop in keys {
                let peers = self.reactive.bridged_peers_of(prop);
                if peers.is_empty() {
                    continue;
                }
                if let Some(funcs) = map.get(&prop).cloned() {
                    for &peer in peers {
                        additions.push((peer, funcs.clone()));
                    }
                }
            }
            for (peer, funcs) in additions {
                let dst = map.entry(peer).or_default();
                for fid in funcs {
                    if !dst.contains(&fid) {
                        dst.push(fid);
                    }
                }
            }
        }
        let n_funcs = self.module.functions.len();
        let mut fn_queue = VecDeque::new();
        let mut build_cone = |base: Option<&FuncBitSet>, seeds: &[FuncId]| -> FuncBitSet {
            let mut cone = base.map_or_else(|| FuncBitSet::new(n_funcs), FuncBitSet::clone);
            fn_queue.clear();
            for &fid in seeds {
                if fid.index() < n_funcs && cone.set(fid.index()) {
                    fn_queue.push_back(fid);
                }
            }
            self.expand_backward_callers(&mut cone, &mut fn_queue);
            cone
        };
        let dyn_touch_cone = build_cone(None, &dyn_funcs);
        let dyn_idx_touch_cone = build_cone(Some(&dyn_touch_cone), &idx_funcs);
        let dyn_read_cone = build_cone(None, &dyn_read_funcs);
        let dyn_idx_read_cone = build_cone(Some(&dyn_read_cone), &idx_read_funcs);
        let unk_wild_cone = build_cone(None, &unk_named_wild_funcs);
        let unk_wild_idx_cone = build_cone(Some(&unk_wild_cone), &unk_idx_funcs);
        let indirect_param_write_cone = build_cone(None, &indirect_param_write_funcs);
        *self.prop_touch_index.borrow_mut() = Some(PropTouchIndex {
            by_prop,
            readers_by_prop,
            writers_by_prop,
            unk_readers_by_prop,
            #[cfg(test)]
            unk_named_wild_funcs,
            dyn_touch_cone,
            dyn_idx_touch_cone,
            dyn_read_cone,
            dyn_idx_read_cone,
            unk_wild_cone,
            unk_wild_idx_cone,
            indirect_param_write_cone,
        });
    }

    pub(super) fn can_callee_emit_named_param_prop(&self, prop: Sym, callee: FuncId) -> bool {
        if self.can_callee_write_prop(prop, callee) {
            return true;
        }
        self.ensure_prop_touch_index();
        self.prop_touch_index
            .borrow()
            .as_ref()
            .is_some_and(|idx| idx.indirect_param_write_cone.get(callee.index()))
    }

    pub(super) fn can_callee_write_prop(&self, prop: Sym, callee: FuncId) -> bool {
        if let Some(reach) = self.prop_write_cone.borrow().get(&prop) {
            return reach.get(callee.index());
        }
        self.ensure_prop_touch_index();
        let n_funcs = self.module.functions.len();
        let mut reach = FuncBitSet::new(n_funcs);
        let mut fn_queue = VecDeque::new();
        {
            let idx_borrow = self.prop_touch_index.borrow();
            if let Some(idx) = idx_borrow.as_ref()
                && let Some(funcs) = idx.writers_by_prop.get(&prop)
            {
                for &fid in funcs {
                    if fid.index() < n_funcs && reach.set(fid.index()) {
                        fn_queue.push_back(fid);
                    }
                }
            }
        }
        self.expand_backward_callers(&mut reach, &mut fn_queue);
        let ans = reach.get(callee.index());
        self.prop_write_cone.borrow_mut().insert(prop, reach);
        ans
    }

    pub(super) fn with_prop_read_cone<R>(&self, prop: Sym, f: impl FnOnce(&FuncBitSet) -> R) -> R {
        if let Some(reach) = self.prop_read_cone.borrow().get(&prop) {
            return f(reach);
        }
        self.ensure_prop_touch_index();
        let n_funcs = self.module.functions.len();
        let is_synth = is_synthetic_slot_sym(prop);
        let may_be_numeric = !is_synth
            && self
                .module
                .sym
                .resolve(prop)
                .is_none_or(is_any_index_compatible_prop_str);
        let mut fn_queue = VecDeque::new();
        let mut reach = {
            let idx_borrow = self.prop_touch_index.borrow();
            let Some(idx) = idx_borrow.as_ref() else {
                let empty = FuncBitSet::new(n_funcs);
                return f(&empty);
            };
            let funcs = idx.readers_by_prop.get(&prop);
            if !is_synth {
                let base_cone = if may_be_numeric {
                    &idx.dyn_idx_read_cone
                } else {
                    &idx.dyn_read_cone
                };
                if funcs.is_none_or(|fs| {
                    fs.iter()
                        .all(|&fid| fid.index() >= n_funcs || base_cone.get(fid.index()))
                }) {
                    return f(base_cone);
                }
                let mut r = base_cone.clone();
                if let Some(fs) = funcs {
                    for &fid in fs {
                        if fid.index() < n_funcs && r.set(fid.index()) {
                            fn_queue.push_back(fid);
                        }
                    }
                }
                r
            } else {
                let mut r = FuncBitSet::new(n_funcs);
                if let Some(fs) = funcs {
                    for &fid in fs {
                        if fid.index() < n_funcs && r.set(fid.index()) {
                            fn_queue.push_back(fid);
                        }
                    }
                }
                r
            }
        };
        self.expand_backward_callers(&mut reach, &mut fn_queue);
        let ans = f(&reach);
        self.prop_read_cone.borrow_mut().insert(prop, reach);
        ans
    }

    #[inline]
    pub(super) fn can_callee_read_prop(&self, prop: Sym, callee: FuncId) -> bool {
        self.with_prop_read_cone(prop, |cone| cone.get(callee.index()))
    }

    pub(super) fn can_callee_touch_prop(&self, prop: Sym, callee: FuncId) -> bool {
        if let Some(reach) = self.prop_touch_cone.borrow().get(&prop) {
            return reach.get(callee.index());
        }
        self.ensure_prop_touch_index();
        let n_funcs = self.module.functions.len();
        let is_synth = is_synthetic_slot_sym(prop);
        let may_be_numeric = !is_synth
            && self
                .module
                .sym
                .resolve(prop)
                .is_none_or(is_any_index_compatible_prop_str);
        let mut fn_queue = VecDeque::new();
        let mut reach = {
            let idx_borrow = self.prop_touch_index.borrow();
            let Some(idx) = idx_borrow.as_ref() else {
                return false;
            };
            let funcs = idx.by_prop.get(&prop);
            if !is_synth {
                let base_cone = if may_be_numeric {
                    &idx.dyn_idx_touch_cone
                } else {
                    &idx.dyn_touch_cone
                };
                if funcs.is_none_or(|fs| {
                    fs.iter()
                        .all(|&fid| fid.index() >= n_funcs || base_cone.get(fid.index()))
                }) {
                    return base_cone.get(callee.index());
                }
                let mut r = base_cone.clone();
                if let Some(fs) = funcs {
                    for &fid in fs {
                        if fid.index() < n_funcs && r.set(fid.index()) {
                            fn_queue.push_back(fid);
                        }
                    }
                }
                r
            } else {
                let mut r = FuncBitSet::new(n_funcs);
                if let Some(fs) = funcs {
                    for &fid in fs {
                        if fid.index() < n_funcs && r.set(fid.index()) {
                            fn_queue.push_back(fid);
                        }
                    }
                }
                r
            }
        };
        self.expand_backward_callers(&mut reach, &mut fn_queue);
        let ans = reach.get(callee.index());
        self.prop_touch_cone.borrow_mut().insert(prop, reach);
        ans
    }

    pub(super) fn with_prop_unknown_cone<R>(
        &self,
        prop: Sym,
        f: impl FnOnce(&FuncBitSet) -> R,
    ) -> R {
        if let Some(reach) = self.prop_unknown_cone.borrow().get(&prop) {
            return f(reach);
        }
        self.ensure_prop_touch_index();
        let n_funcs = self.module.functions.len();
        let is_synth = is_synthetic_slot_sym(prop);
        let may_be_numeric = !is_synth
            && self
                .module
                .sym
                .resolve(prop)
                .is_none_or(is_any_index_compatible_prop_str);
        let mut fn_queue = VecDeque::new();
        let mut reach = {
            let idx_borrow = self.prop_touch_index.borrow();
            let Some(idx) = idx_borrow.as_ref() else {
                let empty = FuncBitSet::new(n_funcs);
                return f(&empty);
            };
            let funcs = idx.unk_readers_by_prop.get(&prop);
            if !is_synth {
                let base_cone = if may_be_numeric {
                    &idx.unk_wild_idx_cone
                } else {
                    &idx.unk_wild_cone
                };
                if funcs.is_none_or(|fs| {
                    fs.iter()
                        .all(|&fid| fid.index() >= n_funcs || base_cone.get(fid.index()))
                }) {
                    return f(base_cone);
                }
                let mut r = base_cone.clone();
                if let Some(fs) = funcs {
                    for &fid in fs {
                        if fid.index() < n_funcs && r.set(fid.index()) {
                            fn_queue.push_back(fid);
                        }
                    }
                }
                r
            } else {
                let mut r = FuncBitSet::new(n_funcs);
                if let Some(fs) = funcs {
                    for &fid in fs {
                        if fid.index() < n_funcs && r.set(fid.index()) {
                            fn_queue.push_back(fid);
                        }
                    }
                }
                r
            }
        };
        self.expand_backward_callers(&mut reach, &mut fn_queue);
        let ans = f(&reach);
        self.prop_unknown_cone.borrow_mut().insert(prop, reach);
        ans
    }

    #[inline]
    pub(super) fn can_callee_unknown_read_named_prop(&self, prop: Sym, callee: FuncId) -> bool {
        self.with_prop_unknown_cone(prop, |cone| cone.get(callee.index()))
    }

    /// Refine `unk_named_wild_funcs` for Rung-2 `CopyDataProps` /
    /// `CreateObjectWithExcludedKeys` whose destination sites do not escape to
    /// unknown and have no dynamic/sink/summary consumers: only include `fid` in
    /// `unk_readers_by_prop[prop]` for properties actually read on `dst` (and its
    /// transitive `shallow_copy_fwd` targets).
    fn refine_unk_spread_funcs(
        &self,
        pending_unk_spreads: &[(FuncId, AllocSiteSet, Vec<Sym>)],
        unk_readers_by_prop: &mut HashMap<Sym, Vec<FuncId>>,
        unk_named_wild_funcs: &mut Vec<FuncId>,
        unk_idx_funcs: &mut Vec<FuncId>,
    ) {
        self.ensure_heap_site_index();
        let non_plain = self.collect_non_plain_data_sites();
        let mut target_sites: HashSet<InstId> = HashSet::new();
        let mut spread_reach: Vec<(FuncId, Vec<InstId>, bool, &[Sym])> =
            Vec::with_capacity(pending_unk_spreads.len());

        {
            let hs_borrow = self.heap_site_index.borrow();
            let Some(hs) = hs_borrow.as_ref() else {
                for &(fid, ..) in pending_unk_spreads {
                    if !unk_named_wild_funcs.contains(&fid) {
                        unk_named_wild_funcs.push(fid);
                    }
                }
                return;
            };
            let mut q: VecDeque<InstId> = VecDeque::new();
            let mut vis: BTreeSet<InstId> = BTreeSet::new();
            for (fid, root_sites, excluded) in pending_unk_spreads {
                if unk_named_wild_funcs.contains(fid) {
                    continue;
                }
                q.clear();
                vis.clear();
                for s in root_sites.iter() {
                    if vis.insert(s) {
                        q.push_back(s);
                    }
                }
                let mut wild = false;
                while let Some(cur) = q.pop_front() {
                    if vis.len() > 64
                        || hs.escaped_sites.contains(&cur)
                        || hs.unknown_shallow_srcs.contains(&cur)
                        || hs.sink_or_sum_by_site.contains_key(&cur)
                        || non_plain.contains(&cur)
                    {
                        wild = true;
                        break;
                    }
                    if let Some(dsts) = hs.shallow_copy_fwd.get(&cur) {
                        for &d in dsts {
                            if vis.insert(d) {
                                q.push_back(d);
                            }
                        }
                    }
                }
                if wild {
                    unk_named_wild_funcs.push(*fid);
                } else {
                    let reached: Vec<InstId> = vis.iter().copied().collect();
                    for &s in &reached {
                        target_sites.insert(s);
                    }
                    spread_reach.push((*fid, reached, false, excluded.as_slice()));
                }
            }
        }

        if target_sites.is_empty() {
            unk_named_wild_funcs.sort_unstable();
            unk_named_wild_funcs.dedup();
            return;
        }

        let mut site_named_reads: BTreeMap<InstId, BTreeSet<Sym>> = BTreeMap::new();
        let mut site_wild: HashSet<InstId> = HashSet::new();
        let mut site_idx_read: HashSet<InstId> = HashSet::new();

        for (ufi, uf) in self.module.functions.iter().enumerate() {
            let ufid = FuncId::new(ufi as u32);
            if Some(ufid) == self.harness.fid || uf.blocks.is_empty() || !self.active_funcs.get(ufi)
            {
                continue;
            }
            let uf_cid = self.links.func_class(ufid).unwrap_or(uf.class_id);
            for &b in &uf.blocks {
                let Some(bb) = self.module.block(b) else {
                    continue;
                };
                for &uiid in &bb.insts {
                    let Some(uinst) = self.module.inst(uiid) else {
                        continue;
                    };
                    let touches_target = |v: ValueId| -> Vec<InstId> {
                        let sites = self.oracle.borrow().site_info_at(v, uiid).sites;
                        let mut out = Vec::new();
                        for s in sites.iter() {
                            if target_sites.contains(&s) {
                                out.push(s);
                            }
                        }
                        out
                    };
                    match &uinst.op {
                        Op::LoadProp { object, name }
                        | Op::LoadSuper {
                            key: SuperKey::Name(name),
                            this_value: object,
                        } => {
                            for s in touches_target(*object) {
                                site_named_reads.entry(s).or_default().insert(*name);
                            }
                        }
                        Op::LoadPrivate { obj, .. } => {
                            let hit = touches_target(*obj);
                            if !hit.is_empty() {
                                for &psym in self.private_fields.syms_at(uiid) {
                                    for &s in &hit {
                                        site_named_reads.entry(s).or_default().insert(psym);
                                    }
                                }
                            }
                        }
                        Op::LoadPropDyn { object, key } => {
                            let hit = touches_target(*object);
                            if !hit.is_empty() {
                                match self.classify_dyn_prop_key_precise(*key) {
                                    FieldKey::Named(name) => {
                                        for s in hit {
                                            site_named_reads.entry(s).or_default().insert(name);
                                        }
                                    }
                                    FieldKey::AnyIndex => {
                                        site_idx_read.extend(hit);
                                    }
                                    FieldKey::AnyDynamic => {
                                        site_wild.extend(hit);
                                    }
                                }
                            }
                        }
                        Op::LoadSuper {
                            key: SuperKey::Dynamic(_),
                            this_value: object,
                        }
                        | Op::GetPropIterator { obj: object } => {
                            site_wild.extend(touches_target(*object));
                        }
                        Op::LoadPropIdx { object, .. }
                        | Op::GetIterator { obj: object }
                        | Op::GetAsyncIterator { obj: object }
                        | Op::ArraySpread { src: object, .. } => {
                            site_idx_read.extend(touches_target(*object));
                        }
                        Op::CopyDataProps { dst, src } => {
                            let hit = touches_target(*src);
                            if !hit.is_empty() {
                                let d_info = self.oracle.borrow().site_info_at(*dst, uiid);
                                if d_info.has_unknown || d_info.sites.is_empty() {
                                    site_wild.extend(hit);
                                }
                            }
                        }
                        Op::StoreProp { name, value, .. }
                        | Op::StoreOwnPropName { name, value, .. } => {
                            if !self
                                .reactive
                                .writable_channel_props_of(ufid, uf_cid, *name)
                                .is_empty()
                                || !self
                                    .reactive
                                    .synched_two_way_props_of(ufid, uf_cid, *name)
                                    .is_empty()
                            {
                                site_wild.extend(touches_target(*value));
                            }
                        }
                        Op::Throw { value }
                        | Op::SuspendGenerator { value, .. }
                        | Op::AsyncResolve { value, .. }
                        | Op::AsyncGeneratorResolve { value, .. }
                        | Op::AsyncGeneratorReject { value, .. } => {
                            site_wild.extend(touches_target(*value));
                        }
                        Op::Call {
                            callee,
                            this,
                            args,
                            kind,
                        } => {
                            let cals = self.callgraph.callees_of_call_at(uiid);
                            let call_is_opaque = !self.call_has_body_callee(uiid)
                                || self.call_resolution_incomplete(uiid)
                                || self.call_matches_sink_leaf(ufid, uiid, uinst)
                                || self.gap_edges.contains_key(&uiid)
                                || self.source_cb_edges.contains_key(&uiid)
                                || self.reactive.is_modeled_reactive_call(uiid)
                                || matches!(
                                    self.compute_class(uiid, true).0,
                                    SiteClass::Summary { .. }
                                )
                                || matches!(
                                    kind,
                                    CallKind::Apply | CallKind::SuperSpread | CallKind::NewSpread
                                )
                                || cals.iter().any(|&c| {
                                    !self.active_funcs.get(c.index())
                                        || self.variadic_ops.contains_key(&c)
                                        || matches!(
                                            param_binding(self.module, c),
                                            ParamBinding::OverApproxAll
                                        )
                                });
                            if call_is_opaque {
                                site_wild.extend(touches_target(*callee));
                                if let Some(t) = this {
                                    site_wild.extend(touches_target(*t));
                                }
                                if let Some(bv) = call_base_value(self.module, uinst) {
                                    site_wild.extend(touches_target(bv));
                                }
                                for &a in args {
                                    site_wild.extend(touches_target(a));
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        for (fid, reached, _, excluded) in spread_reach {
            if reached.iter().any(|s| site_wild.contains(s)) {
                if !unk_named_wild_funcs.contains(&fid) {
                    unk_named_wild_funcs.push(fid);
                }
                continue;
            }
            if reached.iter().any(|s| site_idx_read.contains(s)) && !unk_idx_funcs.contains(&fid) {
                unk_idx_funcs.push(fid);
            }
            let mut props: BTreeSet<Sym> = BTreeSet::new();
            for s in &reached {
                if let Some(ps) = site_named_reads.get(s) {
                    for &p in ps {
                        if !excluded.contains(&p) {
                            props.insert(p);
                        }
                    }
                }
            }
            for p in props {
                let list = unk_readers_by_prop.entry(p).or_default();
                if !list.contains(&fid) {
                    list.push(fid);
                }
            }
        }

        unk_named_wild_funcs.sort_unstable();
        unk_named_wild_funcs.dedup();
        unk_idx_funcs.sort_unstable();
        unk_idx_funcs.dedup();
    }
}
