//! Module namespace (`GetModuleNamespace`, `export * as ns`, and cleanly-tracked
//! `await import(...)` via [`CoroutineIndex`]) carrier and constant-string
//! propagation for [`super::const_strings::build_const_string_carriers`] (`#97`).

use std::collections::{HashMap, HashSet};

use erek_ir::{ClassId, FuncId, InstId, Module, Op, Sym, ValueDef, ValueId};

use crate::control::CoroutineIndex;
use crate::module_link::{ModuleLinkTable, ModuleSlotRef};

use super::const_strings::{MAX_MAY_CARRIER_SITES, ValLat};
use super::view_methods::is_nullish_val;

/// Indexed module-namespace SSA values, mutated namespace classes, and untracked
/// `Op::DynamicImport` slots (`#97`).
pub(super) struct NsImportIndex {
    pub(super) ns_val_to_cids: HashMap<ValueId, Vec<ClassId>>,
    pub(super) poisoned_mod_classes: HashSet<ClassId>,
    pub(super) untracked_dyn_import_slots: HashSet<ModuleSlotRef>,
}

fn push_unique_cids(dst: &mut Vec<ClassId>, src: &[ClassId]) -> bool {
    let mut changed = false;
    for &cid in src {
        if !dst.contains(&cid) {
            dst.push(cid);
            changed = true;
        }
    }
    changed
}

fn awaited_mentions_val(module: &Module, start: ValueId, target: ValueId) -> bool {
    let mut stack = vec![start];
    let mut visited = HashSet::new();
    while let Some(cur) = stack.pop() {
        if cur == target {
            return true;
        }
        if !visited.insert(cur) {
            continue;
        }
        let Some(ValueDef::Inst(iid)) = module.value(cur).map(|v| v.def) else {
            continue;
        };
        let Some(inst) = module.inst(iid) else {
            continue;
        };
        match &inst.op {
            Op::Mov { src }
            | Op::ThrowUndefinedIfHole { value: src, .. }
            | Op::ThrowUndefinedIfHoleWithName { value: src, .. }
            | Op::AwaitUncaught { value: src, .. } => stack.push(*src),
            Op::Phi { entries } => {
                for &(_, inc) in entries {
                    if inc != cur {
                        stack.push(inc);
                    }
                }
            }
            _ => {}
        }
    }
    false
}

fn awaited_traces_exclusively_to(module: &Module, start: ValueId, target: ValueId) -> bool {
    let mut stack = vec![start];
    let mut visited = HashSet::new();
    let mut saw_target = false;
    while let Some(cur) = stack.pop() {
        if cur == target {
            saw_target = true;
            continue;
        }
        if !visited.insert(cur) {
            continue;
        }
        let Some(ValueDef::Inst(iid)) = module.value(cur).map(|v| v.def) else {
            return false;
        };
        let Some(inst) = module.inst(iid) else {
            return false;
        };
        match &inst.op {
            Op::Mov { src }
            | Op::ThrowUndefinedIfHole { value: src, .. }
            | Op::ThrowUndefinedIfHoleWithName { value: src, .. }
            | Op::AwaitUncaught { value: src, .. } => stack.push(*src),
            Op::Phi { entries } => {
                if entries.is_empty() {
                    return false;
                }
                for &(_, inc) in entries {
                    if inc != cur {
                        stack.push(inc);
                    }
                }
            }
            _ => return false,
        }
    }
    saw_target
}

fn pure_subnamespace_targets(
    links: &ModuleLinkTable,
    cids: &[ClassId],
    prop: Sym,
) -> Option<Vec<ClassId>> {
    if cids.is_empty() {
        return None;
    }
    let mut out = Vec::new();
    for &tcid in cids {
        if links
            .namespace_exports(tcid)
            .is_some_and(|m| m.contains_key(&prop))
        {
            return None;
        }
        let sub = links.namespace_submodules(tcid)?.get(&prop)?;
        if sub.is_empty() {
            return None;
        }
        push_unique_cids(&mut out, sub);
    }
    Some(out)
}

/// Verify whether `di_iid` (`Op::DynamicImport` resolving to `target_cids`) is
/// cleanly tracked across `AwaitUncaught` -> `SuspendGenerator` -> `ResumeGenerator`
/// and all transitive namespace uses, returning `(ns_val, cids)` seeds on success.
fn check_clean_dynamic_import(
    module: &Module,
    links: &ModuleLinkTable,
    coro: &CoroutineIndex,
    uses_of: &HashMap<ValueId, Vec<InstId>>,
    di_iid: InstId,
    target_cids: &[ClassId],
) -> Option<Vec<(ValueId, Vec<ClassId>)>> {
    let Some(di_res) = module.inst(di_iid).and_then(|i| i.result) else {
        return Some(Vec::new());
    };

    // 1a) Every use of `di_res` (across `Mov` / `ThrowUndefinedIfHole*`) must be
    //     `Op::AwaitUncaught { value }` in the same function.
    let mut di_stack = vec![di_res];
    let mut di_seen = HashSet::from([di_res]);
    let mut await_iids = Vec::new();
    while let Some(cur) = di_stack.pop() {
        let Some(u_list) = uses_of.get(&cur) else {
            continue;
        };
        for &u_iid in u_list {
            let u_inst = module.inst(u_iid)?;
            match &u_inst.op {
                Op::Mov { src } | Op::ThrowUndefinedIfHoleWithName { value: src, .. }
                    if *src == cur =>
                {
                    if let Some(r) = u_inst.result
                        && di_seen.insert(r)
                    {
                        di_stack.push(r);
                    }
                }
                Op::ThrowUndefinedIfHole { name, value } if *value == cur && *name != cur => {
                    if let Some(r) = u_inst.result
                        && di_seen.insert(r)
                    {
                        di_stack.push(r);
                    }
                }
                Op::AwaitUncaught { funcobj, value } if *value == cur && *funcobj != cur => {
                    if !await_iids.contains(&u_iid) {
                        await_iids.push(u_iid);
                    }
                }
                _ => return None,
            }
        }
    }

    // Verify `AwaitUncaught` results only feed `SuspendGenerator { value }` whose
    // own suspension return value is unused.
    let mut suspend_iids = Vec::new();
    for &aw_iid in &await_iids {
        let Some(aw_res) = module.inst(aw_iid).and_then(|i| i.result) else {
            continue;
        };
        let mut aw_stack = vec![aw_res];
        let mut aw_seen = HashSet::from([aw_res]);
        while let Some(cur) = aw_stack.pop() {
            let Some(u_list) = uses_of.get(&cur) else {
                continue;
            };
            for &u_iid in u_list {
                let u_inst = module.inst(u_iid)?;
                match &u_inst.op {
                    Op::Mov { src } | Op::ThrowUndefinedIfHoleWithName { value: src, .. }
                        if *src == cur =>
                    {
                        if let Some(r) = u_inst.result
                            && aw_seen.insert(r)
                        {
                            aw_stack.push(r);
                        }
                    }
                    Op::ThrowUndefinedIfHole { name, value } if *value == cur && *name != cur => {
                        if let Some(r) = u_inst.result
                            && aw_seen.insert(r)
                        {
                            aw_stack.push(r);
                        }
                    }
                    Op::SuspendGenerator { genobj, value } if *value == cur && *genobj != cur => {
                        if let Some(sg_r) = u_inst.result
                            && uses_of.get(&sg_r).is_some_and(|l| !l.is_empty())
                        {
                            return None;
                        }
                        if !suspend_iids.contains(&u_iid) {
                            suspend_iids.push(u_iid);
                        }
                    }
                    _ => return None,
                }
            }
        }
    }

    // 1b) Every `ResumeGenerator` paired to `suspend_iids` or mentioning peeled `di_res`
    //     must have `!coro.is_pairing_incomplete(res_iid)` and `awaited_values` tracing
    //     exclusively to `di_res`.
    let mut matched_resumes = Vec::new();
    for site in coro.sites() {
        let mentions_di = site.suspend_insts.iter().any(|s| suspend_iids.contains(s))
            || site
                .awaited_values
                .iter()
                .any(|&av| awaited_mentions_val(module, av, di_res));
        if !mentions_di {
            continue;
        }
        let res_iid = site.resume_inst;
        if coro.is_pairing_incomplete(res_iid) {
            return None;
        }
        let aw_vals = coro.awaited_values(res_iid);
        if aw_vals.is_empty()
            || !aw_vals
                .iter()
                .all(|&av| awaited_traces_exclusively_to(module, av, di_res))
        {
            return None;
        }
        matched_resumes.push(res_iid);
    }
    for &sg_iid in &suspend_iids {
        let paired = matched_resumes.iter().any(|&riid| {
            coro.resume_info(riid)
                .is_some_and(|info| info.suspend_insts.contains(&sg_iid))
        });
        if !paired {
            return None;
        }
    }

    // 2) Every transitive use of each `res_iid`'s result `v_ns` across
    //    `Mov` / `ThrowUndefinedIfHole*` / `Phi` must be a verified synthetic
    //    rethrow, a pure control/nullish check, or a safe `Op::LoadProp`.
    let mut ns_work: Vec<ValueId> = Vec::new();
    let mut ns_seen: HashSet<ValueId> = HashSet::new();
    let mut direct_seeds: HashMap<ValueId, Vec<ClassId>> = HashMap::new();

    for res_iid in matched_resumes {
        if let Some(v_ns) = module.inst(res_iid).and_then(|i| i.result) {
            push_unique_cids(direct_seeds.entry(v_ns).or_default(), target_cids);
            if ns_seen.insert(v_ns) {
                ns_work.push(v_ns);
            }
        }
    }

    while let Some(cur_ns) = ns_work.pop() {
        let Some(u_list) = uses_of.get(&cur_ns) else {
            continue;
        };
        let cur_cids = direct_seeds.get(&cur_ns).cloned();
        for &use_iid in u_list {
            let u_inst = module.inst(use_iid)?;
            match &u_inst.op {
                Op::Mov { src } | Op::ThrowUndefinedIfHoleWithName { value: src, .. }
                    if *src == cur_ns =>
                {
                    if let Some(r) = u_inst.result {
                        if let Some(cids) = &cur_cids {
                            push_unique_cids(direct_seeds.entry(r).or_default(), cids);
                        }
                        if ns_seen.insert(r) {
                            ns_work.push(r);
                        }
                    }
                }
                Op::ThrowUndefinedIfHole { name, value } if *value == cur_ns && *name != cur_ns => {
                    if let Some(r) = u_inst.result {
                        if let Some(cids) = &cur_cids {
                            push_unique_cids(direct_seeds.entry(r).or_default(), cids);
                        }
                        if ns_seen.insert(r) {
                            ns_work.push(r);
                        }
                    }
                }
                Op::Phi { entries } if entries.iter().any(|&(_, inc)| inc == cur_ns) => {
                    if let Some(r) = u_inst.result
                        && ns_seen.insert(r)
                    {
                        ns_work.push(r);
                    }
                }
                Op::Throw { value }
                    if *value == cur_ns && coro.is_synthetic_rethrow_throw(use_iid) => {}
                Op::AsyncReject { funcobj, value }
                | Op::AsyncGeneratorReject {
                    genobj: funcobj,
                    value,
                } if *value == cur_ns
                    && *funcobj != cur_ns
                    && coro.is_synthetic_rethrow_throw(use_iid) => {}
                Op::Compare { .. }
                | Op::UnaryOp { .. }
                | Op::CondBranch { .. }
                | Op::Branch { .. }
                | Op::Switch(_)
                | Op::ThrowIfNotObject { .. } => {}
                Op::LoadProp { object, name }
                    if *object == cur_ns && module.sym.resolve(*name) != Some("__proto__") =>
                {
                    let check_cids = cur_cids.as_deref().unwrap_or(target_cids);
                    let any_sub = check_cids.iter().any(|&tcid| {
                        links
                            .namespace_submodules(tcid)
                            .is_some_and(|m| m.contains_key(name))
                    });
                    if any_sub {
                        let sub_cids = pure_subnamespace_targets(links, check_cids, *name)?;
                        if let Some(r) = u_inst.result {
                            push_unique_cids(direct_seeds.entry(r).or_default(), &sub_cids);
                            if ns_seen.insert(r) {
                                ns_work.push(r);
                            }
                        }
                    }
                }
                _ => return None,
            }
        }
    }

    let mut out: Vec<(ValueId, Vec<ClassId>)> = direct_seeds.into_iter().collect();
    out.sort_unstable_by_key(|&(v, _)| v);
    Some(out)
}

impl NsImportIndex {
    pub(super) fn build(module: &Module, links: &ModuleLinkTable) -> Self {
        let mut ns_val_to_cids: HashMap<ValueId, Vec<ClassId>> = HashMap::new();
        let mut poisoned_mod_classes: HashSet<ClassId> = HashSet::new();
        let mut untracked_dyn_import_slots: HashSet<ModuleSlotRef> = HashSet::new();

        if !links.has_unknown_dynamic_import() {
            for (fi, fd) in module.functions.iter().enumerate() {
                if fd.is_external || fd.blocks.is_empty() {
                    continue;
                }
                let mut di_sites: Vec<(InstId, &[ClassId])> = Vec::new();
                for &b in &fd.blocks {
                    let Some(bb) = module.block(b) else { continue };
                    for &iid in &bb.insts {
                        if let Some(Op::DynamicImport { .. }) = module.inst(iid).map(|i| &i.op)
                            && let Some(cids) = links.dynamic_import_targets(iid)
                            && !cids.is_empty()
                        {
                            di_sites.push((iid, cids));
                        }
                    }
                }
                if di_sites.is_empty() {
                    continue;
                }

                let fid = FuncId::new(fi as u32);
                let coro = CoroutineIndex::build_for_func(module, fid);
                let mut uses_of: HashMap<ValueId, Vec<InstId>> = HashMap::new();
                for &b in &fd.blocks {
                    let Some(bb) = module.block(b) else { continue };
                    for &iid in &bb.insts {
                        if let Some(inst) = module.inst(iid) {
                            inst.op.for_each_operand(|ov| {
                                let list = uses_of.entry(ov).or_default();
                                if !list.contains(&iid) {
                                    list.push(iid);
                                }
                            });
                        }
                    }
                }

                for (di_iid, target_cids) in di_sites {
                    match check_clean_dynamic_import(
                        module,
                        links,
                        &coro,
                        &uses_of,
                        di_iid,
                        target_cids,
                    ) {
                        Some(seeds) => {
                            for (v, cids) in seeds {
                                push_unique_cids(ns_val_to_cids.entry(v).or_default(), &cids);
                            }
                        }
                        None => {
                            links.collect_dynamic_import_slots_into(
                                target_cids,
                                &mut untracked_dyn_import_slots,
                            );
                        }
                    }
                }
            }
        }

        // Seed static `GetModuleNamespace` and `export * as ns` `LoadModuleVar` values
        // and collect namespace-forwarding candidate instructions.
        let mut ns_flow_insts: Vec<InstId> = Vec::new();
        for fd in &module.functions {
            if fd.is_external || fd.blocks.is_empty() {
                continue;
            }
            let f_cid = fd.class_id;
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    let Some(r) = inst.result else {
                        continue;
                    };
                    match &inst.op {
                        Op::GetModuleNamespace { index } => {
                            if let Some(tcid) = links.namespace_target(f_cid, *index) {
                                push_unique_cids(ns_val_to_cids.entry(r).or_default(), &[tcid]);
                            }
                        }
                        Op::LoadModuleVar { index, kind } if !kind.is_local() => {
                            if let Some(t) = links.external_load(f_cid, *index)
                                && !t.namespace_classes.is_empty()
                            {
                                push_unique_cids(
                                    ns_val_to_cids.entry(r).or_default(),
                                    &t.namespace_classes,
                                );
                            }
                        }
                        Op::Mov { .. }
                        | Op::ThrowUndefinedIfHole { .. }
                        | Op::ThrowUndefinedIfHoleWithName { .. }
                        | Op::Phi { .. }
                        | Op::LoadProp { .. } => {
                            ns_flow_insts.push(iid);
                        }
                        _ => {}
                    }
                }
            }
        }

        if !ns_val_to_cids.is_empty() {
            for _ in 0..8 {
                let mut changed = false;
                for &iid in &ns_flow_insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    let Some(r) = inst.result else {
                        continue;
                    };
                    match &inst.op {
                        Op::Mov { src }
                        | Op::ThrowUndefinedIfHole { value: src, .. }
                        | Op::ThrowUndefinedIfHoleWithName { value: src, .. } => {
                            if let Some(cids) = ns_val_to_cids.get(src).cloned() {
                                changed |=
                                    push_unique_cids(ns_val_to_cids.entry(r).or_default(), &cids);
                            }
                        }
                        Op::Phi { entries } if !entries.is_empty() => {
                            let mut merged = Vec::new();
                            let mut all_valid = true;
                            for &(_, inc) in entries {
                                if is_nullish_val(module, inc) {
                                    continue;
                                }
                                if let Some(cids) = ns_val_to_cids.get(&inc) {
                                    push_unique_cids(&mut merged, cids);
                                } else {
                                    all_valid = false;
                                    break;
                                }
                            }
                            if all_valid && !merged.is_empty() {
                                changed |=
                                    push_unique_cids(ns_val_to_cids.entry(r).or_default(), &merged);
                            }
                        }
                        Op::LoadProp { object, name }
                            if module.sym.resolve(*name) != Some("__proto__") =>
                        {
                            if let Some(cids) = ns_val_to_cids.get(object)
                                && let Some(sub_cids) =
                                    pure_subnamespace_targets(links, cids, *name)
                            {
                                changed |= push_unique_cids(
                                    ns_val_to_cids.entry(r).or_default(),
                                    &sub_cids,
                                );
                            }
                        }
                        _ => {}
                    }
                }
                if !changed {
                    break;
                }
            }

            // Detect direct property mutations on any namespace value (`import * as ns; ns.X = ...`).
            for fd in &module.functions {
                for &b in &fd.blocks {
                    let Some(bb) = module.block(b) else { continue };
                    for &iid in &bb.insts {
                        let Some(inst) = module.inst(iid) else {
                            continue;
                        };
                        match &inst.op {
                            Op::StoreProp { object: obj, .. }
                            | Op::StoreOwnPropName { object: obj, .. }
                            | Op::StorePropDyn { object: obj, .. }
                            | Op::StoreOwnPropDyn { object: obj, .. }
                            | Op::DeleteProp { object: obj, .. }
                            | Op::CopyDataProps { dst: obj, .. }
                            | Op::DefineGetterSetterByValue { obj, .. } => {
                                if let Some(cids) = ns_val_to_cids.get(obj) {
                                    for &c in cids {
                                        poisoned_mod_classes.insert(c);
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
        }

        Self {
            ns_val_to_cids,
            poisoned_mod_classes,
            untracked_dyn_import_slots,
        }
    }

    #[inline]
    pub(super) fn has_ns_base(&self, val: ValueId) -> bool {
        self.ns_val_to_cids.contains_key(&val)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "propagates exported ModuleSlotRef carrier sets across a resolved namespace LoadProp"
    )]
    pub(super) fn eval_ns_carrier_load(
        &self,
        module: &Module,
        links: &ModuleLinkTable,
        has_mod_store: &HashSet<ModuleSlotRef>,
        mod_may: &HashMap<ModuleSlotRef, Vec<InstId>>,
        mod_must: &HashMap<ModuleSlotRef, ValLat<InstId>>,
        val_carriers: &mut HashMap<ValueId, Vec<InstId>>,
        must_carrier: &mut [ValLat<InstId>],
        disqualified_carriers: &mut HashSet<InstId>,
        object: ValueId,
        name: Sym,
        result: ValueId,
    ) -> bool {
        let Some(cids) = self.ns_val_to_cids.get(&object) else {
            return false;
        };
        let mut changed = false;
        for &tcid in cids {
            if let Some(slots) = links.namespace_exports(tcid).and_then(|m| m.get(&name)) {
                for &sr in slots {
                    if let Some(cs_list) = mod_may.get(&sr) {
                        let dst = val_carriers.entry(result).or_default();
                        for &cs in cs_list {
                            if dst.contains(&cs) {
                                continue;
                            }
                            if dst.len() >= MAX_MAY_CARRIER_SITES {
                                disqualified_carriers.insert(cs);
                                for &existing in dst.iter() {
                                    disqualified_carriers.insert(existing);
                                }
                                continue;
                            }
                            dst.push(cs);
                            changed = true;
                        }
                    }
                }
            }
        }

        if cids.is_empty() || module.sym.resolve(name) == Some("__proto__") {
            changed |= must_carrier[result.index()].join(ValLat::Poisoned);
            return changed;
        }
        let mut all_slots = Vec::new();
        for &tcid in cids {
            if self.poisoned_mod_classes.contains(&tcid) {
                changed |= must_carrier[result.index()].join(ValLat::Poisoned);
                return changed;
            }
            let Some(slots) = links.namespace_exports(tcid).and_then(|m| m.get(&name)) else {
                changed |= must_carrier[result.index()].join(ValLat::Poisoned);
                return changed;
            };
            if slots.is_empty()
                || slots.iter().any(|sr| {
                    !has_mod_store.contains(sr) || self.poisoned_mod_classes.contains(&sr.class_id)
                })
            {
                changed |= must_carrier[result.index()].join(ValLat::Poisoned);
                return changed;
            }
            all_slots.extend(slots.iter().copied());
        }
        for sr in all_slots {
            let inc = mod_must.get(&sr).copied().unwrap_or(ValLat::Unvisited);
            changed |= must_carrier[result.index()].join(inc);
        }
        changed
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "evaluates constant-string lattice across exported ModuleSlotRefs of a namespace LoadProp"
    )]
    pub(super) fn eval_ns_str_load(
        &self,
        module: &Module,
        links: &ModuleLinkTable,
        loading_class_id: ClassId,
        load_iid: InstId,
        result: ValueId,
        object: ValueId,
        name: Sym,
        tdz_guarded: &HashSet<ValueId>,
        init_mod_slots: &HashSet<ModuleSlotRef>,
        has_mod_store: &HashSet<ModuleSlotRef>,
        mod_str: &HashMap<ModuleSlotRef, ValLat<Sym>>,
        local_mod_load_dominated: impl Fn(ModuleSlotRef, InstId) -> bool,
    ) -> Option<ValLat<Sym>> {
        let cids = self.ns_val_to_cids.get(&object)?;
        if cids.is_empty() || module.sym.resolve(name) == Some("__proto__") {
            return Some(ValLat::Poisoned);
        }
        let mut all_slots = Vec::new();
        for &tcid in cids {
            if self.poisoned_mod_classes.contains(&tcid) {
                return Some(ValLat::Poisoned);
            }
            let Some(slots) = links.namespace_exports(tcid).and_then(|m| m.get(&name)) else {
                return Some(ValLat::Poisoned);
            };
            if slots.is_empty() {
                return Some(ValLat::Poisoned);
            }
            all_slots.extend(slots.iter().copied());
        }
        let init_ok = tdz_guarded.contains(&result)
            || all_slots.iter().all(|&sr| {
                init_mod_slots.contains(&sr)
                    && (sr.class_id != loading_class_id || local_mod_load_dominated(sr, load_iid))
            });
        if !init_ok
            || all_slots.iter().any(|sr| {
                !has_mod_store.contains(sr) || self.poisoned_mod_classes.contains(&sr.class_id)
            })
        {
            return Some(ValLat::Poisoned);
        }
        let mut acc = ValLat::Unvisited;
        for sr in all_slots {
            let inc = mod_str.get(&sr).copied().unwrap_or(ValLat::Unvisited);
            let _ = acc.join(inc);
        }
        Some(acc)
    }
}
