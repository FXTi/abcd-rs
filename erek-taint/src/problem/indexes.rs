//! Source resolvers, OHOS harness call/site guards, exception/variadic/global-store
//! pre-indexes, and dynamic property-key classification.

use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

use erek_analysis::callgraph::CallGraph;
#[cfg(test)]
pub(crate) use erek_analysis::dataflow::classify_dyn_prop_key;
use erek_analysis::dataflow::heap::is_keyed_alloc;
use erek_analysis::dataflow::ifds::CallGraphOracle;
pub(crate) use erek_analysis::dataflow::{const_string_sym, is_any_index_compatible_prop_str};
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::{
    BlockId, CallKind, ClassId, Const, DefineClassData, FuncId, InstId, LitMethodKind, Module, Op,
    Sym, ValueDef, ValueId,
};

use crate::driver::{SinkSpec, SourceSpec, TaintConfig};
use crate::names::{
    call_method_leaf, callee_name_candidates_indexed, kit_canonical_alias, normalize_sdk_specifier,
    quick_callee_leaf_sym,
};

use super::{FuncBitSet, ParamBinding, SiteClass, TaintProblem, VariadicOpsMap, param_binding};

pub(super) fn build_func_has_return(module: &Module) -> FuncBitSet {
    let mut out = FuncBitSet::new(module.functions.len());
    for (fi, fd) in module.functions.iter().enumerate() {
        let has_ret = fd.blocks.iter().any(|&b| {
            module.block(b).is_some_and(|bb| {
                bb.insts
                    .iter()
                    .any(|&iid| matches!(module.inst(iid).map(|i| &i.op), Some(Op::Return { .. })))
            })
        });
        if has_ret {
            let _ = out.set(fi);
        }
    }
    out
}

pub(super) fn build_func_is_main_0(module: &Module) -> FuncBitSet {
    let mut out = FuncBitSet::new(module.functions.len());
    for (fi, fd) in module.functions.iter().enumerate() {
        if fd.role.is_module_init()
            || (fd.role == erek_ir::FuncRole::Normal
                && module.sym.resolve(fd.name) == Some("func_main_0"))
        {
            let _ = out.set(fi);
        }
    }
    out
}

pub(super) fn build_func_has_super_forward_args(module: &Module) -> FuncBitSet {
    let mut out = FuncBitSet::new(module.functions.len());
    for (fi, fd) in module.functions.iter().enumerate() {
        let has_sfa = fd.blocks.iter().any(|&b| {
            module.block(b).is_some_and(|bb| {
                bb.insts.iter().any(|&iid| {
                    matches!(
                        module.inst(iid).map(|i| &i.op),
                        Some(Op::Call {
                            kind: CallKind::SuperForwardAllArgs,
                            ..
                        })
                    )
                })
            })
        });
        if has_sfa {
            let _ = out.set(fi);
        }
    }
    out
}

#[derive(Default)]
pub(super) struct HarnessGuard {
    pub(super) fid: Option<FuncId>,
    pub(super) calls: HashSet<InstId>,
    pub(super) sorted_calls: Box<[InstId]>,
    pub(super) empty_callee_calls: Box<[InstId]>,
    pub(super) callee_set: FuncBitSet,
    pub(super) alloc_sites: HashSet<InstId>,
    pub(super) call_allowed_sites: HashMap<InstId, HashSet<InstId>>,
    pub(super) site_to_calls: HashMap<InstId, Box<[InstId]>>,
    pub(super) callee_to_calls: HashMap<FuncId, Box<[InstId]>>,
    pub(super) class_to_calls: HashMap<ClassId, Box<[InstId]>>,
    pub(super) no_class_calls: Box<[InstId]>,
    /// Sorted reachable `Op::Call` instructions for each subtree/teardown block in
    /// `hfd.blocks[2..]` before hitting `b_loop_head` (`#99`).
    pub(super) branch_calls: HashMap<BlockId, Box<[InstId]>>,
    /// Union of `callgraph ∪ gap_edges` callees of `branch_calls[b]` (`#99`).
    pub(super) branch_callees: HashMap<BlockId, FuncBitSet>,
    /// Whether `b_entry` (`hfd.blocks[0]`) is acyclic (zero incoming CFG edges).
    pub(super) has_entry_order: bool,
    /// For each instruction `iid` in `b_entry`, index in `entry_call_callees` of the
    /// next `Op::Call` at or after `iid` (`#99`).
    pub(super) entry_call_pos: HashMap<InstId, usize>,
    /// Callees of each sequential `Op::Call` in `b_entry` (`#99`).
    pub(super) entry_call_callees: Box<[Box<[FuncId]>]>,
    /// Union of `callgraph ∪ gap_edges` callees across `hfd.blocks[1..]` (`#99`).
    pub(super) post_entry_callees: FuncBitSet,
}

impl HarnessGuard {
    pub(super) fn clear_for_replay(&mut self) {
        self.sorted_calls = Box::new([]);
        self.empty_callee_calls = Box::new([]);
        self.callee_to_calls = HashMap::new();
        self.class_to_calls = HashMap::new();
        self.no_class_calls = Box::new([]);
        self.branch_calls = HashMap::new();
        self.branch_callees = HashMap::new();
        self.has_entry_order = false;
        self.entry_call_pos = HashMap::new();
        self.entry_call_callees = Box::new([]);
        self.post_entry_callees = FuncBitSet::default();
    }

    pub(super) fn finalize_call_routing(
        &mut self,
        module: &Module,
        links: &ModuleLinkTable,
        callgraph: &CallGraph,
        gap_edges: &BTreeMap<InstId, Vec<FuncId>>,
    ) {
        let n_funcs = module.functions.len();
        let mut callee_set = FuncBitSet::new(n_funcs);
        let collect_callees = |call_iid: InstId| -> Box<[FuncId]> {
            let mut out = Vec::new();
            for &c in callgraph.callees_of_call_at(call_iid) {
                if c.index() < n_funcs {
                    out.push(c);
                }
            }
            if let Some(cbs) = gap_edges.get(&call_iid) {
                for &cb in cbs {
                    if cb.index() < n_funcs {
                        out.push(cb);
                    }
                }
            }
            out.sort_unstable();
            out.dedup();
            out.into_boxed_slice()
        };

        let mut empty_calls = Vec::new();
        let mut raw_callee_to_calls: HashMap<FuncId, Vec<InstId>> = HashMap::new();
        let mut raw_class_to_calls: HashMap<ClassId, Vec<InstId>> = HashMap::new();
        let mut raw_no_class_calls: Vec<InstId> = Vec::new();
        let mut record_sub = |sub: FuncId, call_iid: InstId| {
            let _ = callee_set.set(sub.index());
            raw_callee_to_calls.entry(sub).or_default().push(call_iid);
            match links.func_class(sub) {
                Some(cid) => raw_class_to_calls.entry(cid).or_default().push(call_iid),
                None => raw_no_class_calls.push(call_iid),
            }
        };
        for &call_iid in &self.sorted_calls {
            let cg_cals = callgraph.callees_of_call_at(call_iid);
            let gap_cals = gap_edges.get(&call_iid);
            if cg_cals.is_empty() && gap_cals.is_none() {
                empty_calls.push(call_iid);
            }
            for &c in cg_cals {
                record_sub(c, call_iid);
            }
            if let Some(cbs) = gap_cals {
                for &cb in cbs {
                    record_sub(cb, call_iid);
                }
            }
        }
        self.callee_set = callee_set;
        self.empty_callee_calls = empty_calls.into_boxed_slice();
        self.callee_to_calls = raw_callee_to_calls
            .into_iter()
            .map(|(sub, mut cs)| {
                cs.sort_unstable();
                cs.dedup();
                (sub, cs.into_boxed_slice())
            })
            .collect();
        self.class_to_calls = raw_class_to_calls
            .into_iter()
            .map(|(cid, mut cs)| {
                cs.sort_unstable();
                cs.dedup();
                (cid, cs.into_boxed_slice())
            })
            .collect();
        raw_no_class_calls.sort_unstable();
        raw_no_class_calls.dedup();
        self.no_class_calls = raw_no_class_calls.into_boxed_slice();

        let Some(hfid) = self.fid else { return };
        let Some(hfd) = module.func(hfid) else { return };
        let Some(&b_entry) = hfd.blocks.first() else {
            return;
        };

        let entry_is_acyclic = hfd.try_regions.is_empty()
            && !hfd
                .blocks
                .iter()
                .any(|&b| erek_analysis::control::block_succs(module, b).contains(&b_entry));

        if entry_is_acyclic && let Some(entry_bb) = module.block(b_entry) {
            let mut call_cals: Vec<Box<[FuncId]>> = Vec::new();
            let mut pos_map: HashMap<InstId, usize> = HashMap::with_capacity(entry_bb.insts.len());
            for &iid in &entry_bb.insts {
                let idx = call_cals.len();
                pos_map.insert(iid, idx);
                if matches!(module.inst(iid).map(|i| &i.op), Some(Op::Call { .. })) {
                    call_cals.push(collect_callees(iid));
                }
            }
            let mut post_cals = FuncBitSet::new(n_funcs);
            for &b in &hfd.blocks[1..] {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    if matches!(module.inst(iid).map(|i| &i.op), Some(Op::Call { .. })) {
                        for &c in callgraph.callees_of_call_at(iid) {
                            let _ = post_cals.set(c.index());
                        }
                        if let Some(cbs) = gap_edges.get(&iid) {
                            for &cb in cbs {
                                let _ = post_cals.set(cb.index());
                            }
                        }
                    }
                }
            }
            self.has_entry_order = true;
            self.entry_call_pos = pos_map;
            self.entry_call_callees = call_cals.into_boxed_slice();
            self.post_entry_callees = post_cals;
        }

        if hfd.blocks.len() >= 3 && hfd.try_regions.is_empty() {
            let b_loop_head = hfd.blocks[1];
            let mut branch_calls = HashMap::with_capacity(hfd.blocks.len() - 2);
            let mut branch_callees = HashMap::with_capacity(hfd.blocks.len() - 2);
            let mut seen: HashSet<BlockId> = HashSet::new();
            let mut queue: VecDeque<BlockId> = VecDeque::new();

            for &start_b in &hfd.blocks[2..] {
                seen.clear();
                queue.clear();
                seen.insert(start_b);
                queue.push_back(start_b);
                let mut calls_vec: Vec<InstId> = Vec::new();
                while let Some(cur_b) = queue.pop_front() {
                    if let Some(bb) = module.block(cur_b) {
                        for &iid in &bb.insts {
                            if matches!(module.inst(iid).map(|i| &i.op), Some(Op::Call { .. })) {
                                calls_vec.push(iid);
                            }
                        }
                    }
                    for sb in erek_analysis::control::block_succs(module, cur_b) {
                        if sb != b_loop_head && sb != b_entry && seen.insert(sb) {
                            queue.push_back(sb);
                        }
                    }
                }
                calls_vec.sort_unstable();
                calls_vec.dedup();
                let mut bs = FuncBitSet::new(n_funcs);
                for &hc in &calls_vec {
                    for &c in callgraph.callees_of_call_at(hc) {
                        let _ = bs.set(c.index());
                    }
                    if let Some(cbs) = gap_edges.get(&hc) {
                        for &cb in cbs {
                            let _ = bs.set(cb.index());
                        }
                    }
                }
                branch_calls.insert(start_b, calls_vec.into_boxed_slice());
                branch_callees.insert(start_b, bs);
            }
            self.branch_calls = branch_calls;
            self.branch_callees = branch_callees;
        }
    }
}

pub(super) fn build_harness_guard(module: &Module, harness_fid: Option<FuncId>) -> HarnessGuard {
    let Some(hfid) = harness_fid else {
        return HarnessGuard::default();
    };
    let Some(hfd) = module.func(hfid) else {
        return HarnessGuard::default();
    };

    let mut calls = HashSet::new();
    let mut alloc_sites = HashSet::new();
    let mut val_sites: HashMap<ValueId, HashSet<InstId>> = HashMap::new();
    let mut call_allowed_sites: HashMap<InstId, HashSet<InstId>> = HashMap::new();

    // Pass 1: record keyed allocs / `Call(New)` sites and `Mov`/`Phi` aliases.
    for &b in &hfd.blocks {
        let Some(bb) = module.block(b) else { continue };
        for &iid in &bb.insts {
            let Some(inst) = module.inst(iid) else {
                continue;
            };
            match &inst.op {
                op if is_keyed_alloc(op)
                    || matches!(
                        op,
                        Op::Call {
                            kind: CallKind::New | CallKind::NewSpread,
                            ..
                        }
                    ) =>
                {
                    alloc_sites.insert(iid);
                    if let Some(r) = inst.result {
                        val_sites.entry(r).or_default().insert(iid);
                    }
                }
                Op::Mov { src } => {
                    if let Some(r) = inst.result
                        && let Some(sites) = val_sites.get(src).cloned()
                    {
                        val_sites.entry(r).or_default().extend(sites);
                    }
                }
                Op::Phi { entries } => {
                    if let Some(r) = inst.result {
                        let mut merged = HashSet::new();
                        for (_, inc) in entries {
                            if let Some(sites) = val_sites.get(inc) {
                                merged.extend(sites.iter().copied());
                            }
                        }
                        if !merged.is_empty() {
                            val_sites.entry(r).or_default().extend(merged);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    // Pass 2: associate `this.context = ctx_v` sites with the owning component instance.
    for &b in &hfd.blocks {
        let Some(bb) = module.block(b) else { continue };
        for &iid in &bb.insts {
            let Some(inst) = module.inst(iid) else {
                continue;
            };
            match &inst.op {
                Op::StoreProp {
                    object,
                    name,
                    value,
                }
                | Op::StoreOwnPropName {
                    object,
                    name,
                    value,
                    ..
                } if module.sym.resolve(*name) == Some("context") => {
                    if let Some(sites) = val_sites.get(value).cloned() {
                        val_sites.entry(*object).or_default().extend(sites);
                    }
                }
                Op::Mov { src } => {
                    if let Some(r) = inst.result
                        && let Some(sites) = val_sites.get(src).cloned()
                    {
                        val_sites.entry(r).or_default().extend(sites);
                    }
                }
                _ => {}
            }
        }
    }

    // Pass 3: compute allowed harness allocation sites per call instruction.
    for &b in &hfd.blocks {
        let Some(bb) = module.block(b) else { continue };
        for &iid in &bb.insts {
            let Some(inst) = module.inst(iid) else {
                continue;
            };
            if let Op::Call { this, .. } = &inst.op {
                calls.insert(iid);
                let mut allowed = HashSet::new();
                if let Some(t) = this
                    && let Some(sites) = val_sites.get(t)
                {
                    allowed.extend(sites.iter().copied());
                }
                if let Some(r) = inst.result
                    && let Some(sites) = val_sites.get(&r)
                {
                    allowed.extend(sites.iter().copied());
                }
                if !allowed.is_empty() {
                    call_allowed_sites.insert(iid, allowed);
                }
            }
        }
    }

    let mut raw_site_to_calls: HashMap<InstId, Vec<InstId>> = HashMap::new();
    for (&h_call, allowed) in &call_allowed_sites {
        for &hr in allowed {
            raw_site_to_calls.entry(hr).or_default().push(h_call);
        }
    }
    let site_to_calls: HashMap<InstId, Box<[InstId]>> = raw_site_to_calls
        .into_iter()
        .map(|(hr, mut cs)| {
            cs.sort_unstable();
            cs.dedup();
            (hr, cs.into_boxed_slice())
        })
        .collect();

    let mut sorted_calls_vec: Vec<InstId> = calls.iter().copied().collect();
    sorted_calls_vec.sort_unstable();

    HarnessGuard {
        fid: Some(hfid),
        calls,
        sorted_calls: sorted_calls_vec.into_boxed_slice(),
        alloc_sites,
        call_allowed_sites,
        site_to_calls,
        ..HarnessGuard::default()
    }
}

pub(crate) fn resolve_global_sources(module: &Module, config: &TaintConfig) -> HashSet<Sym> {
    let global_names: HashSet<&str> = config
        .sources
        .iter()
        .filter_map(|s| match s {
            SourceSpec::GlobalLoad { name } => Some(name.as_str()),
            _ => None,
        })
        .collect();
    let mut global_sources = HashSet::new();
    if !global_names.is_empty() {
        for i in 0..module.sym.len() {
            let sym = Sym::new(i as u32);
            if let Some(s) = module.sym.resolve(sym)
                && global_names.contains(s)
            {
                global_sources.insert(sym);
            }
        }
    }
    global_sources
}

pub(crate) fn resolve_module_import_sources(
    module: &Module,
    links: &ModuleLinkTable,
    config: &TaintConfig,
) -> HashMap<(ClassId, u32), Option<Vec<Sym>>> {
    let mut module_import_sources: HashMap<(ClassId, u32), Option<Vec<Sym>>> = HashMap::new();
    let mut device_info_syms: Option<Vec<Sym>> = None;
    for spec in &config.sources {
        if let SourceSpec::ModuleImport {
            specifier,
            import_name,
        } = spec
        {
            let want_spec = normalize_sdk_specifier(specifier);
            for ci in 0..module.classes.len() {
                let cid = ClassId::new(ci as u32);
                let mut ext_idx = 0u32;
                while let Some(target) = links.external_load(cid, ext_idx) {
                    for &(s_sym, i_sym) in &target.external_imports {
                        let s_str = module.sym.resolve(s_sym).unwrap_or("");
                        let i_str = module.sym.resolve(i_sym).unwrap_or("");
                        let norm_s = normalize_sdk_specifier(s_str);
                        let matched = (s_str == specifier || norm_s == want_spec)
                            && import_name.as_deref().is_none_or(|w| w == i_str);
                        if !matched {
                            continue;
                        }
                        let canon_spec =
                            kit_canonical_alias(&norm_s, i_str).unwrap_or(norm_s.as_str());
                        let is_device_info_ns = canon_spec == "@ohos.deviceInfo"
                            && matches!(import_name.as_deref(), None | Some("deviceInfo"))
                            && matches!(i_str, "default" | "*" | "deviceInfo");
                        let entry_val = if is_device_info_ns {
                            let syms = device_info_syms.get_or_insert_with(|| {
                                let mut out = Vec::new();
                                for idx in 0..module.sym.len() {
                                    let sym = Sym::new(idx as u32);
                                    if let Some(name) = module.sym.resolve(sym)
                                        && matches!(name, "ODID" | "udid" | "serial" | "AAID")
                                    {
                                        out.push(sym);
                                    }
                                }
                                out
                            });
                            Some(syms.clone())
                        } else {
                            None
                        };
                        match module_import_sources.get_mut(&(cid, ext_idx)) {
                            Some(existing) => {
                                if entry_val.is_none() {
                                    *existing = None;
                                }
                            }
                            None => {
                                module_import_sources.insert((cid, ext_idx), entry_val);
                            }
                        }
                    }
                    ext_idx += 1;
                }
            }
        }
    }
    module_import_sources
}

pub(crate) fn resolve_namespace_import_sources(
    module: &Module,
    links: &ModuleLinkTable,
    config: &TaintConfig,
) -> HashMap<(ClassId, u32), Option<Vec<Sym>>> {
    let mut ns_sources: HashMap<(ClassId, u32), Option<Vec<Sym>>> = HashMap::new();
    let mut device_info_syms: Option<Vec<Sym>> = None;
    for spec in &config.sources {
        if let SourceSpec::ModuleImport {
            specifier,
            import_name,
        } = spec
        {
            let want_spec = normalize_sdk_specifier(specifier);
            for ci in 0..module.classes.len() {
                let cid = ClassId::new(ci as u32);
                let req_count = if let Some(esm) = module.class_es_module(cid) {
                    esm.module_requests.len()
                } else if module.classes.get(ci).is_some_and(|c| {
                    c.role.is_global()
                        || (c.role == erek_ir::ClassRole::Normal
                            && module.sym.resolve(c.descriptor) == Some("L_GLOBAL;"))
                }) {
                    module.module_requests.len()
                } else {
                    0
                };
                for req_idx in 0..(req_count as u32) {
                    let Some(s_sym) = links.namespace_external(cid, req_idx) else {
                        continue;
                    };
                    let s_str = module.sym.resolve(s_sym).unwrap_or("");
                    let norm_s = normalize_sdk_specifier(s_str);
                    if s_str != specifier && norm_s != want_spec {
                        continue;
                    }
                    let entry_val = match import_name.as_deref() {
                        Some(w) => {
                            let mut syms = Vec::new();
                            for idx in 0..module.sym.len() {
                                let sym = Sym::new(idx as u32);
                                if module.sym.resolve(sym) == Some(w) {
                                    syms.push(sym);
                                }
                            }
                            Some(syms)
                        }
                        None if norm_s == "@ohos.deviceInfo" => {
                            let syms = device_info_syms.get_or_insert_with(|| {
                                let mut out = Vec::new();
                                for idx in 0..module.sym.len() {
                                    let sym = Sym::new(idx as u32);
                                    if let Some(name) = module.sym.resolve(sym)
                                        && matches!(name, "ODID" | "udid" | "serial" | "AAID")
                                    {
                                        out.push(sym);
                                    }
                                }
                                out
                            });
                            Some(syms.clone())
                        }
                        None => None,
                    };
                    match ns_sources.get_mut(&(cid, req_idx)) {
                        Some(existing) => {
                            if entry_val.is_none() {
                                *existing = None;
                            } else if let (Some(ex), Some(add)) = (existing.as_mut(), entry_val) {
                                for s in add {
                                    if !ex.contains(&s) {
                                        ex.push(s);
                                    }
                                }
                            }
                        }
                        None => {
                            ns_sources.insert((cid, req_idx), entry_val);
                        }
                    }
                }
            }
        }
    }
    ns_sources
}

pub(crate) fn const_uint_specifier(module: &Module, v: ValueId) -> Option<u32> {
    let pv = crate::names::peel_movs_fast(module, v);
    let cid = match module.value(pv)?.def {
        ValueDef::Const(c) => c,
        ValueDef::Inst(iid) => match module.inst(iid)?.op {
            Op::LoadConst(c) => c,
            _ => return None,
        },
        ValueDef::Param(_) | ValueDef::ExceptionParam(_) => return None,
    };
    match module.consts.get(cid)? {
        Const::Int8(n) => Some(u32::from(*n)),
        Const::Int32(n) => Some(*n),
        Const::Int64(n) => u32::try_from(*n).ok(),
        Const::UInt64(n) => u32::try_from(*n).ok(),
        Const::Float32(bits) => {
            let f = f64::from(f32::from_bits(*bits));
            (f.is_finite() && f >= 0.0 && f <= f64::from(u32::MAX) && f.fract() == 0.0)
                .then_some(f as u32)
        }
        Const::Number(bits) => {
            let f = f64::from_bits(*bits);
            (f.is_finite() && f >= 0.0 && f <= f64::from(u32::MAX) && f.fract() == 0.0)
                .then_some(f as u32)
        }
        _ => None,
    }
}

#[derive(Clone, Debug, Default)]
pub(crate) struct RequireModuleInfo {
    pub(crate) spec_str: Option<String>,
    pub(crate) owner_classes: Vec<ClassId>,
    pub(crate) entry_funcs: Vec<FuncId>,
}

pub(crate) fn resolve_require_module_info(
    module: &Module,
    links: &ModuleLinkTable,
    callgraph: Option<&CallGraph>,
    iid: InstId,
    specifier: ValueId,
) -> RequireModuleInfo {
    let spec_sym = const_string_sym(module, specifier);
    let mut spec_str = spec_sym
        .and_then(|s| module.sym.resolve(s))
        .map(str::to_owned);
    let mod_num = const_uint_specifier(module, specifier)
        .or_else(|| spec_str.as_deref().and_then(|s| s.parse::<u32>().ok()));

    let mut owner_classes: Vec<ClassId> = Vec::new();
    let mut entry_funcs: Vec<FuncId> = Vec::new();
    let push_cid = |vec: &mut Vec<ClassId>, cid: ClassId| {
        if cid.index() < module.classes.len() && !vec.contains(&cid) {
            vec.push(cid);
        }
    };
    let push_fid = |vec: &mut Vec<FuncId>, fid: FuncId| {
        if fid.index() < module.functions.len() && !vec.contains(&fid) {
            vec.push(fid);
        }
    };

    if let Some(cg) = callgraph {
        for &cal in cg.callees_of_call_at(iid) {
            push_fid(&mut entry_funcs, cal);
            if let Some(fd) = module.func(cal) {
                let cid = links.func_class(cal).unwrap_or(fd.class_id);
                if module.class(cid).is_some_and(|cls| !cls.role.is_global()) {
                    push_cid(&mut owner_classes, cid);
                }
            }
        }
    }

    let norm_want = spec_str.as_deref().map(normalize_sdk_specifier);
    for rec in &module.module_records {
        let rec_name_str = module.sym.resolve(rec.name);
        let matches_rec = match &rec.kind {
            erek_ir::ModuleRecordKind::Metro { module_id } => mod_num == Some(*module_id),
            erek_ir::ModuleRecordKind::Cjs {
                module_id: Some(id),
            } => {
                mod_num == Some(*id)
                    || (spec_sym.is_some() && spec_sym == Some(rec.name))
                    || (spec_str.is_some() && rec_name_str == spec_str.as_deref())
            }
            erek_ir::ModuleRecordKind::Cjs { module_id: None }
            | erek_ir::ModuleRecordKind::Esm(_) => {
                (spec_sym.is_some() && spec_sym == Some(rec.name))
                    || (spec_str.is_some()
                        && rec_name_str.is_some_and(|rn| {
                            Some(rn) == spec_str.as_deref()
                                || norm_want.as_deref()
                                    == Some(normalize_sdk_specifier(rn).as_str())
                        }))
            }
        };
        if matches_rec {
            if spec_str.is_none()
                && let Some(rn) = rec_name_str
            {
                spec_str = Some(rn.to_owned());
            }
            if let Some(cid) = rec.owner_class {
                push_cid(&mut owner_classes, cid);
            }
            if let Some(ef) = rec.entry_func {
                push_fid(&mut entry_funcs, ef);
            }
        }
    }

    if let (Some(caller_cid), Some(ssym)) = (links.inst_class(module, iid), spec_sym) {
        let reqs: &[erek_ir::ModuleRequest] = if let Some(esm) = module.class_es_module(caller_cid)
        {
            &esm.module_requests
        } else {
            &module.module_requests
        };
        for (ri, req) in reqs.iter().enumerate() {
            if req.specifier == ssym
                && let Some(tcid) = links.namespace_target(caller_cid, ri as u32)
            {
                push_cid(&mut owner_classes, tcid);
            }
        }
    }

    RequireModuleInfo {
        spec_str,
        owner_classes,
        entry_funcs,
    }
}

pub(crate) fn resolve_require_module_sources(
    module: &Module,
    config: &TaintConfig,
) -> HashMap<InstId, Option<Vec<Sym>>> {
    let has_mod_import = config
        .sources
        .iter()
        .any(|s| matches!(s, SourceSpec::ModuleImport { .. }));
    if !has_mod_import {
        return HashMap::new();
    }
    let mut out_sources: HashMap<InstId, Option<Vec<Sym>>> = HashMap::new();
    let mut device_info_syms: Option<Vec<Sym>> = None;

    for fd in &module.functions {
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                let Op::RequireModule { specifier: spec_v } = &inst.op else {
                    continue;
                };
                let Some(s_sym) = const_string_sym(module, *spec_v) else {
                    continue;
                };
                let Some(s_str) = module.sym.resolve(s_sym) else {
                    continue;
                };
                let norm_s = normalize_sdk_specifier(s_str);
                for src in &config.sources {
                    let SourceSpec::ModuleImport {
                        specifier,
                        import_name,
                    } = src
                    else {
                        continue;
                    };
                    let want_spec = normalize_sdk_specifier(specifier);
                    if s_str != specifier && norm_s != want_spec {
                        continue;
                    }
                    let entry_val = match import_name.as_deref() {
                        Some("default" | "*") => None,
                        Some(w) => {
                            let mut syms = Vec::new();
                            for idx in 0..module.sym.len() {
                                let sym = Sym::new(idx as u32);
                                if module.sym.resolve(sym) == Some(w) {
                                    syms.push(sym);
                                }
                            }
                            Some(syms)
                        }
                        None if norm_s == "@ohos.deviceInfo" => {
                            let syms = device_info_syms.get_or_insert_with(|| {
                                let mut syms_out = Vec::new();
                                for idx in 0..module.sym.len() {
                                    let sym = Sym::new(idx as u32);
                                    if let Some(name) = module.sym.resolve(sym)
                                        && matches!(name, "ODID" | "udid" | "serial" | "AAID")
                                    {
                                        syms_out.push(sym);
                                    }
                                }
                                syms_out
                            });
                            Some(syms.clone())
                        }
                        None => None,
                    };
                    match out_sources.get_mut(&iid) {
                        Some(existing) => {
                            if entry_val.is_none() {
                                *existing = None;
                            } else if let (Some(ex), Some(add)) = (existing.as_mut(), entry_val) {
                                for s in add {
                                    if !ex.contains(&s) {
                                        ex.push(s);
                                    }
                                }
                            }
                        }
                        None => {
                            out_sources.insert(iid, entry_val);
                        }
                    }
                }
            }
        }
    }
    out_sources
}

pub(super) fn ctor_this_of_module(module: &Module, fid: FuncId) -> Option<ValueId> {
    let fd = module.func(fid)?;
    if fd.kind != erek_ir::FunctionKind::Constructor {
        return None;
    }
    let ParamBinding::Precise {
        this_slot: Some(slot),
        ..
    } = param_binding(module, fid)
    else {
        return None;
    };
    fd.params.get(slot).copied()
}

pub(crate) fn is_global_object(module: &Module, v: ValueId) -> bool {
    let root = crate::names::peel_movs_fast(module, v);
    let Some(ValueDef::Inst(iid)) = module.value(root).map(|val| val.def) else {
        return false;
    };
    matches!(module.inst(iid).map(|i| &i.op), Some(Op::LoadGlobalObject))
}

pub(super) fn build_variadic_ops_index(module: &Module) -> VariadicOpsMap {
    let mut out = super::DetHashMap::default();
    for (fi, f) in module.functions.iter().enumerate() {
        if f.blocks.is_empty() {
            continue;
        }
        let mut entries = Vec::new();
        for &b in &f.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                if inst.result.is_none() {
                    continue;
                }
                match &inst.op {
                    Op::GetUnmappedArgs => entries.push((iid, None)),
                    Op::CopyRestArgs { start_index } => entries.push((iid, Some(*start_index))),
                    _ => {}
                }
            }
        }
        if !entries.is_empty() {
            out.insert(FuncId::new(fi as u32), entries.into_boxed_slice());
        }
    }
    out
}

pub(super) struct ExceptionIndexes {
    pub(super) func_handler_exc: HashMap<(FuncId, BlockId), ValueId>,
    pub(super) protected_handler_edges: HashSet<(BlockId, BlockId)>,
    pub(super) catch_entry_insts: FuncBitSet,
    pub(super) protected_blocks: FuncBitSet,
    pub(super) catch_all_blocks: FuncBitSet,
}

pub(super) fn build_exception_indexes(module: &Module) -> ExceptionIndexes {
    let mut func_handler_exc = HashMap::new();
    let mut protected_handler_edges = HashSet::new();
    let mut catch_entry_insts = FuncBitSet::new(module.insts.len());
    let mut protected_blocks = FuncBitSet::new(module.blocks.len());
    let mut catch_all_blocks = FuncBitSet::new(module.blocks.len());
    for (fi, f) in module.functions.iter().enumerate() {
        if f.try_regions.is_empty() {
            continue;
        }
        let fid = FuncId::new(fi as u32);
        for region in &f.try_regions {
            let has_catches = !region.catches.is_empty();
            let region_catch_all = region
                .catches
                .iter()
                .any(|c| c.type_class.is_none() && f.blocks.contains(&c.handler));
            for catch in &region.catches {
                func_handler_exc
                    .entry((fid, catch.handler))
                    .or_insert(catch.exception);
                if let Some(first_iid) = module
                    .block(catch.handler)
                    .and_then(|bb| bb.insts.first().copied())
                {
                    let _ = catch_entry_insts.set(first_iid.index());
                }
                for &prot_b in &region.protected {
                    protected_handler_edges.insert((prot_b, catch.handler));
                }
            }
            if has_catches || region_catch_all {
                for &prot_b in &region.protected {
                    if has_catches {
                        let _ = protected_blocks.set(prot_b.index());
                    }
                    if region_catch_all {
                        let _ = catch_all_blocks.set(prot_b.index());
                    }
                }
            }
        }
    }
    ExceptionIndexes {
        func_handler_exc,
        protected_handler_edges,
        catch_entry_insts,
        protected_blocks,
        catch_all_blocks,
    }
}

pub(super) fn build_global_stores_map(module: &Module) -> (HashMap<Sym, Vec<ValueId>>, bool) {
    let mut out: HashMap<Sym, Vec<ValueId>> = HashMap::new();
    let mut has_dyn = false;
    for f in &module.functions {
        for &b in &f.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::StoreGlobal { name, value }
                    | Op::StoreGlobalRecord { name, value, .. }
                    | Op::TryStoreGlobal { name, value } => {
                        out.entry(*name).or_default().push(*value);
                    }
                    Op::StoreProp {
                        object,
                        name,
                        value,
                    }
                    | Op::StoreOwnPropName {
                        object,
                        name,
                        value,
                        ..
                    } if is_global_object(module, *object) => {
                        out.entry(*name).or_default().push(*value);
                    }
                    Op::StorePropDyn { object, key, value }
                    | Op::StoreOwnPropDyn {
                        object, key, value, ..
                    } if is_global_object(module, *object) => {
                        if let Some(k_sym) = const_string_sym(module, *key) {
                            out.entry(k_sym).or_default().push(*value);
                        } else {
                            has_dyn = true;
                        }
                    }
                    Op::StorePropIdx { object, .. }
                    | Op::StoreOwnPropIdx { object, .. }
                    | Op::CopyDataProps { dst: object, .. }
                    | Op::ArraySpread { dst: object, .. }
                        if is_global_object(module, *object) =>
                    {
                        has_dyn = true;
                    }
                    _ => {}
                }
            }
        }
    }
    (out, has_dyn)
}

pub(super) fn collect_class_static_method_sites(
    module: &Module,
    cls: &DefineClassData,
    class_site: InstId,
    static_method_class_sites: &mut HashMap<FuncId, Vec<InstId>>,
) {
    match module.consts.get(cls.members) {
        Some(Const::ArrayLiteral(items)) => {
            let mut has_pending_name = false;
            let mut pair_idx = 0usize;
            for &item_cid in items {
                match module.consts.get(item_cid) {
                    Some(Const::String(_)) => has_pending_name = true,
                    Some(Const::MethodRef { func: mfid, .. }) => {
                        let is_static = cls
                            .member_attrs
                            .get(pair_idx)
                            .is_some_and(|attr| attr.is_static);
                        if has_pending_name && is_static {
                            let entry = static_method_class_sites.entry(*mfid).or_default();
                            if entry.last() != Some(&class_site) {
                                entry.push(class_site);
                            }
                        }
                        has_pending_name = false;
                        pair_idx += 1;
                    }
                    _ => {}
                }
            }
        }
        Some(Const::ObjectLiteral { keys, values }) => {
            for (idx, (&k_cid, &v_cid)) in keys.iter().zip(values.iter()).enumerate() {
                if let (Some(Const::String(_)), Some(Const::MethodRef { func: mfid, .. })) =
                    (module.consts.get(k_cid), module.consts.get(v_cid))
                    && cls.member_attrs.get(idx).is_some_and(|attr| attr.is_static)
                {
                    let entry = static_method_class_sites.entry(*mfid).or_default();
                    if entry.last() != Some(&class_site) {
                        entry.push(class_site);
                    }
                }
            }
        }
        _ => {}
    }
}

impl<'m> TaintProblem<'m> {
    #[inline]
    pub(super) fn is_variadic_args_site(&self, site: InstId) -> bool {
        matches!(
            self.module.inst(site).map(|i| &i.op),
            Some(Op::GetUnmappedArgs | Op::CopyRestArgs { .. })
        )
    }

    #[inline]
    pub(super) fn is_func_main_0_site(&self, site: InstId) -> bool {
        self.links
            .inst_func(self.module, site)
            .is_some_and(|fid| self.func_is_main_0.get(fid.index()))
    }

    pub(crate) fn require_module_info_at(&self, iid: InstId) -> Option<RequireModuleInfo> {
        let Op::RequireModule { specifier } = &self.module.inst(iid)?.op else {
            return None;
        };
        Some(resolve_require_module_info(
            self.module,
            &self.links,
            Some(self.callgraph),
            iid,
            *specifier,
        ))
    }

    pub(super) fn call_matches_sink_leaf(
        &self,
        caller: FuncId,
        call: InstId,
        inst: &erek_ir::Inst,
    ) -> bool {
        if self.sink_leaves.is_empty() {
            return false;
        }
        let Op::Call { callee, .. } = &inst.op else {
            return false;
        };
        if let Some(leaf) = call_method_leaf(self.module, inst)
            && self
                .module
                .sym
                .resolve(leaf)
                .map(|s| s.rsplit('.').next().unwrap_or(s))
                .is_some_and(|l| self.sink_leaves.contains(l))
        {
            return true;
        }
        if self.callgraph.callees_of_call_at(call).iter().any(|&f| {
            self.module
                .func(f)
                .and_then(|fd| self.module.sym.resolve(fd.name))
                .map(|s| s.rsplit('.').next().unwrap_or(s))
                .is_some_and(|l| self.sink_leaves.contains(l))
        }) {
            return true;
        }
        if let Some(leaf_sym) =
            quick_callee_leaf_sym(self.module, &self.links, &self.prop_stores, caller, *callee)
        {
            return self
                .module
                .sym
                .resolve(leaf_sym)
                .map(|s| s.rsplit('.').next().unwrap_or(s))
                .is_some_and(|l| self.sink_leaves.contains(l));
        }
        callee_name_candidates_indexed(
            self.module,
            &self.links,
            Some(&self.prop_stores),
            caller,
            *callee,
        )
        .iter()
        .any(|c| self.sink_leaves.contains(c.rsplit('.').next().unwrap_or(c)))
    }

    /// Precompute the exact `InstId` bitset of call sites matching `self.config.sinks`
    /// (`collect_hits` candidate rules; `#99`).
    pub(super) fn build_sink_call_sites(&self) -> FuncBitSet {
        if self.config.sinks.is_empty() {
            return FuncBitSet::default();
        }
        let sink_names: HashSet<&str> = self
            .config
            .sinks
            .iter()
            .map(|SinkSpec::Call { name }| name.as_str())
            .collect();
        let mut out = FuncBitSet::new(self.module.insts.len());
        for (call_iid, edge) in self.callgraph.sites() {
            if Some(edge.caller) == self.harness.fid {
                continue;
            }
            let Some(inst) = self.module.inst(call_iid) else {
                continue;
            };
            let Op::Call { callee, .. } = &inst.op else {
                continue;
            };
            if let Some(leaf_sym) = quick_callee_leaf_sym(
                self.module,
                &self.links,
                &self.prop_stores,
                edge.caller,
                *callee,
            ) {
                let direct_match = self
                    .module
                    .sym
                    .resolve(leaf_sym)
                    .map(|s| s.rsplit('.').next().unwrap_or(s))
                    .is_some_and(|l| self.sink_leaves.contains(l));
                let resolved_match = !direct_match
                    && self
                        .callgraph
                        .callees_of_call_at(call_iid)
                        .iter()
                        .any(|&f| {
                            self.module
                                .func(f)
                                .and_then(|fd| self.module.sym.resolve(fd.name))
                                .map(|n| n.rsplit('.').next().unwrap_or(n))
                                .is_some_and(|l| self.sink_leaves.contains(l))
                        });
                if !direct_match && !resolved_match {
                    continue;
                }
            }
            let mut cands = callee_name_candidates_indexed(
                self.module,
                &self.links,
                Some(&self.prop_stores),
                edge.caller,
                *callee,
            );
            for &f in self.callgraph.callees_of_call_at(call_iid) {
                if let Some(fd) = self.module.func(f)
                    && let Some(n) = self.module.sym.resolve(fd.name)
                    && !cands.iter().any(|x| x == n)
                {
                    cands.push(n.to_owned());
                }
            }
            if cands.iter().any(|c| sink_names.contains(c.as_str())) {
                let _ = out.set(call_iid.index());
            }
        }
        if sink_names.contains("require") {
            for (fi, fd) in self.module.functions.iter().enumerate() {
                let fid = FuncId::new(fi as u32);
                if Some(fid) == self.harness.fid {
                    continue;
                }
                for &b in &fd.blocks {
                    let Some(bb) = self.module.block(b) else {
                        continue;
                    };
                    for &iid in &bb.insts {
                        if matches!(
                            self.module.inst(iid).map(|i| &i.op),
                            Some(Op::RequireModule { .. })
                        ) {
                            let _ = out.set(iid.index());
                        }
                    }
                }
            }
        }
        out
    }

    /// Pre-collect allocation sites mutated by `Op::DefineGetterSetterByValue` or
    /// `Op::SetObjectWithProto` so shallow copies treat getter/custom-proto sources
    /// conservatively (`#98`).
    pub(super) fn collect_non_plain_data_sites(&self) -> HashSet<InstId> {
        let mut out = HashSet::new();
        for (fi, f) in self.module.functions.iter().enumerate() {
            if Some(FuncId::new(fi as u32)) == self.harness.fid || f.blocks.is_empty() {
                continue;
            }
            for &b in &f.blocks {
                let Some(bb) = self.module.block(b) else {
                    continue;
                };
                for &iid in &bb.insts {
                    let Some(inst) = self.module.inst(iid) else {
                        continue;
                    };
                    if let Op::DefineGetterSetterByValue { obj, .. }
                    | Op::SetObjectWithProto { obj, .. } = &inst.op
                    {
                        let oracle = self.oracle.borrow();
                        for s in oracle.known_sites_at(*obj, iid).iter() {
                            out.insert(s);
                        }
                        for s in oracle.site_info_at(*obj, iid).sites.iter() {
                            out.insert(s);
                        }
                    }
                }
            }
        }
        out
    }

    /// Mark any `Op::AllocClosure` sites among `args` as escaped (`escaped_sites` +
    /// `esc_queue`) on non-escaping telemetry/void calls (`@ohos.hiSysEvent.write`, etc.)
    /// so async error callbacks still mark their captured `NewLexEnv` escaped while
    /// plain telemetry payload objects in `args[0]` stay non-escaped (`#98`).
    pub(super) fn mark_closure_args_escaped(
        &self,
        call_iid: InstId,
        args: &[ValueId],
        escaped_sites: &mut HashSet<InstId>,
        esc_queue: &mut VecDeque<InstId>,
    ) {
        let mut stack = Vec::new();
        let mut seen = Vec::new();
        for &a in args {
            let known = self.oracle.borrow().known_sites_at(a, call_iid);
            for s in known.iter() {
                if matches!(
                    self.module.inst(s).map(|i| &i.op),
                    Some(Op::AllocClosure { .. })
                ) && escaped_sites.insert(s)
                {
                    esc_queue.push_back(s);
                }
            }
            stack.clear();
            seen.clear();
            stack.push(a);
            while let Some(raw_v) = stack.pop() {
                let v = crate::names::peel_movs_fast(self.module, raw_v);
                if seen.contains(&v) || seen.len() >= 16 {
                    continue;
                }
                seen.push(v);
                let Some(ValueDef::Inst(diid)) = self.module.value(v).map(|val| val.def) else {
                    continue;
                };
                match self.module.inst(diid).map(|i| &i.op) {
                    Some(Op::DefineFunc { .. } | Op::AllocClosure { .. }) => {
                        if escaped_sites.insert(diid) {
                            esc_queue.push_back(diid);
                        }
                    }
                    Some(Op::Phi { entries }) => {
                        for (_, inc) in entries {
                            stack.push(*inc);
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    /// Whether a bodyless call site resolves statically to a registered
    /// non-escaping void summary (`flows.is_empty() && callback.is_none()`) or a
    /// known pure logging / telemetry sink (`@ohos.hilog.*`, `@ohos.hiSysEvent.write`,
    /// `@ohos.hiTraceMeter.*`, `@ohos.bytrace.*`, `console.*`).
    pub(super) fn is_known_non_escaping_void_call(
        &self,
        caller_fid: FuncId,
        call_iid: InstId,
        inst: &erek_ir::Inst,
    ) -> bool {
        let Op::Call {
            callee, args, kind, ..
        } = &inst.op
        else {
            return false;
        };
        if !matches!(kind, CallKind::Direct | CallKind::Dynamic) {
            return false;
        }
        let caller_cid = self
            .links
            .func_class(caller_fid)
            .or_else(|| self.module.func(caller_fid).map(|f| f.class_id))
            .unwrap_or(ClassId::new(0));
        {
            let mut stack = vec![*callee];
            let mut visited = HashSet::new();
            let mut any_leaf = false;
            while let Some(raw_v) = stack.pop() {
                let cur = crate::names::peel_movs_fast(self.module, raw_v);
                if !visited.insert(cur) {
                    continue;
                }
                if visited.len() > 16 {
                    return false;
                }
                let Some(ValueDef::Inst(diid)) = self.module.value(cur).map(|v| v.def) else {
                    return false;
                };
                match self.module.inst(diid).map(|i| &i.op) {
                    Some(Op::LoadProp { object, .. }) => stack.push(*object),
                    Some(Op::Phi { entries }) if !entries.is_empty() => {
                        for (_, inc) in entries {
                            stack.push(*inc);
                        }
                    }
                    Some(Op::TryGetGlobal { name, .. }) => {
                        if self.global_stores.contains_key(name)
                            || (self.has_dyn_global_store
                                && self.module.sym.resolve(*name) != Some("console"))
                        {
                            return false;
                        }
                        any_leaf = true;
                    }
                    Some(Op::LoadModuleVar { index, kind }) if !kind.is_local() => {
                        if !self
                            .links
                            .external_load(caller_cid, *index)
                            .is_some_and(|t| t.slots.is_empty())
                        {
                            return false;
                        }
                        any_leaf = true;
                    }
                    Some(Op::GetModuleNamespace { index }) => {
                        if self.links.namespace_target(caller_cid, *index).is_some() {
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

        let is_logging_name = |cand: &str| -> bool {
            let is_hilog_m = |m: &str| {
                matches!(
                    m,
                    "debug" | "info" | "warn" | "error" | "fatal" | "isLoggable"
                )
            };
            let is_console_m = |m: &str| {
                matches!(
                    m,
                    "log"
                        | "info"
                        | "warn"
                        | "error"
                        | "debug"
                        | "trace"
                        | "dir"
                        | "assert"
                        | "time"
                        | "timeEnd"
                        | "timeLog"
                        | "count"
                        | "countReset"
                        | "group"
                        | "groupCollapsed"
                        | "groupEnd"
                )
            };
            let is_hitrace_m = |m: &str| {
                matches!(
                    m,
                    "startTrace"
                        | "finishTrace"
                        | "traceByValue"
                        | "startSyncTrace"
                        | "finishSyncTrace"
                        | "startAsyncTrace"
                        | "finishAsyncTrace"
                )
            };
            let is_bytrace_m = |m: &str| matches!(m, "startTrace" | "finishTrace" | "traceByValue");
            cand == "@ohos.hiSysEvent.write"
                || cand == "@kit.PerformanceAnalysisKit.hiSysEvent.write"
                || cand.strip_prefix("@ohos.hilog.").is_some_and(is_hilog_m)
                || cand
                    .strip_prefix("@kit.PerformanceAnalysisKit.hilog.")
                    .is_some_and(is_hilog_m)
                || cand
                    .strip_prefix("@kit.PerformanceAnalysisKit.")
                    .is_some_and(is_hilog_m)
                || cand
                    .strip_prefix("@ohos.hiTraceMeter.")
                    .is_some_and(is_hitrace_m)
                || cand
                    .strip_prefix("@kit.PerformanceAnalysisKit.hiTraceMeter.")
                    .is_some_and(is_hitrace_m)
                || cand
                    .strip_prefix("@ohos.bytrace.")
                    .is_some_and(is_bytrace_m)
                || cand.strip_prefix("console.").is_some_and(is_console_m)
        };
        let is_void_summary = |cand: &str| -> bool {
            self.registry
                .peek(cand, args.len())
                .is_some_and(|s| s.flows.is_empty() && s.callback.is_none())
        };

        if self.arkui.is_bookkeeping_noop_call(call_iid) || self.arkui.is_view_create_call(call_iid)
        {
            return true;
        }
        if let SiteClass::Summary { name, .. } = self.compute_class(call_iid, true).0
            && is_void_summary(&name)
        {
            return true;
        }
        let is_arkui_stack_void = |cand: &str| -> bool {
            if args.is_empty() {
                matches!(
                    cand,
                    "If.pop"
                        | "Column.pop"
                        | "Row.pop"
                        | "Stack.pop"
                        | "Flex.pop"
                        | "Grid.pop"
                        | "List.pop"
                        | "ListItem.pop"
                        | "Text.pop"
                        | "Image.pop"
                        | "Button.pop"
                        | "Span.pop"
                        | "Swiper.pop"
                        | "Tabs.pop"
                        | "TabContent.pop"
                        | "Navigator.pop"
                        | "NavDestination.pop"
                        | "Navigation.pop"
                        | "Scroll.pop"
                        | "RelativeContainer.pop"
                        | "ForEach.pop"
                        | "LazyForEach.pop"
                        | "ViewPU.pop"
                        | "ViewV2.pop"
                        | "__Common__.pop"
                )
            } else if args.len() == 1 {
                matches!(cand, "ViewPU.create" | "ViewV2.create" | "View.create")
                    || (cand == "If.branchId" && self.cannot_be_user_heap_site(args[0]))
            } else {
                false
            }
        };
        let cands = callee_name_candidates_indexed(
            self.module,
            &self.links,
            Some(&self.prop_stores),
            caller_fid,
            *callee,
        );
        !cands.is_empty()
            && cands.iter().all(|c| {
                is_logging_name(c.as_str())
                    || is_arkui_stack_void(c.as_str())
                    || is_void_summary(c.as_str())
            })
    }

    /// Mark `ns_cid` exported slots in `unk_module_slots` only when a `GetModuleNamespace`
    /// result is dynamically inspected/escaped or its named `LoadProp` has `has_unknown` (`#98`).
    pub(super) fn collect_unk_namespace_slots(
        &self,
        f: &erek_ir::FunctionData,
        f_cid: ClassId,
        ns_res: Option<ValueId>,
        req_index: u32,
        unk_module_slots: &mut HashSet<(ClassId, u32)>,
    ) {
        let Some(ns_cid) = self.links.namespace_target(f_cid, req_index) else {
            return;
        };
        let Some(ns_map) = self.links.namespace_exports(ns_cid) else {
            return;
        };
        let Some(rv) = ns_res else {
            return;
        };
        let mark_all = |unk: &mut HashSet<(ClassId, u32)>| {
            for slots in ns_map.values() {
                for sr in slots {
                    unk.insert((sr.class_id, sr.slot));
                }
            }
        };

        let mut ns_vals: HashSet<ValueId> = HashSet::from([rv]);
        let mut changed = true;
        while changed {
            changed = false;
            for &b in &f.blocks {
                let Some(bb) = self.module.block(b) else {
                    continue;
                };
                for &uiid in &bb.insts {
                    if let Some(uinst) = self.module.inst(uiid)
                        && let Op::Mov { src } = &uinst.op
                        && ns_vals.contains(src)
                        && let Some(mr) = uinst.result
                    {
                        changed |= ns_vals.insert(mr);
                    }
                }
            }
        }

        for &b in &f.blocks {
            let Some(bb) = self.module.block(b) else {
                continue;
            };
            for &uiid in &bb.insts {
                let Some(uinst) = self.module.inst(uiid) else {
                    continue;
                };
                let mut touches = false;
                uinst.op.for_each_operand(|ov| {
                    if ns_vals.contains(&ov) {
                        touches = true;
                    }
                });
                if !touches {
                    continue;
                }
                match &uinst.op {
                    Op::Mov { .. } => {}
                    Op::LoadProp { object, name } if ns_vals.contains(object) => {
                        let is_unk = uinst.result.is_none_or(|lrv| {
                            self.oracle.borrow().site_info_at(lrv, uiid).has_unknown
                        });
                        if is_unk && let Some(slots) = ns_map.get(name) {
                            for sr in slots {
                                unk_module_slots.insert((sr.class_id, sr.slot));
                            }
                        }
                    }
                    Op::Call {
                        callee,
                        this: Some(tv),
                        args,
                        ..
                    } if ns_vals.contains(tv)
                        && !ns_vals.contains(callee)
                        && !args.iter().any(|a| ns_vals.contains(a))
                        && self.call_has_body_callee(uiid)
                        && !self.call_resolution_incomplete(uiid) =>
                    {
                        let any_uses_this =
                            self.callgraph.callees_of_call_at(uiid).iter().any(|&c| {
                                let Some(cfd) = self.module.func(c) else {
                                    return true;
                                };
                                let ParamBinding::Precise { this_slot, .. } =
                                    param_binding(self.module, c)
                                else {
                                    return true;
                                };
                                let Some(ts) = this_slot.and_then(|s| cfd.params.get(s).copied())
                                else {
                                    return false;
                                };
                                cfd.blocks.iter().any(|&cb| {
                                    self.module.block(cb).is_some_and(|cbb| {
                                        cbb.insts.iter().any(|&ci| {
                                            self.module
                                                .inst(ci)
                                                .is_some_and(|cinst| cinst.op.has_operand(ts))
                                        })
                                    })
                                })
                            });
                        if any_uses_this {
                            mark_all(unk_module_slots);
                            return;
                        }
                    }
                    _ => {
                        mark_all(unk_module_slots);
                        return;
                    }
                }
            }
        }
    }
}

/// Whether `vs` is a plain `AllocObject` / `AllocArray` data literal with no
/// getter/setter accessors or custom prototype mutations (`ECMA-262 §20.1.2.1`).
pub(super) fn is_plain_shallow_src(
    module: &Module,
    non_plain_data_sites: &HashSet<InstId>,
    vs: InstId,
    array_only: bool,
) -> bool {
    if non_plain_data_sites.contains(&vs) {
        return false;
    }
    match module.inst(vs).map(|i| &i.op) {
        Some(Op::AllocArray { .. }) => true,
        Some(Op::AllocObject { shape }) if !array_only => !matches!(
            module.consts.get(*shape),
            Some(Const::ObjectLiteral { values, .. })
                if values.iter().any(|&vc| {
                    matches!(
                        module.consts.get(vc),
                        Some(Const::MethodRef {
                            kind: LitMethodKind::Getter | LitMethodKind::Setter,
                            ..
                        })
                    )
                })
        ),
        _ => false,
    }
}

/// Propagate child `store_edges[src_s]` transitively across `shallow_copy_edges`
/// (`(dst_s, src_s)`), then mark children of `unknown_shallow_srcs` escaped (`#98`).
pub(super) fn propagate_shallow_copy_store_edges(
    shallow_copy_edges: &[(InstId, InstId)],
    unknown_shallow_srcs: &[InstId],
    store_edges: &mut HashMap<InstId, Vec<InstId>>,
    escaped_sites: &mut HashSet<InstId>,
    esc_queue: &mut VecDeque<InstId>,
) {
    if !shallow_copy_edges.is_empty() {
        let mut fwd_copy: HashMap<InstId, Vec<InstId>> = HashMap::new();
        for &(dst_s, src_s) in shallow_copy_edges {
            if dst_s != src_s {
                fwd_copy.entry(src_s).or_default().push(dst_s);
            }
        }
        let mut q: VecDeque<InstId> = VecDeque::new();
        let mut in_q: HashSet<InstId> = HashSet::new();
        let mut src_keys: Vec<InstId> = fwd_copy.keys().copied().collect();
        src_keys.sort_unstable();
        for src_s in src_keys {
            if let Some(dsts) = fwd_copy.get_mut(&src_s) {
                dsts.sort_unstable();
                dsts.dedup();
            }
            if store_edges.get(&src_s).is_some_and(|ch| !ch.is_empty()) && in_q.insert(src_s) {
                q.push_back(src_s);
            }
        }
        while let Some(src_s) = q.pop_front() {
            in_q.remove(&src_s);
            let Some(children) = store_edges.get(&src_s).cloned() else {
                continue;
            };
            if children.is_empty() {
                continue;
            }
            let Some(dsts) = fwd_copy.get(&src_s) else {
                continue;
            };
            for &dst_s in dsts {
                let dst_list = store_edges.entry(dst_s).or_default();
                let prev_len = dst_list.len();
                let has_new = children.iter().any(|c| dst_list.binary_search(c).is_err());
                if has_new {
                    dst_list.extend_from_slice(&children);
                    dst_list.sort_unstable();
                    dst_list.dedup();
                }
                if dst_list.len() > prev_len && fwd_copy.contains_key(&dst_s) && in_q.insert(dst_s)
                {
                    q.push_back(dst_s);
                }
            }
        }
    }
    for &src_s in unknown_shallow_srcs {
        if let Some(children) = store_edges.get(&src_s) {
            for &child_s in children {
                if escaped_sites.insert(child_s) {
                    esc_queue.push_back(child_s);
                }
            }
        }
    }
}
