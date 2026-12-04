//! Callee-name resolution through the global-load and module-import def chain —
//! the matcher that makes summaries and sinks work when the call graph says
//! `UnknownCallees` (corpus reality: ~97% of call sites load their callee via
//! `TryGetGlobal`, mutable across scripts, so the edge is never resolved — but
//! the NAME is static).
//!
//! A call `print(x)` lifts to `%f = TryGetGlobal("print"); call %f`.
//! The callee value's def chain statically carries the global's name, so
//! name-keyed summaries/sinks fire independently of call-graph resolution.
//! Qualified names are built through property loads: `console.log(x)` lifts to
//! `%g = TryGetGlobal("console"); %f = LoadProp(%g, "log"); call %f` →
//! candidate `"console.log"`.
//!
//! Candidates are returned most-qualified first. Bare property names
//! (`"log"` alone) are deliberately NOT emitted: a bare-method registry key
//! would collide across every object with a same-named method. Resolved-callee
//! [`erek_ir::FunctionData`] names are matched by the driver on top of these
//! candidates (directly-resolved internal functions).

use std::borrow::Cow;
use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::fmt;
use std::ops::Deref;
use std::rc::Rc;

pub use erek_analysis::dataflow::call_base_value;
use erek_analysis::module_link::{ModuleLinkTable, ModuleSlotRef};
use erek_ir::module::ExportDecl;
use erek_ir::{CallKind, ClassId, Const, FuncId, Module, Op, Sym, ValueDef, ValueId};

use crate::platform::PlatformNameRules;

/// Per-root safety step cap on `resolve_iterative` and `resolve_namespace_classes`
/// so cyclic cross-module `StoreModuleVar` / `Phi` webs where `had_cycle`
/// suppresses memoization always terminate in bounded `O(1)` work (`#78`, `#84`).
const MAX_RESOLVE_STEPS: usize = 8_192;

type CalleeMemoMap = HashMap<(FuncId, ValueId), Rc<[String]>>;
type NsMemoMap = HashMap<(FuncId, ValueId), Rc<[ClassId]>>;
type RulesCacheKey = Option<(std::any::TypeId, u64)>;

/// Allocation-free slice view over resolved internal ES module namespace [`ClassId`]s.
pub(crate) enum NsClasses {
    Empty,
    Shared(Rc<[ClassId]>),
    Owned(Vec<ClassId>),
}

impl Deref for NsClasses {
    type Target = [ClassId];

    #[inline]
    fn deref(&self) -> &[ClassId] {
        match self {
            Self::Empty => &[],
            Self::Shared(rc) => rc,
            Self::Owned(v) => v,
        }
    }
}

/// Pre-indexed `(ClassId, prop_name)` -> `(method FuncId, stored ValueId)` table
/// plus shared single-threaded `(FuncId, ValueId)` callee-name and namespace-class
/// memoization tables across `TaintProblem` and `collect_hits` (`#78`, `#84`, `#98`).
pub struct ClassPropStores {
    by_class_prop: HashMap<(ClassId, Sym), Vec<(FuncId, ValueId)>>,
    callee_memo: RefCell<CalleeMemoMap>,
    callee_memo_rules_id: Cell<Option<RulesCacheKey>>,
    ns_memo: RefCell<NsMemoMap>,
    empty_strings: Rc<[String]>,
    empty_classes: Rc<[ClassId]>,
}

impl Default for ClassPropStores {
    fn default() -> Self {
        Self {
            by_class_prop: HashMap::new(),
            callee_memo: RefCell::new(HashMap::new()),
            callee_memo_rules_id: Cell::new(None),
            ns_memo: RefCell::new(HashMap::new()),
            empty_strings: Rc::from(&[][..]),
            empty_classes: Rc::from(&[][..]),
        }
    }
}

impl Clone for ClassPropStores {
    fn clone(&self) -> Self {
        Self {
            by_class_prop: self.by_class_prop.clone(),
            callee_memo: RefCell::new(self.callee_memo.borrow().clone()),
            callee_memo_rules_id: Cell::new(self.callee_memo_rules_id.get()),
            ns_memo: RefCell::new(self.ns_memo.borrow().clone()),
            empty_strings: Rc::clone(&self.empty_strings),
            empty_classes: Rc::clone(&self.empty_classes),
        }
    }
}

impl fmt::Debug for ClassPropStores {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ClassPropStores")
            .field("class_props", &self.by_class_prop.len())
            .field("callee_memo_len", &self.callee_memo.borrow().len())
            .field("ns_memo_len", &self.ns_memo.borrow().len())
            .finish()
    }
}

impl ClassPropStores {
    /// Build the `(ClassId, prop_name)` property-store index over `module`.
    #[must_use]
    pub fn build(module: &Module) -> Self {
        let mut by_class_prop: HashMap<(ClassId, Sym), Vec<(FuncId, ValueId)>> = HashMap::new();
        for (ci, cls) in module.classes.iter().enumerate() {
            let cid = ClassId::new(ci as u32);
            for &mfid in &cls.methods {
                let Some(fd) = module.func(mfid) else {
                    continue;
                };
                for &b in &fd.blocks {
                    let Some(bb) = module.block(b) else { continue };
                    for &iid in &bb.insts {
                        let Some(inst) = module.inst(iid) else {
                            continue;
                        };
                        if let Op::StoreProp { name, value, .. }
                        | Op::StoreOwnPropName { name, value, .. } = &inst.op
                        {
                            by_class_prop
                                .entry((cid, *name))
                                .or_default()
                                .push((mfid, *value));
                        }
                    }
                }
            }
        }
        Self {
            by_class_prop,
            ..Self::default()
        }
    }

    /// Borrow all `(method_func, stored_value)` pairs stored to `(cid, prop_name)`.
    #[must_use]
    pub fn get(&self, cid: ClassId, prop_name: Sym) -> &[(FuncId, ValueId)] {
        self.by_class_prop
            .get(&(cid, prop_name))
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    #[inline]
    fn sync_rules_memo(&self, rules_id: RulesCacheKey) {
        if self.callee_memo_rules_id.get() != Some(rules_id) {
            self.callee_memo.borrow_mut().clear();
            self.callee_memo_rules_id.set(Some(rules_id));
        }
    }
}

#[inline]
fn rules_cache_id(name_rules: Option<&dyn PlatformNameRules>) -> RulesCacheKey {
    name_rules.map(|r| (r.cache_type_id(), r.cache_instance_id()))
}

/// Normalize a module specifier string using optional [`PlatformNameRules`],
/// borrowing `raw` unchanged when `name_rules` is `None`.
#[must_use]
#[inline]
pub fn normalize_specifier_with_rules<'a>(
    raw: &'a str,
    name_rules: Option<&dyn PlatformNameRules>,
) -> Cow<'a, str> {
    match name_rules {
        Some(rules) => rules.normalize_specifier(raw),
        None => Cow::Borrowed(raw),
    }
}

/// All candidate names for a callee value, most-qualified first, in
/// deterministic def-chain order. Iterative workstack with cycle guard.
pub fn callee_name_candidates(module: &Module, callee: ValueId) -> Vec<String> {
    callee_name_candidates_with_rules(module, callee, None)
}

/// Variant of [`callee_name_candidates`] applying optional [`PlatformNameRules`].
pub fn callee_name_candidates_with_rules(
    module: &Module,
    callee: ValueId,
    name_rules: Option<&dyn PlatformNameRules>,
) -> Vec<String> {
    let links = ModuleLinkTable::build(module);
    let caller = owner_func_of_value(module, &links, callee).unwrap_or(FuncId::new(0));
    callee_name_candidates_with_links_and_rules(module, &links, name_rules, caller, callee)
}

/// All candidate names for `callee` inside `caller`, resolving cross-module
/// ES `import`/`export` bindings with standard ECMAScript naming rules.
pub fn callee_name_candidates_with_links(
    module: &Module,
    links: &ModuleLinkTable,
    caller: FuncId,
    callee: ValueId,
) -> Vec<String> {
    callee_name_candidates_indexed_with_rules(module, links, None, None, caller, callee)
}

/// Variant of [`callee_name_candidates_with_links`] applying optional [`PlatformNameRules`].
pub fn callee_name_candidates_with_links_and_rules(
    module: &Module,
    links: &ModuleLinkTable,
    name_rules: Option<&dyn PlatformNameRules>,
    caller: FuncId,
    callee: ValueId,
) -> Vec<String> {
    callee_name_candidates_indexed_with_rules(module, links, None, name_rules, caller, callee)
}

/// Indexed variant of [`callee_name_candidates_with_links`] reusing a prebuilt
/// [`ClassPropStores`] table across call sites.
#[cfg(test)]
pub(crate) fn callee_name_candidates_indexed(
    module: &Module,
    links: &ModuleLinkTable,
    prop_stores: Option<&ClassPropStores>,
    caller: FuncId,
    callee: ValueId,
) -> Vec<String> {
    callee_name_candidates_indexed_with_rules(module, links, prop_stores, None, caller, callee)
}

/// Indexed variant of [`callee_name_candidates_with_links_and_rules`] reusing a
/// prebuilt [`ClassPropStores`] table and optional [`PlatformNameRules`].
pub fn callee_name_candidates_indexed_with_rules(
    module: &Module,
    links: &ModuleLinkTable,
    prop_stores: Option<&ClassPropStores>,
    name_rules: Option<&dyn PlatformNameRules>,
    caller: FuncId,
    callee: ValueId,
) -> Vec<String> {
    resolve_iterative(module, Some(links), prop_stores, name_rules, caller, callee)
}

/// Fast `O(1)` pre-check returning `Some(sym)` when every candidate name
/// produced by [`callee_name_candidates_indexed_with_rules`] (and [`call_method_leaf`])
/// for `callee` inside `caller` is guaranteed to end with `sym`'s final
/// `.`-segment. Returns `None` when full resolution is required.
#[cfg(test)]
pub(crate) fn quick_callee_leaf_sym(
    module: &Module,
    links: &ModuleLinkTable,
    prop_stores: &ClassPropStores,
    caller: FuncId,
    callee: ValueId,
) -> Option<Sym> {
    quick_callee_leaf_sym_with_rules(module, links, prop_stores, None, caller, callee)
}

/// Variant of `quick_callee_leaf_sym` consulting optional [`PlatformNameRules`].
pub fn quick_callee_leaf_sym_with_rules(
    module: &Module,
    links: &ModuleLinkTable,
    prop_stores: &ClassPropStores,
    name_rules: Option<&dyn PlatformNameRules>,
    caller: FuncId,
    mut callee: ValueId,
) -> Option<Sym> {
    let mut seen = [ValueId::new(u32::MAX); 8];
    for step in 0..8 {
        let val = module.value(callee)?;
        match val.def {
            ValueDef::Const(c) => {
                let Const::MethodRef { func: body, .. } = module.consts.get(c)? else {
                    return None;
                };
                return Some(module.func(*body)?.name);
            }
            ValueDef::Inst(iid) => match &module.inst(iid)?.op {
                Op::Mov { src } => {
                    if seen[..step].contains(&callee) {
                        return None;
                    }
                    seen[step] = callee;
                    callee = *src;
                }
                Op::DefineFunc { body, .. } => {
                    return Some(module.func(*body)?.name);
                }
                Op::LoadConst(c) => {
                    let Const::MethodRef { func: body, .. } = module.consts.get(*c)? else {
                        return None;
                    };
                    return Some(module.func(*body)?.name);
                }
                Op::TryGetGlobal { name, .. } => {
                    if module.sym.resolve(*name).is_some_and(|g| {
                        name_rules.is_some_and(|r| r.global_alias_cow(g).is_some())
                    }) {
                        return None;
                    }
                    return Some(*name);
                }
                Op::LoadProp { object, name } => {
                    let leaf = module.sym.resolve(*name)?;
                    if let Some(r) = name_rules {
                        if r.may_alias_class_prop_leaf(leaf) {
                            return None;
                        }
                        let peeled_obj = peel_movs_fast(module, *object);
                        if matches!(
                            module.value(peeled_obj).and_then(|v| match v.def {
                                ValueDef::Inst(gi) => module.inst(gi).map(|i| &i.op),
                                _ => None,
                            }),
                            Some(Op::LoadGlobalObject)
                        ) && r.global_alias_cow(leaf).is_some()
                        {
                            return None;
                        }
                    }
                    if may_be_module_namespace_object(module, links, prop_stores, caller, *object) {
                        return None;
                    }
                    let cid = links
                        .func_class(caller)
                        .or_else(|| module.func(caller).map(|f| f.class_id))?;
                    if !prop_stores.get(cid, *name).is_empty() {
                        return None;
                    }
                    return Some(*name);
                }
                _ => return None,
            },
            ValueDef::Param(_) | ValueDef::ExceptionParam(_) => return None,
        }
    }
    None
}

enum ResolveStep {
    Enter {
        func: FuncId,
        value: ValueId,
    },
    Leave {
        func: FuncId,
        value: ValueId,
    },
    StartObjectPrefix {
        func: FuncId,
        object: ValueId,
        name: Sym,
    },
    FinishObjectPrefix {
        func: FuncId,
        object: ValueId,
        name: Sym,
    },
    StartSdkStore {
        func: FuncId,
        value: ValueId,
    },
    FinishSdkStore,
    FinishCall {
        kind: CallKind,
    },
}

/// Iterative def-chain name resolver (zero call-stack recursion), separating
/// active-path cycle detection (`visiting`) from shared DAG memoization
/// (`ClassPropStores::callee_memo` / `local_memo`) so diamond `Phi`/`LoadProp`
/// sharing runs in `O(1)` amortized across call sites while bounding cyclic
/// cross-module graphs via [`MAX_RESOLVE_STEPS`].
fn resolve_iterative(
    module: &Module,
    links: Option<&ModuleLinkTable>,
    prop_stores: Option<&ClassPropStores>,
    name_rules: Option<&dyn PlatformNameRules>,
    root_func: FuncId,
    root_value: ValueId,
) -> Vec<String> {
    let share_memo = links.is_some();
    if share_memo && let Some(ps) = prop_stores {
        ps.sync_rules_memo(rules_cache_id(name_rules));
        if let Some(cached) = ps.callee_memo.borrow().get(&(root_func, root_value)) {
            return if cached.is_empty() {
                Vec::new()
            } else {
                cached.to_vec()
            };
        }
    }

    let mut visiting: HashSet<(FuncId, ValueId)> = HashSet::new();
    let mut local_memo: CalleeMemoMap = HashMap::new();
    let mut bufs: Vec<Vec<String>> = vec![Vec::new()];
    let mut had_cycle: Vec<bool> = vec![false];
    let mut steps = 0usize;
    let mut stack: Vec<ResolveStep> = vec![ResolveStep::Enter {
        func: root_func,
        value: root_value,
    }];

    while let Some(step) = stack.pop() {
        steps += 1;
        match step {
            ResolveStep::Enter { func, value } => {
                if share_memo
                    && let Some(ps) = prop_stores
                    && let Some(cached) = ps.callee_memo.borrow().get(&(func, value)).cloned()
                {
                    if let Some(out) = bufs.last_mut() {
                        for cand in cached.iter() {
                            push_unique(out, cand.clone());
                        }
                    }
                    continue;
                }
                if (!share_memo || prop_stores.is_none())
                    && let Some(cached) = local_memo.get(&(func, value))
                {
                    if let Some(out) = bufs.last_mut() {
                        for cand in cached.iter() {
                            push_unique(out, cand.clone());
                        }
                    }
                    continue;
                }
                if steps > MAX_RESOLVE_STEPS || !visiting.insert((func, value)) {
                    if let Some(hc) = had_cycle.last_mut() {
                        *hc = true;
                    }
                    continue;
                }
                bufs.push(Vec::new());
                had_cycle.push(false);
                stack.push(ResolveStep::Leave { func, value });

                let Some(v) = module.value(value) else {
                    continue;
                };
                let ValueDef::Inst(iid) = v.def else {
                    if let ValueDef::Const(c) = v.def
                        && let Some(Const::MethodRef { func: f, .. }) = module.consts.get(c)
                        && let Some(fd) = module.func(*f)
                        && let Some(s) = module.sym.resolve(fd.name)
                        && let Some(out) = bufs.last_mut()
                    {
                        push_unique(out, s.to_owned());
                    }
                    continue;
                };
                match module.inst(iid).map(|i| &i.op) {
                    Some(Op::Mov { src })
                    | Some(Op::Await { value: src })
                    | Some(Op::AwaitUncaught { value: src, .. }) => {
                        stack.push(ResolveStep::Enter { func, value: *src });
                    }
                    Some(Op::ResumeGenerator { genobj }) => {
                        // Pair async-machine `AwaitUncaught` / `SuspendGenerator` ->
                        // `ResumeGenerator` across predecessor blocks so awaited
                        // factory calls preserve receiver provenance across multi-block `await`s.
                        let owner = links.and_then(|l| l.inst_func(module, iid)).unwrap_or(func);
                        let awaited_vals = erek_analysis::control::awaited_values_for_resume(
                            module, owner, iid, *genobj,
                        );
                        for val in awaited_vals.into_iter().rev() {
                            stack.push(ResolveStep::Enter {
                                func: owner,
                                value: val,
                            });
                        }
                    }
                    Some(Op::Phi { entries }) => {
                        for (_, incoming) in entries.iter().rev() {
                            stack.push(ResolveStep::Enter {
                                func,
                                value: *incoming,
                            });
                        }
                    }
                    Some(Op::TryGetGlobal { name, .. }) => {
                        if let Some(s) = module.sym.resolve(*name)
                            && let Some(out) = bufs.last_mut()
                        {
                            if let Some(alias) = name_rules.and_then(|r| r.global_alias_cow(s)) {
                                push_unique(out, alias.into_owned());
                            } else {
                                push_unique(out, s.to_owned());
                            }
                        }
                    }
                    Some(Op::LoadModuleVar { index, kind }) => {
                        if let Some(links) = links
                            && let Some(cid) = links.func_class(func)
                        {
                            if kind.is_local() {
                                if links.has_multi_record_esm() {
                                    let stored = links.stored_values(ModuleSlotRef {
                                        class_id: cid,
                                        slot: *index,
                                    });
                                    for &(def_fn, def_val) in stored.iter().rev() {
                                        stack.push(ResolveStep::Enter {
                                            func: def_fn,
                                            value: def_val,
                                        });
                                    }
                                }
                            } else if let Some(target) = links.external_load(cid, *index) {
                                if let Some(out) = bufs.last_mut() {
                                    for &(spec_sym, imp_sym) in &target.external_imports {
                                        let raw_spec = module.sym.resolve(spec_sym).unwrap_or("");
                                        let imp = module.sym.resolve(imp_sym).unwrap_or("");
                                        emit_external_import_names(raw_spec, imp, name_rules, out);
                                    }
                                }
                                let mut pending = Vec::new();
                                for &slot_ref in &target.slots {
                                    for &(def_fn, def_val) in links.stored_values(slot_ref) {
                                        pending.push((def_fn, def_val));
                                    }
                                }
                                for (def_fn, def_val) in pending.into_iter().rev() {
                                    stack.push(ResolveStep::Enter {
                                        func: def_fn,
                                        value: def_val,
                                    });
                                }
                            }
                        }
                    }
                    Some(Op::GetModuleNamespace { index }) => {
                        if let Some(links) = links
                            && let Some(cid) = links.func_class(func)
                            && let Some(ext_sym) = links.namespace_external(cid, *index)
                            && let Some(out) = bufs.last_mut()
                        {
                            let raw_spec = module.sym.resolve(ext_sym).unwrap_or("");
                            let norm = normalize_specifier_with_rules(raw_spec, name_rules);
                            push_unique(out, norm.into_owned());
                        }
                    }
                    Some(Op::RequireModule { specifier }) => {
                        let (spec_sym, _) =
                            resolve_require_module_record(module, *specifier, name_rules);
                        if let Some(sym) = spec_sym
                            && let Some(out) = bufs.last_mut()
                        {
                            let raw_spec = module.sym.resolve(sym).unwrap_or("");
                            let norm = normalize_specifier_with_rules(raw_spec, name_rules);
                            push_unique(out, norm.into_owned());
                        }
                    }
                    Some(Op::LoadProp { object, name }) => {
                        if let Some(leaf) = module.sym.resolve(*name) {
                            if let Some(prefix) =
                                name_rules.and_then(|r| r.intrinsic_method_prefix(leaf))
                                && let Some(out) = bufs.last_mut()
                            {
                                push_unique(out, format!("{prefix}.{leaf}"));
                            }
                            stack.push(ResolveStep::StartObjectPrefix {
                                func,
                                object: *object,
                                name: *name,
                            });
                            if let Some(links) = links {
                                let ns_classes = resolve_namespace_classes_cached(
                                    module,
                                    links,
                                    prop_stores,
                                    func,
                                    *object,
                                );
                                let mut ns_defs = Vec::new();
                                for &ns_cid in ns_classes.iter() {
                                    if let Some(slots) =
                                        links.namespace_exports(ns_cid).and_then(|m| m.get(name))
                                    {
                                        for &sr in slots {
                                            for &(def_fn, def_val) in links.stored_values(sr) {
                                                ns_defs.push((def_fn, def_val));
                                            }
                                        }
                                    }
                                    if let Some(out) = bufs.last_mut() {
                                        emit_namespace_external_reexports(
                                            module, links, name_rules, ns_cid, *name, leaf, out,
                                        );
                                    }
                                }
                                for (def_fn, def_val) in ns_defs.into_iter().rev() {
                                    stack.push(ResolveStep::Enter {
                                        func: def_fn,
                                        value: def_val,
                                    });
                                }
                            }
                        }
                    }
                    Some(Op::Call { callee, kind, .. }) => {
                        if steps > MAX_RESOLVE_STEPS {
                            if let Some(hc) = had_cycle.last_mut() {
                                *hc = true;
                            }
                        } else {
                            bufs.push(Vec::new());
                            had_cycle.push(false);
                            stack.push(ResolveStep::FinishCall { kind: *kind });
                            stack.push(ResolveStep::Enter {
                                func,
                                value: *callee,
                            });
                        }
                    }
                    Some(Op::LoadConst(c)) => {
                        if let Some(Const::MethodRef { func: f, .. }) = module.consts.get(*c)
                            && let Some(fd) = module.func(*f)
                            && let Some(s) = module.sym.resolve(fd.name)
                            && let Some(out) = bufs.last_mut()
                        {
                            push_unique(out, s.to_owned());
                        }
                    }
                    Some(Op::DefineFunc { body, .. }) => {
                        if let Some(fd) = module.func(*body)
                            && let Some(s) = module.sym.resolve(fd.name)
                            && let Some(out) = bufs.last_mut()
                        {
                            push_unique(out, s.to_owned());
                        }
                    }
                    Some(Op::AllocClosure { func: inner })
                    | Some(Op::CreateGenerator { func: inner })
                    | Some(Op::CreateAsyncGenerator { func: inner })
                    | Some(Op::DefineMethod { func: inner, .. }) => {
                        stack.push(ResolveStep::Enter {
                            func,
                            value: *inner,
                        });
                    }
                    _ => {}
                }
            }
            ResolveStep::Leave { func, value } => {
                visiting.remove(&(func, value));
                let node_cands = bufs.pop().unwrap_or_default();
                let node_cycled = had_cycle.pop().unwrap_or(false);
                if let Some(parent_hc) = had_cycle.last_mut()
                    && node_cycled
                {
                    *parent_hc = true;
                }
                if !node_cycled {
                    if share_memo && let Some(ps) = prop_stores {
                        let rc = if node_cands.is_empty() {
                            Rc::clone(&ps.empty_strings)
                        } else {
                            Rc::<[String]>::from(node_cands.as_slice())
                        };
                        ps.callee_memo.borrow_mut().insert((func, value), rc);
                    } else {
                        let rc = Rc::<[String]>::from(node_cands.as_slice());
                        local_memo.insert((func, value), rc);
                    }
                }
                if let Some(out) = bufs.last_mut() {
                    for cand in node_cands {
                        push_unique(out, cand);
                    }
                }
            }
            ResolveStep::StartObjectPrefix { func, object, name } => {
                if steps > MAX_RESOLVE_STEPS {
                    if let Some(hc) = had_cycle.last_mut() {
                        *hc = true;
                    }
                    continue;
                }
                bufs.push(Vec::new());
                had_cycle.push(false);
                stack.push(ResolveStep::FinishObjectPrefix { func, object, name });
                stack.push(ResolveStep::Enter {
                    func,
                    value: object,
                });
            }
            ResolveStep::FinishObjectPrefix { func, object, name } => {
                let prefix = bufs.pop().unwrap_or_default();
                let sub_cycled = had_cycle.pop().unwrap_or(false);
                if let Some(parent_hc) = had_cycle.last_mut()
                    && sub_cycled
                {
                    *parent_hc = true;
                }
                let Some(leaf) = module.sym.resolve(name) else {
                    continue;
                };
                if prefix.is_empty() {
                    let peeled_obj = peel_movs_fast(module, object);
                    let is_glob_obj = matches!(
                        module.value(peeled_obj).and_then(|v| match v.def {
                            ValueDef::Inst(gi) => module.inst(gi).map(|i| &i.op),
                            _ => None,
                        }),
                        Some(Op::LoadGlobalObject)
                    );
                    if is_glob_obj {
                        if let Some(out) = bufs.last_mut() {
                            if let Some(alias) = name_rules.and_then(|r| r.global_alias_cow(leaf)) {
                                push_unique(out, alias.into_owned());
                            } else {
                                push_unique(out, leaf.to_owned());
                            }
                        }
                    } else if let Some(alias) =
                        name_rules.and_then(|r| r.this_prop_receiver_alias(leaf))
                        && is_this_or_lex_receiver(module, object)
                    {
                        if let Some(out) = bufs.last_mut() {
                            push_unique(out, alias.to_owned());
                        }
                    } else if name_rules.is_some()
                        && let Some(cid) = links
                            .and_then(|l| l.func_class(func))
                            .or_else(|| module.func(func).map(|f| f.class_id))
                    {
                        let stores: Vec<(FuncId, ValueId)> = match prop_stores {
                            Some(ps) => ps.get(cid, name).to_vec(),
                            None => scan_class_prop_stores(module, cid, name),
                        };
                        for (mfid, val) in stores.into_iter().rev() {
                            stack.push(ResolveStep::StartSdkStore {
                                func: mfid,
                                value: val,
                            });
                        }
                    }
                } else if let Some(out) = bufs.last_mut() {
                    for base in &prefix {
                        if let Some(canon) =
                            name_rules.and_then(|r| r.canonical_import_alias(base, leaf))
                        {
                            push_unique(out, canon.to_owned());
                        }
                        push_unique(out, format!("{base}.{leaf}"));
                    }
                }
            }
            ResolveStep::StartSdkStore { func, value } => {
                if steps > MAX_RESOLVE_STEPS {
                    if let Some(hc) = had_cycle.last_mut() {
                        *hc = true;
                    }
                    continue;
                }
                bufs.push(Vec::new());
                had_cycle.push(false);
                stack.push(ResolveStep::FinishSdkStore);
                stack.push(ResolveStep::Enter { func, value });
            }
            ResolveStep::FinishSdkStore => {
                let sub = bufs.pop().unwrap_or_default();
                let sub_cycled = had_cycle.pop().unwrap_or(false);
                if let Some(parent_hc) = had_cycle.last_mut()
                    && sub_cycled
                {
                    *parent_hc = true;
                }
                if let Some(out) = bufs.last_mut() {
                    for cand in sub {
                        if name_rules.is_some_and(|r| r.is_sdk_receiver_candidate(&cand)) {
                            push_unique(out, cand);
                        }
                    }
                }
            }
            ResolveStep::FinishCall { kind } => {
                let callee_names = bufs.pop().unwrap_or_default();
                let sub_cycled = had_cycle.pop().unwrap_or(false);
                if let Some(parent_hc) = had_cycle.last_mut()
                    && sub_cycled
                {
                    *parent_hc = true;
                }
                if let Some(out) = bufs.last_mut() {
                    if matches!(kind, CallKind::New | CallKind::NewSpread) {
                        for cn in callee_names {
                            if name_rules.is_some_and(|r| r.is_sdk_receiver_candidate(&cn)) {
                                push_unique(out, cn);
                            }
                        }
                    } else {
                        for cn in &callee_names {
                            if let Some(ret_ty) = name_rules.and_then(|r| r.factory_return_type(cn))
                            {
                                push_unique(out, ret_ty.to_owned());
                            }
                        }
                    }
                }
            }
        }
    }

    bufs.pop().unwrap_or_default()
}

fn owner_func_of_value(module: &Module, links: &ModuleLinkTable, val: ValueId) -> Option<FuncId> {
    match module.value(val)?.def {
        ValueDef::Inst(iid) => links.inst_func(module, iid),
        ValueDef::ExceptionParam(b) => module
            .block(b)
            .and_then(|bb| bb.insts.first())
            .and_then(|&iid| links.inst_func(module, iid))
            .or_else(|| {
                module
                    .functions
                    .iter()
                    .position(|f| f.blocks.contains(&b))
                    .map(|i| FuncId::new(i as u32))
            }),
        ValueDef::Param(_) | ValueDef::Const(_) => module
            .functions
            .iter()
            .position(|f| f.params.contains(&val))
            .map(|i| FuncId::new(i as u32)),
    }
}

fn scan_class_prop_stores(module: &Module, cid: ClassId, prop_name: Sym) -> Vec<(FuncId, ValueId)> {
    let mut stores = Vec::new();
    let Some(cls) = module.classes.get(cid.index()) else {
        return stores;
    };
    for &mfid in &cls.methods {
        let Some(fd) = module.func(mfid) else {
            continue;
        };
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                if let Op::StoreProp { name, value, .. } | Op::StoreOwnPropName { name, value, .. } =
                    &inst.op
                    && *name == prop_name
                {
                    stores.push((mfid, *value));
                }
            }
        }
    }
    stores
}

fn may_be_module_namespace_object(
    module: &Module,
    links: &ModuleLinkTable,
    prop_stores: &ClassPropStores,
    caller: FuncId,
    v: ValueId,
) -> bool {
    let v = erek_analysis::dataflow::heap::peel_movs(module, v);
    let Some(ValueDef::Inst(iid)) = module.value(v).map(|val| val.def) else {
        return false;
    };
    let Some(op) = module.inst(iid).map(|i| &i.op) else {
        return false;
    };
    match op {
        Op::GetModuleNamespace { index } => links
            .func_class(caller)
            .and_then(|cid| links.namespace_target(cid, *index))
            .is_some(),
        Op::RequireModule { specifier } => resolve_require_module_record(module, *specifier, None)
            .1
            .is_some(),
        Op::LoadModuleVar { index, kind } => {
            if !links.has_multi_record_esm() {
                return false;
            }
            let Some(cid) = links.func_class(caller) else {
                return false;
            };
            if !kind.is_local() {
                let Some(t) = links.external_load(cid, *index) else {
                    return false;
                };
                if t.namespace_classes.is_empty() && t.slots.is_empty() {
                    return false;
                }
            }
            let (classes, hit_cap) =
                resolve_namespace_classes_inner(module, links, Some(prop_stores), caller, v);
            !classes.is_empty() || hit_cap
        }
        Op::LoadProp { .. } | Op::Phi { .. } => {
            if !links.has_multi_record_esm() {
                return false;
            }
            let (classes, hit_cap) =
                resolve_namespace_classes_inner(module, links, Some(prop_stores), caller, v);
            !classes.is_empty() || hit_cap
        }
        _ => false,
    }
}

enum NsEvalStep {
    Enter { func: FuncId, value: ValueId },
    Leave { func: FuncId, value: ValueId },
    FinishSubProp { name: Sym },
}

/// Resolve all internal record [`ClassId`]s whose ES module namespace `value`
/// (in `func`) may denote via `GetModuleNamespace`, `export * as ns` external
/// imports (`ExternalSlotTarget::namespace_classes`), local module-slot copies,
/// or chained sub-namespace `LoadProp` reads (`ModuleLinkTable::namespace_submodules`),
/// sharing [`ClassPropStores::ns_memo`] across call sites (`#78`, `#84`).
pub(crate) fn resolve_namespace_classes_cached(
    module: &Module,
    links: &ModuleLinkTable,
    prop_stores: Option<&ClassPropStores>,
    root_func: FuncId,
    root_value: ValueId,
) -> NsClasses {
    resolve_namespace_classes_inner(module, links, prop_stores, root_func, root_value).0
}

fn resolve_namespace_classes_inner(
    module: &Module,
    links: &ModuleLinkTable,
    prop_stores: Option<&ClassPropStores>,
    root_func: FuncId,
    root_value: ValueId,
) -> (NsClasses, bool) {
    let peeled = peel_movs_fast(module, root_value);
    if let Some(ps) = prop_stores
        && let Some(cached) = ps.ns_memo.borrow().get(&(root_func, peeled)).cloned()
    {
        return if cached.is_empty() {
            (NsClasses::Empty, false)
        } else {
            (NsClasses::Shared(cached), false)
        };
    }
    let Some(ValueDef::Inst(root_iid)) = module.value(peeled).map(|v| v.def) else {
        return (NsClasses::Empty, false);
    };
    let Some(root_op) = module.inst(root_iid).map(|i| &i.op) else {
        return (NsClasses::Empty, false);
    };
    if !matches!(
        root_op,
        Op::GetModuleNamespace { .. }
            | Op::RequireModule { .. }
            | Op::LoadModuleVar { .. }
            | Op::LoadProp { .. }
            | Op::Phi { .. }
    ) {
        return (NsClasses::Empty, false);
    }

    let mut visiting: HashSet<(FuncId, ValueId)> = HashSet::new();
    let mut local_memo: NsMemoMap = HashMap::new();
    let mut frames: Vec<Vec<ClassId>> = vec![Vec::new()];
    let mut had_cycle: Vec<bool> = vec![false];
    let mut steps = 0usize;
    let mut hit_step_cap = false;
    let mut stack: Vec<NsEvalStep> = vec![NsEvalStep::Enter {
        func: root_func,
        value: peeled,
    }];

    let push_cid = |out: &mut Vec<ClassId>, cid: ClassId| {
        if !out.contains(&cid) {
            out.push(cid);
        }
    };

    while let Some(step) = stack.pop() {
        steps += 1;
        match step {
            NsEvalStep::Enter { func, value } => {
                if let Some(ps) = prop_stores
                    && let Some(cached) = ps.ns_memo.borrow().get(&(func, value)).cloned()
                {
                    if let Some(out) = frames.last_mut() {
                        for &cid in cached.iter() {
                            push_cid(out, cid);
                        }
                    }
                    continue;
                }
                if prop_stores.is_none()
                    && let Some(cached) = local_memo.get(&(func, value))
                {
                    if let Some(out) = frames.last_mut() {
                        for &cid in cached.iter() {
                            push_cid(out, cid);
                        }
                    }
                    continue;
                }
                let Some(ValueDef::Inst(iid)) = module.value(value).map(|v| v.def) else {
                    continue;
                };
                let Some(op) = module.inst(iid).map(|i| &i.op) else {
                    continue;
                };
                if !matches!(
                    op,
                    Op::Mov { .. }
                        | Op::Phi { .. }
                        | Op::GetModuleNamespace { .. }
                        | Op::RequireModule { .. }
                        | Op::LoadModuleVar { .. }
                        | Op::LoadProp { .. }
                ) {
                    continue;
                }
                if steps > MAX_RESOLVE_STEPS {
                    hit_step_cap = true;
                    if let Some(hc) = had_cycle.last_mut() {
                        *hc = true;
                    }
                    continue;
                }
                if !visiting.insert((func, value)) {
                    if let Some(hc) = had_cycle.last_mut() {
                        *hc = true;
                    }
                    continue;
                }
                frames.push(Vec::new());
                had_cycle.push(false);
                stack.push(NsEvalStep::Leave { func, value });

                match op {
                    Op::Mov { src } => stack.push(NsEvalStep::Enter { func, value: *src }),
                    Op::Phi { entries } => {
                        for (_, incoming) in entries.iter().rev() {
                            stack.push(NsEvalStep::Enter {
                                func,
                                value: *incoming,
                            });
                        }
                    }
                    Op::GetModuleNamespace { index } => {
                        if let Some(cid) = links.func_class(func)
                            && let Some(target_cid) = links.namespace_target(cid, *index)
                            && let Some(out) = frames.last_mut()
                        {
                            push_cid(out, target_cid);
                        }
                    }
                    Op::RequireModule { specifier } => {
                        if let (_, Some(target_cid)) =
                            resolve_require_module_record(module, *specifier, None)
                            && let Some(out) = frames.last_mut()
                        {
                            push_cid(out, target_cid);
                        }
                    }
                    Op::LoadModuleVar { index, kind } => {
                        let Some(cid) = links.func_class(func) else {
                            continue;
                        };
                        if kind.is_local() {
                            let stored = links.stored_values(ModuleSlotRef {
                                class_id: cid,
                                slot: *index,
                            });
                            for &(def_fn, def_val) in stored.iter().rev() {
                                stack.push(NsEvalStep::Enter {
                                    func: def_fn,
                                    value: def_val,
                                });
                            }
                        } else if let Some(target) = links.external_load(cid, *index) {
                            if let Some(out) = frames.last_mut() {
                                for &ns_cid in &target.namespace_classes {
                                    push_cid(out, ns_cid);
                                }
                            }
                            let mut defs = Vec::new();
                            for &sr in &target.slots {
                                for &(def_fn, def_val) in links.stored_values(sr) {
                                    defs.push((def_fn, def_val));
                                }
                            }
                            for (def_fn, def_val) in defs.into_iter().rev() {
                                stack.push(NsEvalStep::Enter {
                                    func: def_fn,
                                    value: def_val,
                                });
                            }
                        }
                    }
                    Op::LoadProp { object, name } => {
                        if steps > MAX_RESOLVE_STEPS {
                            hit_step_cap = true;
                            if let Some(hc) = had_cycle.last_mut() {
                                *hc = true;
                            }
                        } else {
                            frames.push(Vec::new());
                            had_cycle.push(false);
                            stack.push(NsEvalStep::FinishSubProp { name: *name });
                            stack.push(NsEvalStep::Enter {
                                func,
                                value: *object,
                            });
                        }
                    }
                    _ => {}
                }
            }
            NsEvalStep::FinishSubProp { name } => {
                let parent_ns = frames.pop().unwrap_or_default();
                let sub_cycled = had_cycle.pop().unwrap_or(false);
                if let Some(parent_hc) = had_cycle.last_mut()
                    && sub_cycled
                {
                    *parent_hc = true;
                }
                let mut defs = Vec::new();
                for p_cid in parent_ns {
                    if let Some(sub_cids) =
                        links.namespace_submodules(p_cid).and_then(|m| m.get(&name))
                        && let Some(out) = frames.last_mut()
                    {
                        for &scid in sub_cids {
                            push_cid(out, scid);
                        }
                    }
                    if let Some(slots) = links.namespace_exports(p_cid).and_then(|m| m.get(&name)) {
                        for &sr in slots {
                            for &(def_fn, def_val) in links.stored_values(sr) {
                                defs.push((def_fn, def_val));
                            }
                        }
                    }
                }
                for (def_fn, def_val) in defs.into_iter().rev() {
                    stack.push(NsEvalStep::Enter {
                        func: def_fn,
                        value: def_val,
                    });
                }
            }
            NsEvalStep::Leave { func, value } => {
                visiting.remove(&(func, value));
                let node_cids = frames.pop().unwrap_or_default();
                let node_cycled = had_cycle.pop().unwrap_or(false);
                if let Some(parent_hc) = had_cycle.last_mut()
                    && node_cycled
                {
                    *parent_hc = true;
                }
                let exact = !hit_step_cap
                    && (!node_cycled || (visiting.is_empty() && node_cids.is_empty()));
                if exact {
                    if let Some(ps) = prop_stores {
                        let rc = if node_cids.is_empty() {
                            Rc::clone(&ps.empty_classes)
                        } else {
                            Rc::<[ClassId]>::from(node_cids.as_slice())
                        };
                        ps.ns_memo.borrow_mut().insert((func, value), rc);
                    } else {
                        let rc = Rc::<[ClassId]>::from(node_cids.as_slice());
                        local_memo.insert((func, value), rc);
                    }
                }
                if let Some(out) = frames.last_mut() {
                    for cid in node_cids {
                        push_cid(out, cid);
                    }
                }
            }
        }
    }

    let root_out = frames.pop().unwrap_or_default();
    if root_out.is_empty() {
        (NsClasses::Empty, hit_step_cap)
    } else {
        (NsClasses::Owned(root_out), hit_step_cap)
    }
}

fn resolve_require_module_record(
    module: &Module,
    specifier: ValueId,
    name_rules: Option<&dyn PlatformNameRules>,
) -> (Option<Sym>, Option<ClassId>) {
    let pv = peel_movs_fast(module, specifier);
    let const_id = match module.value(pv).map(|v| v.def) {
        Some(ValueDef::Const(c)) => Some(c),
        Some(ValueDef::Inst(ci)) => match module.inst(ci).map(|i| &i.op) {
            Some(Op::LoadConst(c)) => Some(*c),
            _ => None,
        },
        _ => None,
    };
    let Some(cid) = const_id else {
        return (None, None);
    };
    let find_metro = |mid: u32| -> (Option<Sym>, Option<ClassId>) {
        let rec = module.module_records.iter().find(|r| {
            matches!(
                &r.kind,
                erek_ir::ModuleRecordKind::Metro { module_id }
                | erek_ir::ModuleRecordKind::Cjs {
                    module_id: Some(module_id),
                } if *module_id == mid
            )
        });
        (rec.map(|r| r.name), rec.and_then(|r| r.owner_class))
    };
    match module.consts.get(cid) {
        Some(Const::String(sym)) => {
            let raw = module.sym.resolve(*sym).unwrap_or("");
            let norm = normalize_specifier_with_rules(raw, name_rules);
            let owner = module.module_records.iter().find_map(|rec| {
                let rn = module.sym.resolve(rec.name)?;
                (rn == raw || normalize_specifier_with_rules(rn, name_rules) == norm)
                    .then_some(rec.owner_class)
                    .flatten()
            });
            (Some(*sym), owner)
        }
        Some(Const::Int8(n)) => find_metro(u32::from(*n)),
        Some(Const::Int32(n)) => find_metro(*n),
        Some(Const::Int64(n)) if *n >= 0 && *n <= i64::from(u32::MAX) => find_metro(*n as u32),
        Some(Const::UInt64(n)) if *n <= u64::from(u32::MAX) => find_metro(*n as u32),
        Some(Const::Float32(bits)) => {
            let f = f64::from(f32::from_bits(*bits));
            if f.is_finite() && f >= 0.0 && f <= f64::from(u32::MAX) && f.fract() == 0.0 {
                find_metro(f as u32)
            } else {
                (None, None)
            }
        }
        Some(Const::Number(bits)) => {
            let f = f64::from_bits(*bits);
            if f.is_finite() && f >= 0.0 && f <= f64::from(u32::MAX) && f.fract() == 0.0 {
                find_metro(f as u32)
            } else {
                (None, None)
            }
        }
        _ => (None, None),
    }
}

/// Emit external SDK candidate names when an internal barrel namespace `ns_cid`
/// re-exports an external SDK binding (`export { ... } from '...'` or `export * from '...'`).
fn emit_namespace_external_reexports(
    module: &Module,
    links: &ModuleLinkTable,
    name_rules: Option<&dyn PlatformNameRules>,
    ns_cid: ClassId,
    prop_sym: Sym,
    prop_str: &str,
    out: &mut Vec<String>,
) {
    let is_ext_sdk = |raw_spec: &str| -> bool {
        (links.policy().is_external_sdk)(raw_spec)
            || name_rules.is_some_and(|r| {
                let norm = r.normalize_specifier(raw_spec);
                r.is_sdk_receiver_candidate(&norm)
            })
    };
    let mut visited = HashSet::new();
    let mut stack = vec![ns_cid];
    while let Some(cur_cid) = stack.pop() {
        if !visited.insert(cur_cid) {
            continue;
        }
        if module.classes.get(cur_cid.index()).is_none() {
            continue;
        }
        let Some(esm) = module.class_es_module(cur_cid) else {
            continue;
        };
        for exp in &esm.exports {
            match exp {
                ExportDecl::Indirect {
                    export_name,
                    import_name,
                    module_request,
                } if *export_name == prop_sym => {
                    let raw_spec = module.sym.resolve(*module_request).unwrap_or("");
                    if is_ext_sdk(raw_spec) {
                        let imp = module.sym.resolve(*import_name).unwrap_or("");
                        emit_external_import_names(raw_spec, imp, name_rules, out);
                    }
                }
                ExportDecl::Star { module_request } => {
                    let raw_spec = module.sym.resolve(*module_request).unwrap_or("");
                    if is_ext_sdk(raw_spec) {
                        emit_external_import_names(raw_spec, prop_str, name_rules, out);
                    }
                }
                _ => {}
            }
        }
    }
}

/// Allocation-free `Op::Mov` def-chain peeler using Floyd's tortoise-and-hare
/// cycle guard (`O(steps)`, zero heap allocation).
#[inline]
pub(crate) fn peel_movs_fast(module: &Module, v: ValueId) -> ValueId {
    let step_mov = |cur: ValueId| -> Option<ValueId> {
        let ValueDef::Inst(iid) = module.value(cur)?.def else {
            return None;
        };
        match &module.inst(iid)?.op {
            Op::Mov { src } => Some(*src),
            _ => None,
        }
    };
    let Some(mut cur) = step_mov(v) else {
        return v;
    };
    if cur == v {
        return v;
    }
    let mut slow = v;
    let mut advance_slow = false;
    while let Some(next) = step_mov(cur) {
        if next == cur || next == slow {
            return cur;
        }
        cur = next;
        if advance_slow && let Some(s_next) = step_mov(slow) {
            slow = s_next;
        }
        advance_slow = !advance_slow;
    }
    cur
}

fn is_this_or_lex_receiver(module: &Module, v: ValueId) -> bool {
    let v = peel_movs_fast(module, v);
    let Some(val) = module.value(v) else {
        return false;
    };
    match val.def {
        ValueDef::Param(_) => true,
        ValueDef::Inst(iid) => {
            matches!(module.inst(iid).map(|i| &i.op), Some(Op::GetLexVar { .. }))
        }
        _ => false,
    }
}

fn emit_external_import_names(
    raw_spec: &str,
    imp: &str,
    name_rules: Option<&dyn PlatformNameRules>,
    out: &mut Vec<String>,
) {
    if raw_spec.is_empty() {
        return;
    }
    let spec = normalize_specifier_with_rules(raw_spec, name_rules);
    if imp.is_empty() || imp == "default" || imp == "*" {
        push_unique(out, spec.into_owned());
    } else {
        if let Some(canon) = name_rules.and_then(|r| r.canonical_import_alias(&spec, imp)) {
            push_unique(out, canon.to_owned());
        }
        push_unique(out, format!("{spec}.{imp}"));
    }
}

fn push_unique(out: &mut Vec<String>, s: String) {
    if !s.is_empty() && !out.contains(&s) {
        out.push(s);
    }
}

/// The method leaf of a call whose callee came through a `LoadProp`
/// chain: `a.pop(...)` → `"pop"`. This is the key the prototype
/// resolution path (`crate::prototype`) qualifies with the
/// receiver's family — `TryGetGlobal("a").pop` + receiver family
/// `Array` ⇒ candidate `Array.prototype.pop`. Returns `None` when the
/// callee is not a property load (bare global calls, direct calls).
pub fn call_method_leaf(module: &Module, call: &erek_ir::Inst) -> Option<Sym> {
    let Op::Call { callee, .. } = &call.op else {
        return None;
    };
    leaf_through_movs(module, *callee)
}

fn leaf_through_movs(module: &Module, value: ValueId) -> Option<Sym> {
    let v = module.value(value)?;
    let ValueDef::Inst(iid) = v.def else {
        return None;
    };
    match module.inst(iid).map(|i| &i.op)? {
        Op::LoadProp { name, .. } => return Some(*name),
        Op::Mov { .. } | Op::Phi { .. } => {}
        _ => return None,
    }
    let mut visiting = HashSet::new();
    let mut stack = vec![value];
    while let Some(cur) = stack.pop() {
        if !visiting.insert(cur) {
            continue;
        }
        let Some(cv) = module.value(cur) else {
            continue;
        };
        let ValueDef::Inst(ciid) = cv.def else {
            continue;
        };
        let Some(op) = module.inst(ciid).map(|i| &i.op) else {
            continue;
        };
        match op {
            Op::Mov { src } => stack.push(*src),
            Op::Phi { entries } => {
                for (_, incoming) in entries.iter().rev() {
                    stack.push(*incoming);
                }
            }
            Op::LoadProp { name, .. } => return Some(*name),
            _ => {}
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use erek_ir::function::{Block, Edge, EdgeKind, FunctionData, Inst, Value};
    use erek_ir::module::{
        ClassData, ClassRole, EsModule, ExportDecl, FuncRole, FunctionKind, ImportDecl, Modifiers,
        ModuleRecord, ModuleRecordKind, ModuleRequest,
    };
    use erek_ir::op::ModuleVarKind;
    use erek_ir::ty::Ty;
    use erek_ir::{BlockId, EnvBase};

    fn emit_val(m: &mut Module, block: BlockId, op: Op) -> ValueId {
        let iid = erek_ir::InstId::new(m.insts.len() as u32);
        let vid = ValueId::new(m.values.len() as u32);
        m.insts.push(Inst {
            op,
            result: Some(vid),
            block,
            loc: None,
        });
        m.values.push(Value {
            def: ValueDef::Inst(iid),
            ty: Ty::Any,
        });
        m.blocks[block.index()].insts.push(iid);
        vid
    }

    fn emit_void(m: &mut Module, block: BlockId, op: Op) {
        let iid = erek_ir::InstId::new(m.insts.len() as u32);
        m.insts.push(Inst {
            op,
            result: None,
            block,
            loc: None,
        });
        m.blocks[block.index()].insts.push(iid);
    }

    #[derive(Debug)]
    struct TestNameRules;

    impl PlatformNameRules for TestNameRules {
        fn normalize_specifier<'a>(&self, raw: &'a str) -> Cow<'a, str> {
            if let Some(rest) = raw.strip_prefix("@ext:") {
                Cow::Owned(format!("@ext.{rest}"))
            } else {
                Cow::Borrowed(raw)
            }
        }

        fn canonical_import_alias(&self, norm_spec: &str, binding: &str) -> Option<&'static str> {
            match (norm_spec, binding) {
                ("@ext.netSuite", "http") => Some("@ext.net.http"),
                _ => None,
            }
        }

        fn factory_return_type(&self, callee_cand: &str) -> Option<&'static str> {
            match callee_cand {
                "@ext.net.http.createClient" => Some("@ext.net.http.HttpClient"),
                _ => None,
            }
        }

        fn global_alias(&self, global_name: &str) -> Option<&'static str> {
            (global_name == "__erek_host_ctx__").then_some("HostContext")
        }

        fn this_prop_receiver_alias(&self, prop_leaf: &str) -> Option<&'static str> {
            (prop_leaf == "hostCtx").then_some("HostContext")
        }

        fn intrinsic_method_prefix(&self, method_leaf: &str) -> Option<&'static str> {
            (method_leaf == "observeRender").then_some("BaseView")
        }

        fn is_sdk_receiver_candidate(&self, cand: &str) -> bool {
            cand.starts_with("@ext.") || cand == "HostContext"
        }

        fn may_alias_class_prop_leaf(&self, leaf: &str) -> bool {
            leaf == "hostCtx"
        }
    }

    #[test]
    fn quick_callee_leaf_and_shared_memos_handle_multi_record_esm_and_aliased_namespaces() {
        let mut m = Module::new();

        // Class 0 (`./lib`): exports `realSecretFn` as `aliasedFn`.
        let d0 = m.sym.intern("Lapp/entry/src/lib;");
        let n0 = m.sym.intern("app/entry/src/lib");
        let s_real = m.sym.intern("realSecretFn");
        let s_alias = m.sym.intern("aliasedFn");
        let mut c0 = ClassData::new(d0, n0);
        c0.role = ClassRole::ModuleRecord;
        m.classes.push(c0);
        m.add_module_record(ModuleRecord {
            name: n0,
            owner_class: Some(ClassId::new(0)),
            entry_func: None,
            kind: ModuleRecordKind::Esm(EsModule {
                imports: Vec::new(),
                exports: vec![ExportDecl::Local {
                    export_name: s_alias,
                    local_name: s_real,
                }],
                module_requests: Vec::new(),
            }),
        });

        // Class 1 (`./entry`): `import * as libNs from './lib'` AND `import { http } from '@ext:netSuite'`.
        let d1 = m.sym.intern("Lapp/entry/src/entry;");
        let n1 = m.sym.intern("app/entry/src/entry");
        let s_req_lib = m.sym.intern("./lib");
        let s_req_http = m.sym.intern("@ext:netSuite");
        let s_http_local = m.sym.intern("http");
        let mut c1 = ClassData::new(d1, n1);
        c1.role = ClassRole::ModuleRecord;
        m.classes.push(c1);
        m.add_module_record(ModuleRecord {
            name: n1,
            owner_class: Some(ClassId::new(1)),
            entry_func: None,
            kind: ModuleRecordKind::Esm(EsModule {
                imports: vec![ImportDecl::Regular {
                    local_name: s_http_local,
                    import_name: s_http_local,
                    module_request: s_req_http,
                }],
                exports: Vec::new(),
                module_requests: vec![
                    ModuleRequest {
                        specifier: s_req_lib,
                        lazy: false,
                    },
                    ModuleRequest {
                        specifier: s_req_http,
                        lazy: false,
                    },
                ],
            }),
        });

        let b_real = erek_ir::BlockId::new(m.blocks.len() as u32);
        m.blocks.push(Block::default());
        let f_real = FuncId::new(m.functions.len() as u32);
        let mut fd_real = FunctionData::new(ClassId::new(0), s_real, FunctionKind::Function);
        fd_real.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
        fd_real.blocks.push(b_real);
        m.functions.push(fd_real);
        m.classes[0].methods.push(f_real);
        emit_void(&mut m, b_real, Op::Return { value: None });

        let s_main = m.sym.intern("func_main_0");
        let b_m0 = erek_ir::BlockId::new(m.blocks.len() as u32);
        m.blocks.push(Block::default());
        let f_m0 = FuncId::new(m.functions.len() as u32);
        let mut fd_m0 = FunctionData::new(ClassId::new(0), s_main, FunctionKind::Function);
        fd_m0.role = FuncRole::ModuleInit;
        fd_m0.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
        fd_m0.blocks.push(b_m0);
        m.functions.push(fd_m0);
        m.classes[0].methods.push(f_m0);
        m.module_records[0].entry_func = Some(f_m0);
        let df_real = emit_val(
            &mut m,
            b_m0,
            Op::DefineFunc {
                body: f_real,
                env: EnvBase::Current,
                captures: Vec::new(),
                length: 0,
            },
        );
        emit_void(
            &mut m,
            b_m0,
            Op::StoreModuleVar {
                index: 0,
                value: df_real,
            },
        );
        emit_void(&mut m, b_m0, Op::Return { value: None });

        let b_m1 = erek_ir::BlockId::new(m.blocks.len() as u32);
        m.blocks.push(Block::default());
        let f_m1 = FuncId::new(m.functions.len() as u32);
        let mut fd_m1 = FunctionData::new(ClassId::new(1), s_main, FunctionKind::Function);
        fd_m1.role = FuncRole::ModuleInit;
        fd_m1.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
        fd_m1.blocks.push(b_m1);
        let p_this = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::Param(2),
            ty: Ty::Any,
        });
        fd_m1.params.push(p_this);
        m.functions.push(fd_m1);
        m.classes[1].methods.push(f_m1);
        m.module_records[1].entry_func = Some(f_m1);

        let s_helper = m.sym.intern("helper");
        let s_do_work = m.sym.intern("doWork");
        let v_helper = emit_val(
            &mut m,
            b_m1,
            Op::LoadProp {
                object: p_this,
                name: s_helper,
            },
        );
        let v_do_work = emit_val(
            &mut m,
            b_m1,
            Op::LoadProp {
                object: v_helper,
                name: s_do_work,
            },
        );

        let s_create_client = m.sym.intern("createClient");
        let s_send = m.sym.intern("send");
        let v_http = emit_val(
            &mut m,
            b_m1,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::External,
            },
        );
        let v_create_client = emit_val(
            &mut m,
            b_m1,
            Op::LoadProp {
                object: v_http,
                name: s_create_client,
            },
        );
        let v_client = emit_val(
            &mut m,
            b_m1,
            Op::Call {
                callee: v_create_client,
                this: Some(v_http),
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        let v_send = emit_val(
            &mut m,
            b_m1,
            Op::LoadProp {
                object: v_client,
                name: s_send,
            },
        );

        let s_host_ctx = m.sym.intern("hostCtx");
        let v_ctx_prop = emit_val(
            &mut m,
            b_m1,
            Op::LoadProp {
                object: p_this,
                name: s_host_ctx,
            },
        );
        let s_open_session = m.sym.intern("openSession");
        let v_ctx_method = emit_val(
            &mut m,
            b_m1,
            Op::LoadProp {
                object: v_ctx_prop,
                name: s_open_session,
            },
        );

        let s_next = m.sym.intern("next");
        let phi_iid = erek_ir::InstId::new(m.insts.len() as u32);
        let phi_vid = ValueId::new(m.values.len() as u32);
        m.insts.push(Inst {
            op: Op::Phi {
                entries: Vec::new(),
            },
            result: Some(phi_vid),
            block: b_m1,
            loc: None,
        });
        m.values.push(Value {
            def: ValueDef::Inst(phi_iid),
            ty: Ty::Any,
        });
        m.blocks[b_m1.index()].insts.push(phi_iid);
        let v_phi_next = emit_val(
            &mut m,
            b_m1,
            Op::LoadProp {
                object: phi_vid,
                name: s_next,
            },
        );
        m.insts[phi_iid.index()].op = Op::Phi {
            entries: vec![
                (
                    Edge {
                        from: b_m1,
                        kind: EdgeKind::Normal,
                    },
                    v_helper,
                ),
                (
                    Edge {
                        from: b_m1,
                        kind: EdgeKind::Normal,
                    },
                    v_phi_next,
                ),
            ],
        };
        let v_phi_method = emit_val(
            &mut m,
            b_m1,
            Op::LoadProp {
                object: phi_vid,
                name: s_do_work,
            },
        );

        let v_lib_ns = emit_val(&mut m, b_m1, Op::GetModuleNamespace { index: 0 });
        let v_aliased_call = emit_val(
            &mut m,
            b_m1,
            Op::LoadProp {
                object: v_lib_ns,
                name: s_alias,
            },
        );
        emit_void(&mut m, b_m1, Op::Return { value: None });

        let links = ModuleLinkTable::build(&m);
        assert!(links.has_multi_record_esm());
        let ps = ClassPropStores::build(&m);
        let rules = TestNameRules;

        assert_eq!(
            quick_callee_leaf_sym(&m, &links, &ps, f_m1, v_do_work),
            Some(s_do_work)
        );
        assert_eq!(
            quick_callee_leaf_sym(&m, &links, &ps, f_m1, v_create_client),
            Some(s_create_client)
        );
        assert_eq!(
            quick_callee_leaf_sym(&m, &links, &ps, f_m1, v_phi_method),
            Some(s_do_work)
        );
        assert_eq!(
            quick_callee_leaf_sym_with_rules(&m, &links, &ps, Some(&rules), f_m1, v_ctx_prop),
            None
        );
        assert!(ps.ns_memo.borrow().contains_key(&(f_m1, phi_vid)));
        assert_eq!(
            quick_callee_leaf_sym(&m, &links, &ps, f_m1, v_aliased_call),
            None,
            "internal namespace member must defer to full resolution because aliasedFn -> realSecretFn"
        );

        let cands = callee_name_candidates_indexed(&m, &links, Some(&ps), f_m1, v_aliased_call);
        assert!(
            cands.iter().any(|c| c == "realSecretFn"),
            "cands: {cands:?}"
        );
        let cands_cached =
            callee_name_candidates_indexed(&m, &links, Some(&ps), f_m1, v_aliased_call);
        assert_eq!(cands, cands_cached);

        // Verify PlatformNameRules import normalization, canonical alias, factory return type,
        // and `this`-receiver alias resolution, including automatic memo invalidation on rules change.
        let send_cands = callee_name_candidates_indexed_with_rules(
            &m,
            &links,
            Some(&ps),
            Some(&rules),
            f_m1,
            v_send,
        );
        assert!(
            send_cands
                .iter()
                .any(|c| c == "@ext.net.http.HttpClient.send"),
            "send_cands: {send_cands:?}"
        );
        let ctx_cands = callee_name_candidates_indexed_with_rules(
            &m,
            &links,
            Some(&ps),
            Some(&rules),
            f_m1,
            v_ctx_method,
        );
        assert!(
            ctx_cands.iter().any(|c| c == "HostContext.openSession"),
            "ctx_cands: {ctx_cands:?}"
        );
    }

    #[test]
    fn zst_platform_name_rules_statics_never_collide_in_callee_memo() {
        #[derive(Debug)]
        struct RulesA;
        #[derive(Debug)]
        struct RulesB;

        impl PlatformNameRules for RulesA {
            fn global_alias(&self, global_name: &str) -> Option<&'static str> {
                (global_name == "HOST_G").then_some("SdkA.Service")
            }
        }

        impl PlatformNameRules for RulesB {
            fn global_alias(&self, global_name: &str) -> Option<&'static str> {
                (global_name == "HOST_G").then_some("SdkB.Service")
            }
        }

        static RULES_A: RulesA = RulesA;
        static RULES_B: RulesB = RulesB;

        let mut m = Module::new();
        let d0 = m.sym.intern("Lzst;");
        let n0 = m.sym.intern("zst");
        let s_main = m.sym.intern("func_main_0");
        let s_host_g = m.sym.intern("HOST_G");
        let s_invoke = m.sym.intern("invoke");
        m.classes.push(ClassData::new(d0, n0));
        let b0 = erek_ir::BlockId::new(m.blocks.len() as u32);
        m.blocks.push(Block::default());
        let f0 = FuncId::new(0);
        let mut fd = FunctionData::new(ClassId::new(0), s_main, FunctionKind::Function);
        fd.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
        fd.blocks.push(b0);
        m.functions.push(fd);
        m.classes[0].methods.push(f0);

        let v_g = emit_val(
            &mut m,
            b0,
            Op::TryGetGlobal {
                name: s_host_g,
                default: None,
            },
        );
        let v_callee = emit_val(
            &mut m,
            b0,
            Op::LoadProp {
                object: v_g,
                name: s_invoke,
            },
        );
        emit_void(&mut m, b0, Op::Return { value: None });

        let links = ModuleLinkTable::build(&m);
        let ps = ClassPropStores::build(&m);

        let cands_a = callee_name_candidates_indexed_with_rules(
            &m,
            &links,
            Some(&ps),
            Some(&RULES_A),
            f0,
            v_callee,
        );
        assert!(
            cands_a.iter().any(|c| c == "SdkA.Service.invoke"),
            "{cands_a:?}"
        );
        assert!(
            !cands_a.iter().any(|c| c == "SdkB.Service.invoke"),
            "{cands_a:?}"
        );

        let cands_b = callee_name_candidates_indexed_with_rules(
            &m,
            &links,
            Some(&ps),
            Some(&RULES_B),
            f0,
            v_callee,
        );
        assert!(
            cands_b.iter().any(|c| c == "SdkB.Service.invoke"),
            "{cands_b:?}"
        );
        assert!(
            !cands_b.iter().any(|c| c == "SdkA.Service.invoke"),
            "{cands_b:?}"
        );

        let cands_none =
            callee_name_candidates_indexed_with_rules(&m, &links, Some(&ps), None, f0, v_callee);
        assert_eq!(cands_none, vec!["HOST_G.invoke".to_owned()]);

        let cands_a_again = callee_name_candidates_indexed_with_rules(
            &m,
            &links,
            Some(&ps),
            Some(&RULES_A),
            f0,
            v_callee,
        );
        assert_eq!(cands_a_again, cands_a);
    }

    #[test]
    fn global_alias_cow_resolves_owned_synthetic_prefixes_on_try_get_global_and_global_object() {
        #[derive(Debug)]
        struct OwnedBridgeRules;

        impl PlatformNameRules for OwnedBridgeRules {
            fn global_alias_cow(&self, global_name: &str) -> Option<Cow<'static, str>> {
                global_name
                    .strip_prefix("__synth_tm_")
                    .map(|rest| Cow::Owned(format!("ExtBridge.{rest}")))
            }
        }

        static OWNED_RULES: OwnedBridgeRules = OwnedBridgeRules;

        let mut m = Module::new();
        let d0 = m.sym.intern("Lowned_alias;");
        let n0 = m.sym.intern("owned_alias");
        let s_entry = m.sym.intern("entry");
        let s_synth = m.sym.intern("__synth_tm_Foo");
        let s_open = m.sym.intern("openLink");
        m.classes.push(ClassData::new(d0, n0));
        let b0 = BlockId::new(m.blocks.len() as u32);
        m.blocks.push(Block::default());
        let f0 = FuncId::new(0);
        let mut fd = FunctionData::new(ClassId::new(0), s_entry, FunctionKind::Function);
        fd.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
        fd.blocks.push(b0);
        m.functions.push(fd);
        m.classes[0].methods.push(f0);

        let v_try = emit_val(
            &mut m,
            b0,
            Op::TryGetGlobal {
                name: s_synth,
                default: None,
            },
        );
        let v_try_method = emit_val(
            &mut m,
            b0,
            Op::LoadProp {
                object: v_try,
                name: s_open,
            },
        );
        let v_gobj = emit_val(&mut m, b0, Op::LoadGlobalObject);
        let v_gobj_prop = emit_val(
            &mut m,
            b0,
            Op::LoadProp {
                object: v_gobj,
                name: s_synth,
            },
        );
        let v_gobj_method = emit_val(
            &mut m,
            b0,
            Op::LoadProp {
                object: v_gobj_prop,
                name: s_open,
            },
        );
        emit_void(&mut m, b0, Op::Return { value: None });

        let links = ModuleLinkTable::build(&m);
        let ps = ClassPropStores::build(&m);

        assert_eq!(
            quick_callee_leaf_sym_with_rules(&m, &links, &ps, Some(&OWNED_RULES), f0, v_try),
            None
        );
        assert_eq!(
            quick_callee_leaf_sym_with_rules(&m, &links, &ps, Some(&OWNED_RULES), f0, v_gobj_prop),
            None
        );
        assert_eq!(
            quick_callee_leaf_sym_with_rules(&m, &links, &ps, Some(&OWNED_RULES), f0, v_try_method),
            Some(s_open)
        );

        let cands_try = callee_name_candidates_indexed_with_rules(
            &m,
            &links,
            Some(&ps),
            Some(&OWNED_RULES),
            f0,
            v_try_method,
        );
        assert_eq!(cands_try, vec!["ExtBridge.Foo.openLink".to_owned()]);

        let cands_gobj = callee_name_candidates_indexed_with_rules(
            &m,
            &links,
            Some(&ps),
            Some(&OWNED_RULES),
            f0,
            v_gobj_method,
        );
        assert_eq!(cands_gobj, vec!["ExtBridge.Foo.openLink".to_owned()]);
    }
}
