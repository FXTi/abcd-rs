//! Closed-provenance lattice types, method/getter hierarchy lookup,
//! oracle site-to-provenance mapping, and iterative provenance evaluation (`#97`).

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use erek_ir::op::SuperKey;
use erek_ir::{
    CallKind, ClassId, Const, EdgeKind, FuncId, InstId, LexEnvKind, Module, Op, Sym, ValueDef,
    ValueId,
};

use super::ClosedDispatchOracle;
use super::harvest::ClosedHarvest;
use crate::callgraph::CallGraph;
use crate::callgraph::arkui_state::{ArkUiPropertyIndex, ArkUiWrapperKind, WrapperMethodOp};
use crate::control::CoroutineIndex;
use crate::dataflow::callable::{classify_dyn_prop_key, is_any_index_compatible_prop_str};
use crate::dataflow::heap::{FieldKey, peel_movs};
use crate::dataflow::ifds::CallGraphOracle;
use crate::dataflow::lex_env::StaticLexEnvIndex;
use crate::module_link::{ModuleLinkTable, ModuleSlotRef};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum ClosedProvItem {
    Callable(FuncId),
    ClassObj(u32),
    ClassInstExact(u32),
    ClassInstSubtree(u32),
    ObjLit(InstId),
    ModuleNs(ClassId),
    ArkUiWrapper(InstId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum SdkBaseKind {
    ArkUiView,
    OhosLifecycle,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ClosedSuperRef {
    Unresolved,
    Root,
    KnownSdkBase(SdkBaseKind),
    ExternalBase,
    Internal(u32),
}

pub(super) struct ClosedClassInfo {
    pub(super) def_inst: InstId,
    pub(super) ctor: FuncId,
    pub(super) enclosing_func: FuncId,
    pub(super) heritage: Option<ValueId>,
    pub(super) static_methods: BTreeMap<Sym, FuncId>,
    pub(super) instance_methods: BTreeMap<Sym, FuncId>,
    pub(super) static_getters: BTreeMap<Sym, FuncId>,
    pub(super) instance_getters: BTreeMap<Sym, FuncId>,
    pub(super) static_accessors: HashSet<Sym>,
    pub(super) instance_accessors: HashSet<Sym>,
    pub(super) ambiguous_static: HashSet<Sym>,
    pub(super) ambiguous_instance: HashSet<Sym>,
    pub(super) ctor_self_well_behaved: bool,
    pub(super) ctor_chain_well_behaved: bool,
    pub(super) super_ref: ClosedSuperRef,
    pub(super) sub_classes: Vec<u32>,
    pub(super) class_obj_sealed: bool,
    pub(super) all_subclasses_sealed: bool,
    pub(super) class_inst_sealed: bool,
}

#[derive(Default)]
pub(super) struct ClosedObjLitInfo {
    pub(super) methods: BTreeMap<Sym, Vec<FuncId>>,
    pub(super) stores: BTreeMap<Sym, Vec<(FuncId, ValueId)>>,
    pub(super) invalid_props: HashSet<Sym>,
    pub(super) sealed: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ClosedSelfSlot {
    Lex(u32, u16),
    Mod(ModuleSlotRef),
}

pub(super) type ClosedEvalMemo = HashMap<(FuncId, ValueId), Option<BTreeSet<ClosedProvItem>>>;

pub(super) struct ClosedEvalCtx<'a> {
    pub(super) module: &'a Module,
    pub(super) links: &'a ModuleLinkTable,
    pub(super) static_lex_env: &'a StaticLexEnvIndex,
    pub(super) coroutines: &'a CoroutineIndex,
    pub(super) arkui: &'a ArkUiPropertyIndex,
    pub(super) callgraph: &'a CallGraph,
    pub(super) oracle: &'a dyn ClosedDispatchOracle,
    pub(super) harness_fid: Option<FuncId>,
    pub(super) harvest: &'a ClosedHarvest,
    pub(super) classes: &'a [ClosedClassInfo],
    pub(super) method_this_open: &'a [bool],
    pub(super) open_callable_written: &'a HashSet<Sym>,
    pub(super) inst_callable_written: &'a [HashSet<Sym>],
    pub(super) lex_slot_prov: &'a BTreeMap<(u32, u16), BTreeSet<ClosedProvItem>>,
    pub(super) mod_slot_prov: &'a BTreeMap<ModuleSlotRef, BTreeSet<ClosedProvItem>>,
    pub(super) static_field_prov: &'a BTreeMap<(u32, Sym), BTreeSet<ClosedProvItem>>,
    pub(super) inst_field_prov: &'a BTreeMap<(u32, Sym), BTreeSet<ClosedProvItem>>,
    pub(super) obj_lit_prop_prov: &'a BTreeMap<(InstId, Sym), BTreeSet<ClosedProvItem>>,
    pub(super) param_prov: &'a BTreeMap<ValueId, BTreeSet<ClosedProvItem>>,
    pub(super) wrapper_prov: &'a BTreeMap<InstId, BTreeSet<ClosedProvItem>>,
    pub(super) func_ret_prov: &'a [Option<BTreeSet<ClosedProvItem>>],
    pub(super) call_closed_callees: &'a BTreeMap<InstId, Vec<FuncId>>,
    pub(super) memo: RefCell<ClosedEvalMemo>,
}

enum ClosedEvalCont {
    Root,
    LoadProp(Sym),
    NewCall,
    WrapperGet,
}

enum ClosedEvalStep {
    EnterVal { func: FuncId, val: ValueId },
    FinishCont { cont: ClosedEvalCont },
}

pub(super) const MAX_CLOSED_PROV: usize = 64;
pub(super) const MAX_CLASS_HIERARCHY: usize = 128;

#[inline]
pub(super) fn edge_is_pruned_exceptional(module: &Module, edge: &erek_ir::Edge) -> bool {
    edge.kind == EdgeKind::Exceptional && !erek_ir::block_may_throw(module, edge.from)
}

fn is_nullish_const_peeled(module: &Module, pv: ValueId) -> bool {
    let cid = match module.value(pv).map(|val| val.def) {
        Some(ValueDef::Const(c)) => Some(c),
        Some(ValueDef::Inst(iid)) => match module.inst(iid).map(|i| &i.op) {
            Some(Op::LoadConst(c)) => Some(*c),
            _ => None,
        },
        _ => None,
    };
    cid.is_some_and(|c| {
        matches!(
            module.consts.get(c),
            Some(Const::Undefined | Const::Null | Const::LitNull(_) | Const::Hole)
        )
    })
}

pub(super) fn is_nullish_const_val(module: &Module, v: ValueId) -> bool {
    is_nullish_const_peeled(module, peel_movs(module, v))
}

fn is_definitely_primitive_peeled(module: &Module, pv: ValueId) -> bool {
    let cid_opt = match module.value(pv).map(|val| val.def) {
        Some(ValueDef::Const(cid)) => Some(cid),
        Some(ValueDef::Inst(iid)) => match module.inst(iid).map(|i| &i.op) {
            Some(Op::LoadConst(cid)) => Some(*cid),
            Some(Op::UnaryOp { .. } | Op::BinaryOp { .. } | Op::Compare { .. }) => {
                return true;
            }
            _ => None,
        },
        _ => None,
    };
    cid_opt.is_some_and(|cid| {
        matches!(
            module.consts.get(cid),
            Some(
                Const::Undefined
                    | Const::Null
                    | Const::LitNull(_)
                    | Const::Hole
                    | Const::Bool(_)
                    | Const::Int8(_)
                    | Const::Int32(_)
                    | Const::Float32(_)
                    | Const::Int64(_)
                    | Const::UInt64(_)
                    | Const::Number(_)
                    | Const::String(_)
                    | Const::BigInt(_)
            )
        )
    })
}

pub(super) fn is_definitely_primitive_val(module: &Module, v: ValueId) -> bool {
    is_definitely_primitive_peeled(module, peel_movs(module, v))
}

pub(super) fn is_fresh_plain_alloc_val(module: &Module, v: ValueId) -> bool {
    let pv = peel_movs(module, v);
    let Some(ValueDef::Inst(iid)) = module.value(pv).map(|val| val.def) else {
        return false;
    };
    matches!(
        module.inst(iid).map(|i| &i.op),
        Some(
            Op::AllocObject { .. }
                | Op::AllocArray { .. }
                | Op::CreateObjectWithExcludedKeys { .. }
        )
    )
}

pub(super) fn peel_closure_func_val(module: &Module, val: ValueId) -> Option<FuncId> {
    let mut cur = peel_movs(module, val);
    for _ in 0..4 {
        let v = module.value(cur)?;
        match v.def {
            ValueDef::Const(cid) => match module.consts.get(cid) {
                Some(Const::MethodRef { func, .. }) => return Some(*func),
                _ => return None,
            },
            ValueDef::Inst(iid) => match module.inst(iid).map(|i| &i.op) {
                Some(Op::Mov { src } | Op::AllocClosure { func: src }) => {
                    cur = peel_movs(module, *src);
                }
                Some(Op::DefineFunc { body, .. }) => return Some(*body),
                Some(Op::LoadConst(cid)) => match module.consts.get(*cid) {
                    Some(Const::MethodRef { func, .. }) => return Some(*func),
                    _ => return None,
                },
                _ => return None,
            },
            _ => return None,
        }
    }
    None
}

pub(super) fn peel_method_or_closure_func(module: &Module, val: ValueId) -> Option<FuncId> {
    let mut cur = peel_movs(module, val);
    for _ in 0..8 {
        let v = module.value(cur)?;
        match v.def {
            ValueDef::Const(cid) => {
                return match module.consts.get(cid) {
                    Some(Const::MethodRef { func, .. }) => Some(*func),
                    _ => None,
                };
            }
            ValueDef::Inst(iid) => match module.inst(iid).map(|i| &i.op) {
                Some(
                    Op::Mov { src }
                    | Op::AllocClosure { func: src }
                    | Op::CreateGenerator { func: src }
                    | Op::CreateAsyncGenerator { func: src }
                    | Op::DefineMethod { func: src, .. },
                ) => {
                    cur = peel_movs(module, *src);
                }
                Some(Op::DefineFunc { body, .. }) => return Some(*body),
                Some(Op::LoadConst(cid)) => {
                    return match module.consts.get(*cid) {
                        Some(Const::MethodRef { func, .. }) => Some(*func),
                        _ => None,
                    };
                }
                _ => return None,
            },
            _ => return None,
        }
    }
    None
}

pub(super) fn is_numeric_or_obj_proto_sym(module: &Module, sym: Sym) -> bool {
    let Some(s) = module.sym.resolve(sym) else {
        return true;
    };
    if is_any_index_compatible_prop_str(s) {
        return true;
    }
    matches!(
        s,
        "toString"
            | "valueOf"
            | "toLocaleString"
            | "hasOwnProperty"
            | "isPrototypeOf"
            | "propertyIsEnumerable"
            | "constructor"
            | "prototype"
            | "__proto__"
            | "__defineGetter__"
            | "__defineSetter__"
            | "__lookupGetter__"
            | "__lookupSetter__"
    )
}

pub(super) fn is_clean_external_base_val(
    module: &Module,
    links: &ModuleLinkTable,
    global_written_syms: &HashSet<Sym>,
    enclosing_func: FuncId,
    hv: ValueId,
) -> bool {
    let pv = peel_movs(module, hv);
    let Some(ValueDef::Inst(iid)) = module.value(pv).map(|v| v.def) else {
        return false;
    };
    let f_cid = links.func_class(enclosing_func).unwrap_or_else(|| {
        module
            .func(enclosing_func)
            .map_or(ClassId::new(0), |fd| fd.class_id)
    });
    match module.inst(iid).map(|i| &i.op) {
        Some(Op::TryGetGlobal { name, .. }) => !global_written_syms.contains(name),
        Some(Op::LoadModuleVar { index, kind }) if !kind.is_local() => links
            .external_load(f_cid, *index)
            .is_some_and(|t| t.slots.is_empty() && t.namespace_classes.is_empty()),
        Some(Op::LoadProp { object, .. }) => {
            let po = peel_movs(module, *object);
            let Some(ValueDef::Inst(oiid)) = module.value(po).map(|v| v.def) else {
                return false;
            };
            match module.inst(oiid).map(|i| &i.op) {
                Some(Op::LoadModuleVar { index, kind }) if !kind.is_local() => links
                    .external_load(f_cid, *index)
                    .is_some_and(|t| t.slots.is_empty() && t.namespace_classes.is_empty()),
                Some(Op::GetModuleNamespace { index }) => {
                    links.namespace_target(f_cid, *index).is_none()
                }
                _ => false,
            }
        }
        _ => false,
    }
}

pub(super) fn is_object_or_reflect_global(module: &Module, val: ValueId) -> bool {
    let pv = peel_movs(module, val);
    let Some(ValueDef::Inst(iid)) = module.value(pv).map(|v| v.def) else {
        return false;
    };
    match module.inst(iid).map(|i| &i.op) {
        Some(Op::TryGetGlobal { name, .. }) => {
            matches!(module.sym.resolve(*name), Some("Object" | "Reflect"))
        }
        Some(Op::LoadProp { object, name })
            if matches!(module.sym.resolve(*name), Some("Object" | "Reflect")) =>
        {
            let pg = peel_movs(module, *object);
            matches!(
                module.value(pg).and_then(|v| match v.def {
                    ValueDef::Inst(giid) => module.inst(giid).map(|gi| &gi.op),
                    _ => None,
                }),
                Some(Op::LoadGlobalObject)
            )
        }
        _ => false,
    }
}

pub(super) fn merge_closed_prov_set(
    acc: &mut Option<BTreeSet<ClosedProvItem>>,
    src: Option<&BTreeSet<ClosedProvItem>>,
) -> bool {
    let Some(next) = src else {
        *acc = None;
        return false;
    };
    if next.is_empty() {
        *acc = None;
        return false;
    }
    if let Some(cur) = acc.as_mut() {
        cur.extend(next.iter().copied());
        if cur.len() > MAX_CLOSED_PROV {
            *acc = None;
            return false;
        }
        true
    } else {
        false
    }
}

/// Whether `fd` defines or mutates property `prop` on any object or object literal.
#[must_use]
pub fn func_or_lit_defines_prop(module: &Module, fd: &erek_ir::FunctionData, prop: Sym) -> bool {
    for &b in &fd.blocks {
        let Some(bb) = module.block(b) else { continue };
        for &iid in &bb.insts {
            let Some(inst) = module.inst(iid) else {
                continue;
            };
            match &inst.op {
                Op::StoreProp { name, .. }
                | Op::StoreOwnPropName { name, .. }
                | Op::DefineMethod { name, .. }
                | Op::StoreSuper {
                    key: SuperKey::Name(name),
                    ..
                } if *name == prop => {
                    return true;
                }
                Op::StorePropDyn { key, .. } | Op::StoreOwnPropDyn { key, .. } => {
                    match classify_dyn_prop_key(module, *key) {
                        FieldKey::Named(n) if n == prop => return true,
                        FieldKey::AnyDynamic => return true,
                        FieldKey::AnyIndex => {
                            if module
                                .sym
                                .resolve(prop)
                                .is_none_or(is_any_index_compatible_prop_str)
                            {
                                return true;
                            }
                        }
                        FieldKey::Named(_) => {}
                    }
                }
                Op::DefineGetterSetterByValue { .. } => return true,
                Op::AllocObject { shape } => {
                    if let Some(Const::ObjectLiteral { keys, .. }) = module.consts.get(*shape)
                        && keys.iter().any(
                            |&kc| matches!(module.consts.get(kc), Some(Const::String(s)) if *s == prop),
                        )
                    {
                        return true;
                    }
                }
                _ => {}
            }
        }
    }
    false
}

/// Whether `cb_val` traces exclusively through `Mov` / `Phi` / `AllocClosure`
/// to local callable definitions contained in `gap_callees`.
#[must_use]
pub fn is_closed_local_cb_arg(module: &Module, cb_val: ValueId, gap_callees: &[FuncId]) -> bool {
    let mut stack = vec![cb_val];
    let mut visited = HashSet::new();
    let mut any_leaf = false;
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur) {
            continue;
        }
        let Some(v) = module.value(cur) else {
            return false;
        };
        match v.def {
            ValueDef::Const(cid) => match module.consts.get(cid) {
                Some(Const::MethodRef { func, .. }) if gap_callees.contains(func) => {
                    any_leaf = true;
                }
                _ => return false,
            },
            ValueDef::Param(_) | ValueDef::ExceptionParam(_) => return false,
            ValueDef::Inst(iid) => match module.inst(iid).map(|i| &i.op) {
                Some(Op::Mov { src } | Op::AllocClosure { func: src }) => stack.push(*src),
                Some(Op::Phi { entries }) => {
                    for (_, inc) in entries.iter().rev() {
                        stack.push(*inc);
                    }
                }
                Some(Op::DefineFunc { body, .. }) if gap_callees.contains(body) => {
                    any_leaf = true;
                }
                Some(Op::LoadConst(cid)) => match module.consts.get(*cid) {
                    Some(Const::MethodRef { func, .. }) if gap_callees.contains(func) => {
                        any_leaf = true;
                    }
                    _ => return false,
                },
                _ => return false,
            },
        }
    }
    any_leaf
}

pub(super) fn is_subclass_or_eq(classes: &[ClosedClassInfo], sub: u32, anc: u32) -> bool {
    let mut cur = sub;
    let mut visited = HashSet::new();
    while visited.len() < MAX_CLASS_HIERARCHY && visited.insert(cur) {
        if cur == anc {
            return true;
        }
        let Some(cls) = classes.get(cur as usize) else {
            return false;
        };
        match cls.super_ref {
            ClosedSuperRef::Internal(sup) => cur = sup,
            ClosedSuperRef::Root
            | ClosedSuperRef::KnownSdkBase(_)
            | ClosedSuperRef::ExternalBase
            | ClosedSuperRef::Unresolved => {
                return false;
            }
        }
    }
    false
}

pub(super) fn lookup_closed_static_method(
    module: &Module,
    classes: &[ClosedClassInfo],
    static_written: &[HashSet<Sym>],
    cidx: u32,
    prop: Sym,
) -> Option<FuncId> {
    if is_numeric_or_obj_proto_sym(module, prop) {
        return None;
    }
    let mut cur = cidx;
    let mut visited = HashSet::new();
    while visited.len() < MAX_CLASS_HIERARCHY && visited.insert(cur) {
        let cls = classes.get(cur as usize)?;
        if !cls.class_obj_sealed
            || static_written
                .get(cur as usize)
                .is_some_and(|w| w.contains(&prop))
            || cls.static_accessors.contains(&prop)
            || cls.ambiguous_static.contains(&prop)
        {
            return None;
        }
        if let Some(&mfid) = cls.static_methods.get(&prop) {
            return Some(mfid);
        }
        match cls.super_ref {
            ClosedSuperRef::Internal(sup) => cur = sup,
            ClosedSuperRef::Root
            | ClosedSuperRef::KnownSdkBase(_)
            | ClosedSuperRef::ExternalBase
            | ClosedSuperRef::Unresolved => {
                return None;
            }
        }
    }
    None
}

/// Whether known SDK base class `kind` may define prototype member `prop_name`.
fn sdk_base_may_define_prop(kind: SdkBaseKind, prop_name: &str) -> bool {
    match kind {
        SdkBaseKind::ArkUiView => true,
        SdkBaseKind::OhosLifecycle => matches!(
            prop_name,
            "context"
                | "launchWant"
                | "lastRequestWant"
                | "callee"
                | "onCreate"
                | "onDestroy"
                | "onDestroyAsync"
                | "onWindowStageCreate"
                | "onWindowStageWillDestroy"
                | "onWindowStageDestroy"
                | "onWindowStageRestore"
                | "onForeground"
                | "onBackground"
                | "onNewWant"
                | "onContinue"
                | "onSaveState"
                | "onSaveStateAsync"
                | "onShare"
                | "onPrepareToTerminate"
                | "onPrepareToTerminateAsync"
                | "onBackPressed"
                | "onSessionCreate"
                | "onSessionDestroy"
                | "onDump"
                | "onConfigurationUpdate"
                | "onConfigurationUpdated"
                | "onMemoryLevel"
                | "onAcceptWant"
                | "onAcceptWantAsync"
                | "onNewProcessRequest"
                | "onNewProcessRequestAsync"
                | "onConnect"
                | "onConnectAsync"
                | "onDisconnect"
                | "onDisconnectAsync"
                | "onRequest"
                | "onReconnect"
                | "onAddForm"
                | "onCastToNormalForm"
                | "onUpdateForm"
                | "onChangeFormVisibility"
                | "onFormEvent"
                | "onRemoveForm"
                | "onAcquireFormState"
                | "onShareForm"
                | "onAcquireFormData"
                | "onStopForm"
                | "onFormLocationChanged"
                | "onSizeChanged"
                | "onBackup"
                | "onBackupEx"
                | "onRestore"
                | "onRestoreEx"
                | "onProcess"
                | "onRelease"
                | "onWorkStart"
                | "onWorkStop"
                | "onStartContentEditing"
                | "onCollaborate"
        ),
    }
}

pub(super) fn lookup_closed_inst_method(
    module: &Module,
    classes: &[ClosedClassInfo],
    open_callable_written: &HashSet<Sym>,
    inst_callable_written: &[HashSet<Sym>],
    cidx: u32,
    prop: Sym,
    include_subs: bool,
) -> Option<BTreeSet<ClosedProvItem>> {
    if is_numeric_or_obj_proto_sym(module, prop) || open_callable_written.contains(&prop) {
        return None;
    }
    let root_cls = classes.get(cidx as usize)?;
    if !root_cls.class_inst_sealed || (include_subs && !root_cls.all_subclasses_sealed) {
        return None;
    }
    let mut targets = vec![cidx];
    if include_subs {
        let mut q_idx = 0usize;
        while q_idx < targets.len() {
            if targets.len() > MAX_CLASS_HIERARCHY {
                return None;
            }
            let cur_t = targets[q_idx];
            q_idx += 1;
            let t_cls = classes.get(cur_t as usize)?;
            if !t_cls.class_inst_sealed {
                return None;
            }
            for &sub in &t_cls.sub_classes {
                if !targets.contains(&sub) {
                    targets.push(sub);
                }
            }
        }
    }
    let mut out = BTreeSet::new();
    for start in targets {
        let mut cur = start;
        let mut visited = HashSet::new();
        loop {
            if visited.len() >= MAX_CLASS_HIERARCHY || !visited.insert(cur) {
                return None;
            }
            let cls = classes.get(cur as usize)?;
            if !cls.class_obj_sealed
                || !cls.ctor_chain_well_behaved
                || inst_callable_written
                    .get(cur as usize)
                    .is_some_and(|w| w.contains(&prop))
                || cls.instance_accessors.contains(&prop)
                || cls.ambiguous_instance.contains(&prop)
            {
                return None;
            }
            if let Some(&mfid) = cls.instance_methods.get(&prop) {
                out.insert(ClosedProvItem::Callable(mfid));
                if out.len() > MAX_CLOSED_PROV {
                    return None;
                }
                break;
            }
            match cls.super_ref {
                ClosedSuperRef::Internal(sup) => cur = sup,
                ClosedSuperRef::Root => {
                    if !include_subs {
                        return None;
                    }
                    break;
                }
                ClosedSuperRef::KnownSdkBase(kind) => {
                    let prop_str = module.sym.resolve(prop)?;
                    if !include_subs || sdk_base_may_define_prop(kind, prop_str) {
                        return None;
                    }
                    break;
                }
                ClosedSuperRef::ExternalBase | ClosedSuperRef::Unresolved => return None,
            }
        }
    }
    (!out.is_empty()).then_some(out)
}

fn lookup_closed_static_getter(
    ctx: &ClosedEvalCtx<'_>,
    cidx: u32,
    prop: Sym,
) -> Option<BTreeSet<ClosedProvItem>> {
    if is_numeric_or_obj_proto_sym(ctx.module, prop) {
        return None;
    }
    let mut cur = cidx;
    let mut visited = HashSet::new();
    while visited.len() < MAX_CLASS_HIERARCHY && visited.insert(cur) {
        let cls = ctx.classes.get(cur as usize)?;
        if !cls.class_obj_sealed
            || ctx
                .harvest
                .static_written
                .get(cur as usize)
                .is_some_and(|w| w.contains(&prop))
            || cls.ambiguous_static.contains(&prop)
        {
            return None;
        }
        if let Some(&gfid) = cls.static_getters.get(&prop) {
            return ctx.func_ret_prov.get(gfid.index())?.clone();
        }
        if cls.static_accessors.contains(&prop) || cls.static_methods.contains_key(&prop) {
            return None;
        }
        match cls.super_ref {
            ClosedSuperRef::Internal(sup) => cur = sup,
            ClosedSuperRef::Root
            | ClosedSuperRef::KnownSdkBase(_)
            | ClosedSuperRef::ExternalBase
            | ClosedSuperRef::Unresolved => {
                return None;
            }
        }
    }
    None
}

fn lookup_closed_inst_getter(
    ctx: &ClosedEvalCtx<'_>,
    cidx: u32,
    prop: Sym,
    include_subs: bool,
) -> Option<BTreeSet<ClosedProvItem>> {
    if is_numeric_or_obj_proto_sym(ctx.module, prop) || ctx.open_callable_written.contains(&prop) {
        return None;
    }
    let root_cls = ctx.classes.get(cidx as usize)?;
    if !root_cls.class_inst_sealed || (include_subs && !root_cls.all_subclasses_sealed) {
        return None;
    }
    let mut targets = vec![cidx];
    if include_subs {
        let mut q_idx = 0usize;
        while q_idx < targets.len() {
            if targets.len() > MAX_CLASS_HIERARCHY {
                return None;
            }
            let cur_t = targets[q_idx];
            q_idx += 1;
            let t_cls = ctx.classes.get(cur_t as usize)?;
            if !t_cls.class_inst_sealed {
                return None;
            }
            for &sub in &t_cls.sub_classes {
                if !targets.contains(&sub) {
                    targets.push(sub);
                }
            }
        }
    }

    let mut out = BTreeSet::new();
    for start in targets {
        let mut cur = start;
        let mut visited = HashSet::new();
        loop {
            if visited.len() >= MAX_CLASS_HIERARCHY || !visited.insert(cur) {
                return None;
            }
            let cls = ctx.classes.get(cur as usize)?;
            if !cls.class_obj_sealed
                || !cls.ctor_chain_well_behaved
                || ctx
                    .inst_callable_written
                    .get(cur as usize)
                    .is_some_and(|w| w.contains(&prop))
                || cls.ambiguous_instance.contains(&prop)
            {
                return None;
            }
            // Fast reactive-bridge resolution (`this.<backing_prop>` -> `wrapper_prov`)
            // plus general closed getter return provenance.
            if let Some(bridge) = ctx.arkui.bridge_for(cls.def_inst, prop)
                && bridge.class_site == cls.def_inst
            {
                let backing_set = ctx.inst_field_prov.get(&(cur, bridge.backing_prop))?;
                for bitem in backing_set {
                    let ClosedProvItem::ArkUiWrapper(w_iid) = *bitem else {
                        return None;
                    };
                    let wp = ctx.wrapper_prov.get(&w_iid)?;
                    out.extend(wp.iter().copied());
                    if out.len() > MAX_CLOSED_PROV {
                        return None;
                    }
                }
                break;
            }
            if let Some(&gfid) = cls.instance_getters.get(&prop) {
                let g_ret = ctx.func_ret_prov.get(gfid.index())?.as_ref()?;
                out.extend(g_ret.iter().copied());
                if out.len() > MAX_CLOSED_PROV {
                    return None;
                }
                break;
            }
            if cls.instance_accessors.contains(&prop) || cls.instance_methods.contains_key(&prop) {
                return None;
            }
            match cls.super_ref {
                ClosedSuperRef::Internal(sup) => cur = sup,
                ClosedSuperRef::Root
                | ClosedSuperRef::KnownSdkBase(_)
                | ClosedSuperRef::ExternalBase
                | ClosedSuperRef::Unresolved => {
                    return None;
                }
            }
        }
    }
    (!out.is_empty()).then_some(out)
}

fn map_precise_sites_to_closed_prov(
    ctx: &ClosedEvalCtx<'_>,
    pv: ValueId,
    query_at: InstId,
) -> Option<BTreeSet<ClosedProvItem>> {
    let sites = ctx.oracle.precise_sites_at(pv, query_at)?;
    if sites.is_empty() || sites.len() > MAX_CLOSED_PROV {
        return None;
    }
    let mut out = BTreeSet::new();
    for site_iid in sites.iter() {
        if let Some(wcall) = ctx.arkui.wrapper_call(site_iid) {
            if wcall.kind == ArkUiWrapperKind::StorageBacked
                || ctx.harvest.unsealed_wrappers.contains(&site_iid)
            {
                return None;
            }
            out.insert(ClosedProvItem::ArkUiWrapper(site_iid));
            continue;
        }
        if let Some(cidx) = ctx
            .harvest
            .class_by_inst
            .get(site_iid.index())
            .copied()
            .flatten()
        {
            out.insert(ClosedProvItem::ClassObj(cidx));
            continue;
        }
        if ctx
            .harvest
            .obj_lits
            .get(&site_iid)
            .is_some_and(|lit| lit.sealed)
        {
            out.insert(ClosedProvItem::ObjLit(site_iid));
            continue;
        }
        let sinst = ctx.module.inst(site_iid)?;
        match &sinst.op {
            Op::DefineFunc { body, .. } => {
                out.insert(ClosedProvItem::Callable(*body));
            }
            Op::AllocClosure { .. } => {
                let sres = sinst.result?;
                let mfid = peel_closure_func_val(ctx.module, sres)?;
                out.insert(ClosedProvItem::Callable(mfid));
            }
            Op::LoadConst(cid) => match ctx.module.consts.get(*cid) {
                Some(Const::MethodRef { func: mfid, .. }) => {
                    out.insert(ClosedProvItem::Callable(*mfid));
                }
                _ => return None,
            },
            Op::GetModuleNamespace { index } => {
                if !ctx.links.has_multi_record_esm() {
                    return None;
                }
                let sfid = ctx.links.inst_func(ctx.module, site_iid)?;
                let scid = ctx.links.func_class(sfid).unwrap_or_else(|| {
                    ctx.module
                        .func(sfid)
                        .map_or(ClassId::new(0), |fd| fd.class_id)
                });
                let ncid = ctx.links.namespace_target(scid, *index)?;
                if ctx.links.has_unresolved_star(ncid) {
                    return None;
                }
                out.insert(ClosedProvItem::ModuleNs(ncid));
            }
            Op::Call {
                kind: CallKind::New,
                ..
            } => {
                let in_harness = ctx.links.inst_func(ctx.module, site_iid) == ctx.harness_fid;
                let cals = if let Some(closed_cals) = ctx.call_closed_callees.get(&site_iid) {
                    closed_cals.as_slice()
                } else if in_harness {
                    ctx.callgraph.callees_of_call_at(site_iid)
                } else {
                    return None;
                };
                if cals.is_empty() {
                    return None;
                }
                for &cf in cals {
                    let cidx = ctx.harvest.ctor_owner.get(cf.index()).copied().flatten()?;
                    let cls = ctx.classes.get(cidx as usize)?;
                    if !cls.ctor_chain_well_behaved || (in_harness && !cls.class_obj_sealed) {
                        return None;
                    }
                    out.insert(ClosedProvItem::ClassInstExact(cidx));
                }
            }
            _ => return None,
        }
        if out.len() > MAX_CLOSED_PROV {
            return None;
        }
    }
    (!out.is_empty()).then_some(out)
}

pub(super) fn eval_closed_prov_iter(
    ctx: &ClosedEvalCtx<'_>,
    self_slot: Option<ClosedSelfSlot>,
    root_func: FuncId,
    root_val: ValueId,
) -> Option<BTreeSet<ClosedProvItem>> {
    let module = ctx.module;
    let root_pv = peel_movs(module, root_val);
    if is_nullish_const_peeled(module, root_pv) {
        return Some(BTreeSet::new());
    }
    if is_definitely_primitive_peeled(module, root_pv) {
        return None;
    }
    if self_slot.is_none()
        && let Some(cached) = ctx.memo.borrow().get(&(root_func, root_pv))
    {
        return cached.clone();
    }
    let res = eval_closed_prov_uncached(ctx, self_slot, root_func, root_pv);
    if self_slot.is_none() {
        ctx.memo
            .borrow_mut()
            .insert((root_func, root_pv), res.clone());
    }
    res
}

fn eval_closed_prov_uncached(
    ctx: &ClosedEvalCtx<'_>,
    self_slot: Option<ClosedSelfSlot>,
    root_func: FuncId,
    root_val: ValueId,
) -> Option<BTreeSet<ClosedProvItem>> {
    const MAX_EVAL_STEPS: usize = 128;
    let module = ctx.module;
    let links = ctx.links;
    let mut steps = vec![
        ClosedEvalStep::FinishCont {
            cont: ClosedEvalCont::Root,
        },
        ClosedEvalStep::EnterVal {
            func: root_func,
            val: root_val,
        },
    ];
    let mut accum_stack: Vec<BTreeSet<ClosedProvItem>> = vec![BTreeSet::new()];
    let mut visited: HashSet<(FuncId, ValueId)> = HashSet::new();
    let mut hit_self_slot = false;
    let mut hit_clean_nullish = false;
    let mut budget = 0usize;

    while let Some(step) = steps.pop() {
        budget += 1;
        if budget > MAX_EVAL_STEPS {
            return None;
        }
        match step {
            ClosedEvalStep::FinishCont { cont } => match cont {
                ClosedEvalCont::Root => {
                    let final_set = accum_stack.pop()?;
                    if final_set.len() > MAX_CLOSED_PROV {
                        return None;
                    }
                    if final_set.is_empty() {
                        return ((self_slot.is_some() && hit_self_slot) || hit_clean_nullish)
                            .then_some(final_set);
                    }
                    return Some(final_set);
                }
                ClosedEvalCont::NewCall => {
                    let callee_set = accum_stack.pop()?;
                    if callee_set.is_empty() {
                        return None;
                    }
                    let parent = accum_stack.last_mut()?;
                    for item in callee_set {
                        let ClosedProvItem::ClassObj(cidx) = item else {
                            return None;
                        };
                        let cls = ctx.classes.get(cidx as usize)?;
                        if !cls.ctor_chain_well_behaved {
                            return None;
                        }
                        parent.insert(ClosedProvItem::ClassInstExact(cidx));
                        if parent.len() > MAX_CLOSED_PROV {
                            return None;
                        }
                    }
                }
                ClosedEvalCont::WrapperGet => {
                    let w_set = accum_stack.pop()?;
                    if w_set.is_empty() {
                        return None;
                    }
                    let parent = accum_stack.last_mut()?;
                    for item in w_set {
                        let ClosedProvItem::ArkUiWrapper(w_iid) = item else {
                            return None;
                        };
                        let wp = ctx.wrapper_prov.get(&w_iid)?;
                        parent.extend(wp.iter().copied());
                        if parent.len() > MAX_CLOSED_PROV {
                            return None;
                        }
                    }
                }
                ClosedEvalCont::LoadProp(prop) => {
                    let obj_set = accum_stack.pop()?;
                    if obj_set.is_empty() {
                        return None;
                    }
                    let at_root = accum_stack.len() == 1;
                    let parent = accum_stack.last_mut()?;
                    for item in obj_set {
                        match item {
                            ClosedProvItem::ModuleNs(ns_cid) => {
                                if links.has_unresolved_star(ns_cid) {
                                    return None;
                                }
                                if let Some(slots) =
                                    links.namespace_exports(ns_cid).and_then(|m| m.get(&prop))
                                    && !slots.is_empty()
                                {
                                    for sr in slots {
                                        let sp = ctx.mod_slot_prov.get(sr)?;
                                        parent.extend(sp.iter().copied());
                                    }
                                } else if let Some(sub_cids) = links
                                    .namespace_submodules(ns_cid)
                                    .and_then(|m| m.get(&prop))
                                    && !sub_cids.is_empty()
                                {
                                    for &scid in sub_cids {
                                        if links.has_unresolved_star(scid) {
                                            return None;
                                        }
                                        parent.insert(ClosedProvItem::ModuleNs(scid));
                                    }
                                } else {
                                    return None;
                                }
                            }
                            ClosedProvItem::ClassObj(cidx) => {
                                if let Some(mfid) = lookup_closed_static_method(
                                    module,
                                    ctx.classes,
                                    &ctx.harvest.static_written,
                                    cidx,
                                    prop,
                                ) {
                                    parent.insert(ClosedProvItem::Callable(mfid));
                                } else if let Some(gset) =
                                    lookup_closed_static_getter(ctx, cidx, prop)
                                {
                                    parent.extend(gset);
                                } else {
                                    let fp = ctx.static_field_prov.get(&(cidx, prop))?;
                                    parent.extend(fp.iter().copied());
                                }
                            }
                            ClosedProvItem::ClassInstExact(cidx) => {
                                if let Some(mset) = lookup_closed_inst_method(
                                    module,
                                    ctx.classes,
                                    ctx.open_callable_written,
                                    ctx.inst_callable_written,
                                    cidx,
                                    prop,
                                    false,
                                ) {
                                    parent.extend(mset);
                                } else if let Some(gset) =
                                    lookup_closed_inst_getter(ctx, cidx, prop, false)
                                {
                                    parent.extend(gset);
                                } else {
                                    let fp = ctx.inst_field_prov.get(&(cidx, prop))?;
                                    parent.extend(fp.iter().copied());
                                }
                            }
                            ClosedProvItem::ClassInstSubtree(cidx) => {
                                if let Some(mset) = lookup_closed_inst_method(
                                    module,
                                    ctx.classes,
                                    ctx.open_callable_written,
                                    ctx.inst_callable_written,
                                    cidx,
                                    prop,
                                    true,
                                ) {
                                    parent.extend(mset);
                                } else if let Some(gset) =
                                    lookup_closed_inst_getter(ctx, cidx, prop, true)
                                {
                                    parent.extend(gset);
                                } else if ctx
                                    .classes
                                    .get(cidx as usize)
                                    .is_some_and(|c| c.all_subclasses_sealed)
                                    && let Some(fp) = ctx.inst_field_prov.get(&(cidx, prop))
                                {
                                    parent.extend(fp.iter().copied());
                                } else {
                                    return None;
                                }
                            }
                            ClosedProvItem::ObjLit(lit_iid) => {
                                if is_numeric_or_obj_proto_sym(module, prop) {
                                    return None;
                                }
                                let info = ctx.harvest.obj_lits.get(&lit_iid)?;
                                if !info.sealed || info.invalid_props.contains(&prop) {
                                    return None;
                                }
                                if let Some(p) = ctx.obj_lit_prop_prov.get(&(lit_iid, prop)) {
                                    parent.extend(p.iter().copied());
                                } else if info.methods.contains_key(&prop)
                                    || info.stores.get(&prop).is_some_and(|st| {
                                        st.iter().any(|&(_, sv)| !is_nullish_const_val(module, sv))
                                    })
                                {
                                    return None;
                                } else if at_root {
                                    hit_clean_nullish = true;
                                }
                            }
                            ClosedProvItem::Callable(_) | ClosedProvItem::ArkUiWrapper(_) => {
                                return None;
                            }
                        }
                        if parent.len() > MAX_CLOSED_PROV {
                            return None;
                        }
                    }
                }
            },
            ClosedEvalStep::EnterVal { func, val } => {
                let pv = peel_movs(module, val);
                if is_nullish_const_peeled(module, pv) {
                    if accum_stack.len() == 1 {
                        hit_clean_nullish = true;
                    }
                    continue;
                }
                if !visited.insert((func, pv)) {
                    return None;
                }
                let f_cid = links
                    .func_class(func)
                    .unwrap_or_else(|| module.func(func).map_or(ClassId::new(0), |fd| fd.class_id));
                let v = module.value(pv)?;
                let query_at = match v.def {
                    ValueDef::Inst(diid) => Some(diid),
                    _ => ctx
                        .harvest
                        .func_entry_inst
                        .get(func.index())
                        .copied()
                        .flatten(),
                };
                if let Some(qat) = query_at
                    && let Some(r2_set) = map_precise_sites_to_closed_prov(ctx, pv, qat)
                {
                    let top = accum_stack.last_mut()?;
                    top.extend(r2_set);
                    if top.len() > MAX_CLOSED_PROV {
                        return None;
                    }
                    continue;
                }
                match v.def {
                    ValueDef::Const(cid) => match module.consts.get(cid) {
                        Some(Const::MethodRef { func: mfid, .. }) => {
                            accum_stack
                                .last_mut()?
                                .insert(ClosedProvItem::Callable(*mfid));
                        }
                        _ => return None,
                    },
                    ValueDef::Param(_) => {
                        if ctx
                            .harvest
                            .this_param_of
                            .get(func.index())
                            .copied()
                            .flatten()
                            == Some(pv)
                        {
                            if ctx
                                .method_this_open
                                .get(func.index())
                                .copied()
                                .unwrap_or(false)
                            {
                                return None;
                            }
                            let top = accum_stack.last_mut()?;
                            if let Some((cidx, is_static)) = ctx
                                .harvest
                                .method_owner
                                .get(func.index())
                                .copied()
                                .flatten()
                            {
                                if is_static {
                                    let cls = ctx.classes.get(cidx as usize)?;
                                    if !cls.class_obj_sealed {
                                        return None;
                                    }
                                    if cls.sub_classes.is_empty() {
                                        top.insert(ClosedProvItem::ClassObj(cidx));
                                    } else if cls.all_subclasses_sealed {
                                        let mut subs = vec![cidx];
                                        let mut qi = 0usize;
                                        while qi < subs.len() {
                                            if subs.len() > MAX_CLOSED_PROV {
                                                return None;
                                            }
                                            let cur_c = subs[qi];
                                            qi += 1;
                                            top.insert(ClosedProvItem::ClassObj(cur_c));
                                            for &sc in &ctx.classes.get(cur_c as usize)?.sub_classes
                                            {
                                                if !subs.contains(&sc) {
                                                    subs.push(sc);
                                                }
                                            }
                                        }
                                    } else {
                                        return None;
                                    }
                                } else {
                                    top.insert(ClosedProvItem::ClassInstSubtree(cidx));
                                }
                            } else if let Some(cidx) =
                                ctx.harvest.ctor_owner.get(func.index()).copied().flatten()
                            {
                                top.insert(ClosedProvItem::ClassInstSubtree(cidx));
                            } else {
                                let pp = ctx.param_prov.get(&pv)?;
                                top.extend(pp.iter().copied());
                                if top.len() > MAX_CLOSED_PROV {
                                    return None;
                                }
                            }
                        } else {
                            let pp = ctx.param_prov.get(&pv)?;
                            let top = accum_stack.last_mut()?;
                            top.extend(pp.iter().copied());
                            if top.len() > MAX_CLOSED_PROV {
                                return None;
                            }
                        }
                    }
                    ValueDef::ExceptionParam(_) => return None,
                    ValueDef::Inst(iid) => match module.inst(iid).map(|i| &i.op) {
                        Some(
                            Op::Mov { src }
                            | Op::AllocClosure { func: src }
                            | Op::Await { value: src }
                            | Op::AwaitUncaught { value: src, .. },
                        ) => {
                            steps.push(ClosedEvalStep::EnterVal { func, val: *src });
                        }
                        Some(Op::ResumeGenerator { .. }) => {
                            if ctx.coroutines.is_pairing_incomplete(iid) {
                                return None;
                            }
                            let awaited = ctx.coroutines.awaited_values(iid);
                            if awaited.is_empty() {
                                return None;
                            }
                            for &av in awaited.iter().rev() {
                                steps.push(ClosedEvalStep::EnterVal { func, val: av });
                            }
                        }
                        Some(Op::Phi { entries }) => {
                            for (edge, inc) in entries.iter().rev() {
                                if !edge_is_pruned_exceptional(module, edge) {
                                    steps.push(ClosedEvalStep::EnterVal { func, val: *inc });
                                }
                            }
                        }
                        Some(Op::LoadConst(cid)) => match module.consts.get(*cid) {
                            Some(Const::MethodRef { func: mfid, .. }) => {
                                accum_stack
                                    .last_mut()?
                                    .insert(ClosedProvItem::Callable(*mfid));
                            }
                            _ => return None,
                        },
                        Some(Op::DefineFunc { body, .. }) => {
                            accum_stack
                                .last_mut()?
                                .insert(ClosedProvItem::Callable(*body));
                        }
                        Some(Op::DefineClass(_) | Op::DefineSendableClass(_)) => {
                            let cidx = ctx
                                .harvest
                                .class_by_inst
                                .get(iid.index())
                                .copied()
                                .flatten()?;
                            accum_stack
                                .last_mut()?
                                .insert(ClosedProvItem::ClassObj(cidx));
                        }
                        Some(Op::AllocObject { .. }) => {
                            if ctx.harvest.obj_lits.get(&iid).is_some_and(|o| o.sealed) {
                                accum_stack.last_mut()?.insert(ClosedProvItem::ObjLit(iid));
                            } else {
                                return None;
                            }
                        }
                        Some(Op::GetLexVar { slot, kind, .. }) if *kind != LexEnvKind::Patch => {
                            if ctx.harvest.unmapped_lex_put_classes.contains(&f_cid) {
                                return None;
                            }
                            let eids = ctx.static_lex_env.env_ids_at(iid);
                            if eids.is_empty() {
                                return None;
                            }
                            let at_root = accum_stack.len() == 1;
                            let top = accum_stack.last_mut()?;
                            for &eid in eids {
                                if at_root && self_slot == Some(ClosedSelfSlot::Lex(eid, *slot)) {
                                    hit_self_slot = true;
                                    continue;
                                }
                                let sp = ctx.lex_slot_prov.get(&(eid, *slot))?;
                                top.extend(sp.iter().copied());
                                if top.len() > MAX_CLOSED_PROV {
                                    return None;
                                }
                            }
                        }
                        Some(Op::LoadModuleVar { index, kind }) => {
                            if !links.has_multi_record_esm() {
                                return None;
                            }
                            let at_root = accum_stack.len() == 1;
                            let top = accum_stack.last_mut()?;
                            if kind.is_local() {
                                let sr = ModuleSlotRef {
                                    class_id: f_cid,
                                    slot: *index,
                                };
                                if at_root && self_slot == Some(ClosedSelfSlot::Mod(sr)) {
                                    hit_self_slot = true;
                                    continue;
                                }
                                let sp = ctx.mod_slot_prov.get(&sr)?;
                                top.extend(sp.iter().copied());
                            } else {
                                let t = links.external_load(f_cid, *index)?;
                                if t.unresolved_external
                                    || !t.json_consts.is_empty()
                                    || (t.slots.is_empty() && t.namespace_classes.is_empty())
                                {
                                    return None;
                                }
                                for &sr in &t.slots {
                                    if at_root && self_slot == Some(ClosedSelfSlot::Mod(sr)) {
                                        hit_self_slot = true;
                                        continue;
                                    }
                                    let sp = ctx.mod_slot_prov.get(&sr)?;
                                    top.extend(sp.iter().copied());
                                }
                                for &ncid in &t.namespace_classes {
                                    if links.has_unresolved_star(ncid) {
                                        return None;
                                    }
                                    top.insert(ClosedProvItem::ModuleNs(ncid));
                                }
                            }
                            if top.len() > MAX_CLOSED_PROV {
                                return None;
                            }
                        }
                        Some(Op::GetModuleNamespace { index }) => {
                            if !links.has_multi_record_esm() {
                                return None;
                            }
                            let ncid = links.namespace_target(f_cid, *index)?;
                            if links.has_unresolved_star(ncid) {
                                return None;
                            }
                            accum_stack
                                .last_mut()?
                                .insert(ClosedProvItem::ModuleNs(ncid));
                        }
                        Some(Op::LoadProp { object, name }) => {
                            accum_stack.push(BTreeSet::new());
                            steps.push(ClosedEvalStep::FinishCont {
                                cont: ClosedEvalCont::LoadProp(*name),
                            });
                            steps.push(ClosedEvalStep::EnterVal { func, val: *object });
                        }
                        Some(Op::LoadSuper {
                            key: SuperKey::Name(name),
                            ..
                        }) => {
                            let (owner_cidx, is_static) = ctx
                                .harvest
                                .method_owner
                                .get(func.index())
                                .copied()
                                .flatten()
                                .or_else(|| {
                                    ctx.harvest
                                        .ctor_owner
                                        .get(func.index())
                                        .copied()
                                        .flatten()
                                        .map(|c| (c, false))
                                })?;
                            let ClosedSuperRef::Internal(sup_cidx) =
                                ctx.classes.get(owner_cidx as usize)?.super_ref
                            else {
                                return None;
                            };
                            let top = accum_stack.last_mut()?;
                            if is_static {
                                let mfid = lookup_closed_static_method(
                                    module,
                                    ctx.classes,
                                    &ctx.harvest.static_written,
                                    sup_cidx,
                                    *name,
                                )?;
                                top.insert(ClosedProvItem::Callable(mfid));
                            } else {
                                let mset = lookup_closed_inst_method(
                                    module,
                                    ctx.classes,
                                    ctx.open_callable_written,
                                    ctx.inst_callable_written,
                                    sup_cidx,
                                    *name,
                                    false,
                                )?;
                                top.extend(mset);
                            }
                        }
                        Some(Op::Call {
                            kind, callee, args, ..
                        }) => {
                            if let Some(wcall) = ctx.arkui.wrapper_call(iid) {
                                if wcall.kind == ArkUiWrapperKind::StorageBacked
                                    || ctx.harvest.unsealed_wrappers.contains(&iid)
                                {
                                    return None;
                                }
                                accum_stack
                                    .last_mut()?
                                    .insert(ClosedProvItem::ArkUiWrapper(iid));
                                continue;
                            }
                            if let Some(raw_arg) = ctx.arkui.get_raw_object_arg(iid) {
                                steps.push(ClosedEvalStep::EnterVal { func, val: raw_arg });
                                continue;
                            }
                            if ctx.arkui.is_observed_decorator_call(iid)
                                && let [arg0] = args.as_slice()
                            {
                                steps.push(ClosedEvalStep::EnterVal { func, val: *arg0 });
                                continue;
                            }
                            match kind {
                                CallKind::New => {
                                    accum_stack.push(BTreeSet::new());
                                    steps.push(ClosedEvalStep::FinishCont {
                                        cont: ClosedEvalCont::NewCall,
                                    });
                                    steps.push(ClosedEvalStep::EnterVal { func, val: *callee });
                                }
                                CallKind::Super
                                | CallKind::SuperForwardAllArgs
                                | CallKind::SuperSpread => {
                                    let cidx = ctx
                                        .harvest
                                        .ctor_owner
                                        .get(func.index())
                                        .copied()
                                        .flatten()
                                        .or_else(|| {
                                            ctx.harvest
                                                .method_owner
                                                .get(func.index())
                                                .copied()
                                                .flatten()
                                                .map(|(c, _)| c)
                                        })?;
                                    if !ctx.classes.get(cidx as usize)?.ctor_chain_well_behaved {
                                        return None;
                                    }
                                    accum_stack
                                        .last_mut()?
                                        .insert(ClosedProvItem::ClassInstSubtree(cidx));
                                }
                                CallKind::Direct
                                | CallKind::Dynamic
                                | CallKind::SuperArrow
                                | CallKind::Apply => {
                                    if !ctx.arkui.is_indirect_callback_call(iid)
                                        && let Some(callees) = ctx.call_closed_callees.get(&iid)
                                    {
                                        if callees.is_empty() {
                                            return None;
                                        }
                                        let at_root = accum_stack.len() == 1;
                                        let top = accum_stack.last_mut()?;
                                        for &cf in callees {
                                            if ctx
                                                .harvest
                                                .func_ret_nullish_only
                                                .get(cf.index())
                                                .copied()
                                                .unwrap_or(false)
                                            {
                                                if at_root {
                                                    hit_clean_nullish = true;
                                                }
                                                continue;
                                            }
                                            let rp = ctx.func_ret_prov.get(cf.index())?.as_ref()?;
                                            top.extend(rp.iter().copied());
                                            if top.len() > MAX_CLOSED_PROV {
                                                return None;
                                            }
                                        }
                                    } else if let Some(wsite) = ctx.arkui.wrapper_method_call(iid)
                                        && wsite.op == WrapperMethodOp::Get
                                    {
                                        accum_stack.push(BTreeSet::new());
                                        steps.push(ClosedEvalStep::FinishCont {
                                            cont: ClosedEvalCont::WrapperGet,
                                        });
                                        steps.push(ClosedEvalStep::EnterVal {
                                            func,
                                            val: wsite.recv,
                                        });
                                    } else {
                                        return None;
                                    }
                                }
                                _ => return None,
                            }
                        }
                        _ => return None,
                    },
                }
            }
        }
    }
    None
}
