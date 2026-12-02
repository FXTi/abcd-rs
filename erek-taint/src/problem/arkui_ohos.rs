//! OpenHarmony SDK lifecycle (`UIAbility`, `*ExtensionAbility`, `AbilityStage`)
//! & ArkUI (`ViewPU`, `AppStorage`, `LocalStorage`) identifier classification and
//! disjoint synthetic channel namespaces (`#97`, `#99`).

use std::collections::HashMap;

use erek_analysis::OhmUrl;
use erek_analysis::dataflow::heap::peel_movs;
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::module::ImportDecl;
use erek_ir::{CallKind, ClassId, Const, Module, Op, Sym, ValueDef, ValueId};

use crate::names::normalize_sdk_specifier;

use super::lex_env::{APP_STORAGE_SYM_TAG, LOCAL_STORAGE_SYM_TAG, PROVIDE_SYM_TAG};

/// Wildcard synthetic global symbol used strictly for dynamic (non-constant-string)
/// `this.addProvidedVar` / `this.initializeConsume` sites (`#97`, `#99`).
pub(super) const PROVIDE_ANY_SYM: Sym = Sym::new(PROVIDE_SYM_TAG | 0x1FFF_FFFF);

/// Wildcard synthetic global symbol for dynamic-key `AppStorage` accesses (`0xEFFF_FFFF`).
pub(super) const APP_STORAGE_ANY_SYM: Sym = Sym::new(APP_STORAGE_SYM_TAG | 0x0FFF_FFFF);

/// Wildcard synthetic global symbol for dynamic-key `LocalStorage` accesses (`0xFFFF_FFFF`).
pub(super) const LOCAL_STORAGE_ANY_SYM: Sym = Sym::new(LOCAL_STORAGE_SYM_TAG | 0x0FFF_FFFF);

/// Disjoint ArkUI reactive storage dictionary kind (`AppStorage` vs `LocalStorage`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum StorageChannel {
    /// Process-wide singleton `AppStorage` (`AppStorage.*`, `createStorageProp/Link`).
    App,
    /// Stage/page-scoped `LocalStorage` (`new LocalStorage`, `LocalStorage.*`,
    /// `this.storage.*`, `createLocalStorageProp/Link`).
    Local,
}

/// Classification of an unshadowed external SDK base class (`ViewPU` vs OHOS lifecycle).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum SdkBaseKind {
    /// Declarative ArkUI component base (`ViewPU`, `View`, `ViewV2`, `BaseCustomDialog`).
    ArkUiView,
    /// OpenHarmony Stage/FA Ability, `*ExtensionAbility`, or `AbilityStage`.
    OhosLifecycle,
}

/// Map an interned `@Provide` / `@Consume` alias symbol into the collision-free
/// synthetic [`PROVIDE_SYM_TAG`] namespace (`0xA000_0000..=0xBFFF_FFFE`).
#[inline]
pub(super) fn provide_sym(alias: Sym) -> Sym {
    let payload = (alias.index() as u32).min(0x1FFF_FFFE);
    Sym::new(PROVIDE_SYM_TAG | payload)
}

/// Whether `sym` belongs to the synthetic `@Provide` / `@Consume` global namespace
/// (`0xA000_0000..=0xBFFF_FFFF`, including [`PROVIDE_ANY_SYM`]).
#[inline]
pub(super) fn is_provide_sym(sym: Sym) -> bool {
    (sym.index() as u32 & 0xE000_0000) == PROVIDE_SYM_TAG
}

/// Map an interned storage key symbol into the collision-free synthetic namespace
/// for `channel` (`0xE000_0000..=0xEFFF_FFFE` for `AppStorage`,
/// `0xF000_0000..=0xFFFF_FFFE` for `LocalStorage`).
#[inline]
pub(super) fn storage_sym(channel: StorageChannel, key: Sym) -> Sym {
    let payload = (key.index() as u32).min(0x0FFF_FFFE);
    let tag = match channel {
        StorageChannel::App => APP_STORAGE_SYM_TAG,
        StorageChannel::Local => LOCAL_STORAGE_SYM_TAG,
    };
    Sym::new(tag | payload)
}

/// Return the dynamic-key wildcard symbol for `channel`.
#[inline]
pub(super) fn storage_any_sym(channel: StorageChannel) -> Sym {
    match channel {
        StorageChannel::App => APP_STORAGE_ANY_SYM,
        StorageChannel::Local => LOCAL_STORAGE_ANY_SYM,
    }
}

/// Resolve an optional constant storage key `Sym` into `channel`'s synthetic symbol
/// (falling back to [`storage_any_sym`] when dynamic).
#[inline]
pub(super) fn storage_sym_or_any(channel: StorageChannel, key: Option<Sym>) -> Sym {
    key.map_or_else(|| storage_any_sym(channel), |k| storage_sym(channel, k))
}

/// Whether `sym` belongs to the synthetic `AppStorage` namespace (`0xE000_0000..=0xEFFF_FFFF`).
#[inline]
pub(super) fn is_app_storage_sym(sym: Sym) -> bool {
    (sym.index() as u32 & 0xF000_0000) == APP_STORAGE_SYM_TAG
}

/// Whether `sym` belongs to the synthetic `LocalStorage` namespace (`0xF000_0000..=0xFFFF_FFFF`).
#[inline]
pub(super) fn is_local_storage_sym(sym: Sym) -> bool {
    (sym.index() as u32 & 0xF000_0000) == LOCAL_STORAGE_SYM_TAG
}

/// Whether `sym` belongs to either `AppStorage` or `LocalStorage` (`0xE000_0000..=0xFFFF_FFFF`).
#[inline]
pub(super) fn is_storage_sym(sym: Sym) -> bool {
    (sym.index() as u32 & 0xE000_0000) == APP_STORAGE_SYM_TAG
}

/// Whether synthetic channel global `gsym` matches a read of `want`.
#[inline]
pub(super) fn matches_channel_sym(want: Sym, gsym: Sym) -> bool {
    if want == PROVIDE_ANY_SYM {
        is_provide_sym(gsym)
    } else if is_provide_sym(want) {
        gsym == want || gsym == PROVIDE_ANY_SYM
    } else if want == APP_STORAGE_ANY_SYM {
        is_app_storage_sym(gsym)
    } else if is_app_storage_sym(want) {
        gsym == want || gsym == APP_STORAGE_ANY_SYM
    } else if want == LOCAL_STORAGE_ANY_SYM {
        is_local_storage_sym(gsym)
    } else if is_local_storage_sym(want) {
        gsym == want || gsym == LOCAL_STORAGE_ANY_SYM
    } else {
        false
    }
}

/// Peel `Op::Mov` and TDZ hole-guard pass-through ops iteratively (bounded, zero recursion).
#[inline]
pub(super) fn peel_movs_and_hole_checks(module: &Module, mut val: ValueId) -> ValueId {
    for _ in 0..32 {
        let pv = peel_movs(module, val);
        let Some(ValueDef::Inst(iid)) = module.value(pv).map(|v| v.def) else {
            return pv;
        };
        match module.inst(iid).map(|i| &i.op) {
            Some(
                Op::ThrowUndefinedIfHole { value, .. }
                | Op::ThrowUndefinedIfHoleWithName { value, .. },
            ) if *value != pv => {
                val = *value;
            }
            _ => return pv,
        }
    }
    peel_movs(module, val)
}

/// Whether `val` evaluates exclusively to nullish (`undefined`, `null`, `hole`) constants
/// across `Mov` and `Phi` edges (bounded iterative workstack).
pub(super) fn is_nullish_val(module: &Module, root: ValueId) -> bool {
    let mut stack = vec![root];
    let mut seen: Vec<ValueId> = Vec::new();
    let mut saw_leaf = false;
    while let Some(cur) = stack.pop() {
        let pv = peel_movs_and_hole_checks(module, cur);
        if seen.contains(&pv) {
            continue;
        }
        if seen.len() >= 16 {
            return false;
        }
        seen.push(pv);
        let Some(vinfo) = module.value(pv) else {
            return false;
        };
        match vinfo.def {
            ValueDef::Const(cid) => {
                if matches!(
                    module.consts.get(cid),
                    Some(Const::Hole | Const::Null | Const::LitNull(_) | Const::Undefined)
                ) {
                    saw_leaf = true;
                } else {
                    return false;
                }
            }
            ValueDef::Inst(iid) => match module.inst(iid).map(|i| &i.op) {
                Some(Op::LoadConst(cid))
                    if matches!(
                        module.consts.get(*cid),
                        Some(Const::Hole | Const::Null | Const::LitNull(_) | Const::Undefined)
                    ) =>
                {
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
            ValueDef::Param(_) | ValueDef::ExceptionParam(_) => return false,
        }
    }
    saw_leaf
}

#[inline]
pub(super) fn is_arkui_view_sdk_base_name(name: &str) -> bool {
    matches!(name, "ViewPU" | "View" | "ViewV2" | "BaseCustomDialog")
}

#[inline]
pub(super) fn is_ohos_lifecycle_sdk_base_name(name: &str) -> bool {
    matches!(
        name,
        "UIAbility"
            | "Ability"
            | "AbilityStage"
            | "ExtensionAbility"
            | "DataShareExtAbility"
            | "MediaControlExtensionAbility"
    ) || (name.len() > "ExtensionAbility".len() && name.ends_with("ExtensionAbility"))
}

/// Known OpenHarmony SDK base lifecycle hook names on `UIAbility`, `Ability`,
/// `AbilityStage`, and `*ExtensionAbility` prototypes (`super.<hook>(...)`).
#[inline]
pub(super) fn is_ohos_lifecycle_method_name(name: &str) -> bool {
    matches!(
        name,
        "onCreate"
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
            | "onCollaborate"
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
            | "onRequest"
            | "onConnect"
            | "onDisconnect"
            | "onDisconnectAsync"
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
            | "onStopExtension"
            | "onWorkStart"
            | "onWorkStop"
            | "onReceive"
            | "onBackup"
            | "onBackupEx"
            | "onRestore"
            | "onRestoreEx"
            | "onProcess"
            | "onRelease"
    )
}

#[inline]
pub(super) fn is_storage_bookkeeping_method_name(name: &str) -> bool {
    matches!(
        name,
        "has"
            | "Has"
            | "hasProp"
            | "HasProp"
            | "delete"
            | "Delete"
            | "clear"
            | "Clear"
            | "keys"
            | "Keys"
            | "size"
            | "Size"
            | "getShared"
            | "GetShared"
            | "IsMutable"
    )
}

#[inline]
pub(super) fn is_storage_api_prop_name(name: &str) -> bool {
    is_storage_bookkeeping_method_name(name)
        || matches!(
            name,
            "prototype"
                | "__proto__"
                | "constructor"
                | "get"
                | "Get"
                | "set"
                | "Set"
                | "setOrCreate"
                | "SetOrCreate"
                | "prop"
                | "Prop"
                | "link"
                | "Link"
                | "ref"
                | "Ref"
                | "setAndProp"
                | "SetAndProp"
                | "setAndLink"
                | "SetAndLink"
                | "subscribeToChangesOf"
                | "unsubscribeFromChangesOf"
                | "aboutToBeDeleted"
        )
}

#[inline]
fn match_sdk_base_name(name: &str) -> Option<SdkBaseKind> {
    if is_arkui_view_sdk_base_name(name) {
        Some(SdkBaseKind::ArkUiView)
    } else if is_ohos_lifecycle_sdk_base_name(name) {
        Some(SdkBaseKind::OhosLifecycle)
    } else {
        None
    }
}

#[inline]
fn is_external_sdk_specifier(raw_spec: &str) -> bool {
    if OhmUrl::is_sdk_specifier(raw_spec) {
        return true;
    }
    let norm = normalize_sdk_specifier(raw_spec);
    norm.starts_with("@ohos.")
        || norm.starts_with("@kit.")
        || norm.starts_with("@system.")
        || norm.starts_with("@arkts.")
        || norm.starts_with("@hms.")
}

fn import_decl_at(module: &Module, f_cid: ClassId, index: u32) -> Option<&ImportDecl> {
    let idx = index as usize;
    if let Some(esm) = module.class_es_module(f_cid) {
        esm.imports.get(idx)
    } else if module.classes.get(f_cid.index()).is_none_or(|cls| {
        cls.role.is_global() || module.sym.resolve(cls.descriptor) == Some("L_GLOBAL;")
    }) {
        module.imports.get(idx)
    } else {
        None
    }
}

/// Resolve `val` in record `f_cid` to an unshadowed external/global SDK base class
/// (`ArkUiView` or `OhosLifecycle`).
pub(super) fn resolve_sdk_base_kind(
    module: &Module,
    links: &ModuleLinkTable,
    global_stores: &HashMap<Sym, Vec<ValueId>>,
    f_cid: ClassId,
    val: ValueId,
) -> Option<SdkBaseKind> {
    let pv = peel_movs_and_hole_checks(module, val);
    let ValueDef::Inst(iid) = module.value(pv)?.def else {
        return None;
    };
    match &module.inst(iid)?.op {
        Op::TryGetGlobal { name: gname, .. } => {
            if global_stores.contains_key(gname) {
                return None;
            }
            module.sym.resolve(*gname).and_then(match_sdk_base_name)
        }
        Op::LoadProp { object, name } => {
            let leaf = module.sym.resolve(*name)?;
            let kind = match_sdk_base_name(leaf)?;
            let po = peel_movs_and_hole_checks(module, *object);
            let ValueDef::Inst(oiid) = module.value(po)?.def else {
                return None;
            };
            match &module.inst(oiid)?.op {
                Op::LoadGlobalObject => {
                    if global_stores.contains_key(name) {
                        return None;
                    }
                    Some(kind)
                }
                Op::GetModuleNamespace { index } => {
                    if links.namespace_target(f_cid, *index).is_some() {
                        return None;
                    }
                    if kind == SdkBaseKind::OhosLifecycle {
                        let spec_sym = links.namespace_external(f_cid, *index)?;
                        let raw_spec = module.sym.resolve(spec_sym)?;
                        if !is_external_sdk_specifier(raw_spec) {
                            return None;
                        }
                    }
                    Some(kind)
                }
                Op::LoadModuleVar { index, kind: mkind } if !mkind.is_local() => {
                    let ext = links.external_load(f_cid, *index)?;
                    if !ext.slots.is_empty() || !ext.namespace_classes.is_empty() {
                        return None;
                    }
                    if kind == SdkBaseKind::OhosLifecycle {
                        if ext.external_imports.is_empty() {
                            return None;
                        }
                        for &(spec_sym, _) in &ext.external_imports {
                            let raw_spec = module.sym.resolve(spec_sym)?;
                            if !is_external_sdk_specifier(raw_spec) {
                                return None;
                            }
                        }
                    }
                    Some(kind)
                }
                _ => None,
            }
        }
        Op::LoadModuleVar { index, kind } if !kind.is_local() => {
            let ext = links.external_load(f_cid, *index)?;
            if !ext.slots.is_empty() || !ext.namespace_classes.is_empty() {
                return None;
            }
            if !ext.external_imports.is_empty() {
                let mut agreed: Option<SdkBaseKind> = None;
                for &(spec_sym, imp_sym) in &ext.external_imports {
                    let raw_spec = module.sym.resolve(spec_sym).unwrap_or("");
                    let imp_str = module.sym.resolve(imp_sym).unwrap_or("");
                    let norm_spec = normalize_sdk_specifier(raw_spec);
                    let cand_kind = if imp_str != "default" && imp_str != "*" {
                        match_sdk_base_name(imp_str)
                    } else {
                        norm_spec
                            .rsplit('.')
                            .next()
                            .and_then(match_sdk_base_name)
                            .or_else(|| {
                                let imp = import_decl_at(module, f_cid, *index)?;
                                match imp {
                                    ImportDecl::Regular { local_name, .. } => module
                                        .sym
                                        .resolve(*local_name)
                                        .and_then(match_sdk_base_name),
                                    ImportDecl::Namespace { .. } => None,
                                }
                            })
                    }?;
                    if cand_kind == SdkBaseKind::OhosLifecycle
                        && !is_external_sdk_specifier(raw_spec)
                    {
                        return None;
                    }
                    if let Some(prev) = agreed {
                        if prev != cand_kind {
                            return None;
                        }
                    } else {
                        agreed = Some(cand_kind);
                    }
                }
                return agreed;
            }
            let imp = import_decl_at(module, f_cid, *index)?;
            let (sym, req_sym) = match imp {
                ImportDecl::Regular {
                    import_name,
                    local_name,
                    module_request,
                } => {
                    let s = if module.sym.resolve(*import_name) == Some("default") {
                        *local_name
                    } else {
                        *import_name
                    };
                    (s, *module_request)
                }
                ImportDecl::Namespace {
                    local_name,
                    module_request,
                } => (*local_name, *module_request),
            };
            let cand_kind = module.sym.resolve(sym).and_then(match_sdk_base_name)?;
            if cand_kind == SdkBaseKind::OhosLifecycle {
                let raw_spec = module.sym.resolve(req_sym)?;
                if !is_external_sdk_specifier(raw_spec) {
                    return None;
                }
            }
            Some(cand_kind)
        }
        _ => None,
    }
}

pub(super) fn member_call_recv_and_name(
    module: &Module,
    callee: ValueId,
    this: Option<ValueId>,
) -> Option<(ValueId, &str)> {
    let pcal = peel_movs_and_hole_checks(module, callee);
    let ValueDef::Inst(load_iid) = module.value(pcal)?.def else {
        return None;
    };
    let Op::LoadProp { object, name } = &module.inst(load_iid)?.op else {
        return None;
    };
    let po = peel_movs_and_hole_checks(module, *object);
    if this.is_some_and(|t| peel_movs_and_hole_checks(module, t) != po) {
        return None;
    }
    Some((po, module.sym.resolve(*name)?))
}

pub(super) fn is_plausible_view_this_recv(module: &Module, recv: ValueId) -> bool {
    let pv = peel_movs_and_hole_checks(module, recv);
    let Some(vinfo) = module.value(pv) else {
        return false;
    };
    match vinfo.def {
        ValueDef::Param(_) => true,
        ValueDef::Inst(iid) => matches!(
            module.inst(iid).map(|i| &i.op),
            Some(
                Op::Call {
                    kind: CallKind::Super
                        | CallKind::SuperForwardAllArgs
                        | CallKind::SuperSpread
                        | CallKind::SuperArrow,
                    ..
                } | Op::GetLexVar { .. }
                    | Op::Phi { .. }
            )
        ),
        ValueDef::Const(_) | ValueDef::ExceptionParam(_) => false,
    }
}

/// Recognize unshadowed ArkUI runtime globals / SDK imports (`AppStorage`,
/// `LocalStorage`, `ViewPU`, `Observed`, `SubscriberManager`, `Context`, `LazyForEach`).
///
/// Core ArkUI engine globals are shadowed only when `global_stores` records a
/// direct write to that symbol (`globalThis.LocalStorage = ...` / `TryStoreGlobal`),
/// not by unrelated dynamic property stores on `globalThis` (`#98`).
pub(super) fn is_sdk_storage_ident<'m>(
    module: &'m Module,
    links: &ModuleLinkTable,
    global_stores: &HashMap<Sym, Vec<ValueId>>,
    f_cid: ClassId,
    val: ValueId,
) -> Option<&'m str> {
    let pv = peel_movs_and_hole_checks(module, val);
    let ValueDef::Inst(iid) = module.value(pv)?.def else {
        return None;
    };
    let match_arkui_global = |sym: Sym| -> Option<&'m str> {
        match module.sym.resolve(sym) {
            Some(
                s @ ("AppStorage" | "LocalStorage" | "LazyForEach" | "ViewPU" | "ViewV2" | "View"
                | "BaseCustomDialog" | "Context" | "SubscriberManager" | "Observed"
                | "ObservedV2"),
            ) => Some(s),
            _ => None,
        }
    };
    match &module.inst(iid)?.op {
        Op::TryGetGlobal { name: gname, .. } => {
            if global_stores.contains_key(gname) {
                return None;
            }
            match_arkui_global(*gname)
        }
        Op::LoadProp { object, name } => {
            let po = peel_movs_and_hole_checks(module, *object);
            let ValueDef::Inst(oiid) = module.value(po)?.def else {
                return None;
            };
            match &module.inst(oiid)?.op {
                Op::LoadGlobalObject => {
                    if global_stores.contains_key(name) {
                        return None;
                    }
                    match_arkui_global(*name)
                }
                Op::GetModuleNamespace { index } => {
                    if links.namespace_target(f_cid, *index).is_some() {
                        return None;
                    }
                    match_arkui_global(*name)
                }
                Op::LoadModuleVar { index, kind: mkind } if !mkind.is_local() => {
                    let ext = links.external_load(f_cid, *index)?;
                    if !ext.slots.is_empty() || !ext.namespace_classes.is_empty() {
                        return None;
                    }
                    match_arkui_global(*name)
                }
                _ => None,
            }
        }
        Op::LoadModuleVar { index, kind } if !kind.is_local() => {
            let ext = links.external_load(f_cid, *index)?;
            if !ext.slots.is_empty() || !ext.namespace_classes.is_empty() {
                return None;
            }
            if !ext.external_imports.is_empty() {
                let mut agreed: Option<&'m str> = None;
                for &(_, imp_sym) in &ext.external_imports {
                    let cand = if module.sym.resolve(imp_sym) == Some("default") {
                        let imp = import_decl_at(module, f_cid, *index)?;
                        match imp {
                            ImportDecl::Regular { local_name, .. }
                            | ImportDecl::Namespace { local_name, .. } => {
                                match_arkui_global(*local_name)
                            }
                        }
                    } else {
                        match_arkui_global(imp_sym)
                    }?;
                    if let Some(prev) = agreed {
                        if prev != cand {
                            return None;
                        }
                    } else {
                        agreed = Some(cand);
                    }
                }
                return agreed;
            }
            let imp = import_decl_at(module, f_cid, *index)?;
            let sym = match imp {
                ImportDecl::Regular {
                    import_name,
                    local_name,
                    ..
                } => {
                    if module.sym.resolve(*import_name) == Some("default") {
                        *local_name
                    } else {
                        *import_name
                    }
                }
                ImportDecl::Namespace { local_name, .. } => *local_name,
            };
            match_arkui_global(sym)
        }
        _ => None,
    }
}

pub(super) fn is_observed_get_raw_object(
    module: &Module,
    links: &ModuleLinkTable,
    global_stores: &HashMap<Sym, Vec<ValueId>>,
    f_cid: ClassId,
    callee: ValueId,
) -> bool {
    let Some((po, "GetRawObject")) = member_call_recv_and_name(module, callee, None) else {
        return false;
    };
    let Some(ValueDef::Inst(oiid)) = module.value(po).map(|v| v.def) else {
        return false;
    };
    match module.inst(oiid).map(|i| &i.op) {
        Some(Op::TryGetGlobal { name: gname, .. }) => {
            !global_stores.contains_key(gname)
                && module.sym.resolve(*gname) == Some("ObservedObject")
        }
        Some(Op::LoadModuleVar { index, kind }) if !kind.is_local() => links
            .external_load(f_cid, *index)
            .is_some_and(|t| t.slots.is_empty() && t.namespace_classes.is_empty()),
        _ => false,
    }
}
