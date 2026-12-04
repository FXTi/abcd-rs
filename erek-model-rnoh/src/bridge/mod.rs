//! Bidirectional React Native for OpenHarmony (`RNOH`) bridge surface
//! extraction across `.abc` ArkTS and `.hbc` React Native JS IR (`ADR-26` §3, `#111`).

mod arkts;
mod rn;

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use erek_analysis::dataflow::{const_string_sym, peel_movs};
use erek_ir::consts::Const;
use erek_ir::function::ValueDef;
use erek_ir::id::{BlockId, FuncId, InstId, Sym, ValueId};
use erek_ir::module::Module;
use erek_ir::op::Op;

pub use self::arkts::{extract_arkts_bridge_surface, extract_arkts_bridge_surface_in_range};
pub use self::rn::{extract_rn_bridge_surface, extract_rn_bridge_surface_in_range};

/// Discovered ArkTS `TurboModule` / `UITurboModule` implementation class.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArkTsTurboModule {
    /// Source or descriptor class name (`"BridgeLauncherTurboModule"`, …).
    pub class_name: String,
    /// Sorted unique bridge module names exposed to JS (`["BridgeLauncher", "BridgeLauncherTurboModule"]`).
    pub registered_names: Vec<String>,
    /// Class constructor [`FuncId`], when present in the module function table.
    pub ctor: Option<FuncId>,
    /// Deterministic map from non-constructor method name to target [`FuncId`]s.
    pub methods: BTreeMap<String, Vec<FuncId>>,
}

/// Discovered ArkTS `rnInstance.emitDeviceEvent("<evt>", payload)` call site.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArkTsDeviceEventEmit {
    /// Enclosing function.
    pub func: FuncId,
    /// Enclosing basic block.
    pub block: BlockId,
    /// Call instruction.
    pub inst: InstId,
    /// Statically resolved event channel name, when constant.
    pub event_name: Option<String>,
    /// Payload SSA operand (`args[1]`).
    pub payload: ValueId,
}

/// Discovered ArkTS `rnInstance.callRNFunction("<rnMod>", "<fn>", args)` call site.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArkTsRnFunctionCall {
    /// Enclosing function.
    pub func: FuncId,
    /// Enclosing basic block.
    pub block: BlockId,
    /// Call instruction.
    pub inst: InstId,
    /// Statically resolved JS callable module name (`"RCTDeviceEventEmitter"`, …).
    pub rn_module: Option<String>,
    /// Statically resolved JS method name (`"emit"`, …).
    pub rn_func: Option<String>,
    /// Arguments array/payload operand (`args[2]`), when present.
    pub args_val: Option<ValueId>,
}

/// Complete extracted ArkTS RNOH bridge surface.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ArkTsBridgeSurface {
    /// Discovered `TurboModule` classes in deterministic order.
    pub turbo_modules: Vec<ArkTsTurboModule>,
    /// Discovered `*.emitDeviceEvent(event, payload)` call sites.
    pub device_event_emits: Vec<ArkTsDeviceEventEmit>,
    /// Discovered `*.callRNFunction(module, fn, args)` call sites.
    pub rn_function_calls: Vec<ArkTsRnFunctionCall>,
}

/// Discovered RN JS `TurboModuleRegistry.get*("<Mod>")`, `__turboModuleProxy("<Mod>")`,
/// or `NativeModules.<Mod>` lookup site.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RnTurboModuleSite {
    /// Enclosing function.
    pub func: FuncId,
    /// Enclosing basic block.
    pub block: BlockId,
    /// Lookup `Op::Call` or `Op::LoadProp` instruction whose result holds the module proxy.
    pub inst: InstId,
    /// Requested native TurboModule name.
    pub module_name: String,
}

/// Discovered RN JS `DeviceEventEmitter.addListener` / `NativeEventEmitter.addListener` site.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RnEventListenerSite {
    /// Enclosing function.
    pub func: FuncId,
    /// Enclosing basic block.
    pub block: BlockId,
    /// Registration call instruction.
    pub inst: InstId,
    /// Statically resolved event channel name, when constant.
    pub event_name: Option<String>,
    /// Listener callback SSA operand (`args[1]`).
    pub callback: ValueId,
    /// `true` when registered on `DeviceEventEmitter` / `RCTDeviceEventEmitter`
    /// (as opposed to `NativeEventEmitter`).
    pub is_device_emitter: bool,
}

/// Discovered RN JS `DeviceEventEmitter.emit("<evt>", payload)` site.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RnEventEmitSite {
    /// Enclosing function.
    pub func: FuncId,
    /// Enclosing basic block.
    pub block: BlockId,
    /// Emission call instruction.
    pub inst: InstId,
    /// Statically resolved event channel name, when constant.
    pub event_name: Option<String>,
    /// Payload SSA operand (`args[1]`).
    pub payload: ValueId,
}

/// Complete extracted React Native JS RNOH bridge surface.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RnBridgeSurface {
    /// `TurboModuleRegistry.get` / `getEnforcing` / `__turboModuleProxy` call sites.
    pub turbo_module_calls: Vec<RnTurboModuleSite>,
    /// `NativeModules.<Mod>` property-load sites.
    pub native_module_loads: Vec<RnTurboModuleSite>,
    /// Dynamic-argument `TurboModuleRegistry.get*` / `__turboModuleProxy` / `NativeModules[k]` sites.
    pub dynamic_turbo_module_calls: Vec<InstId>,
    /// `DeviceEventEmitter` / `RCTDeviceEventEmitter` / `NativeEventEmitter` `.addListener` sites.
    pub event_listeners: Vec<RnEventListenerSite>,
    /// `DeviceEventEmitter` / `RCTDeviceEventEmitter` `.emit` sites.
    pub event_emits: Vec<RnEventEmitSite>,
}

pub(crate) fn sym_str(module: &Module, sym: Sym) -> &str {
    module.sym.resolve(sym).unwrap_or("")
}

pub(crate) fn const_string_of(module: &Module, val: ValueId) -> Option<String> {
    let root = peel_movs(module, val);
    let cid = match module.value(root)?.def {
        ValueDef::Const(c) => c,
        ValueDef::Inst(iid) => match &module.inst(iid)?.op {
            Op::LoadConst(c) => *c,
            _ => return None,
        },
        ValueDef::Param(_) | ValueDef::ExceptionParam(_) => return None,
    };
    match module.consts.get(cid) {
        Some(Const::String(s)) => Some(sym_str(module, *s).to_owned()),
        _ => None,
    }
}

pub(crate) fn peel_closure_func(module: &Module, mut val: ValueId) -> Option<FuncId> {
    let mut visited = BTreeSet::new();
    while visited.insert(val) {
        match module.value(val)?.def {
            ValueDef::Const(c) => match module.consts.get(c) {
                Some(Const::MethodRef { func, .. }) => return Some(*func),
                _ => return None,
            },
            ValueDef::Inst(iid) => match &module.inst(iid)?.op {
                Op::Mov { src }
                | Op::AllocClosure { func: src }
                | Op::DefineMethod { func: src, .. } => val = *src,
                Op::DefineFunc { body, .. } => return Some(*body),
                Op::LoadConst(c) => match module.consts.get(*c) {
                    Some(Const::MethodRef { func, .. }) => return Some(*func),
                    _ => return None,
                },
                _ => return None,
            },
            ValueDef::Param(_) | ValueDef::ExceptionParam(_) => return None,
        }
    }
    None
}

pub(crate) fn clamped_func_range(module: &Module, range: Range<usize>) -> Range<usize> {
    let end = range.end.min(module.functions.len());
    let start = range.start.min(end);
    start..end
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RnFunctionEmitInfo {
    pub event_name: Option<String>,
    pub event_sym: Option<Sym>,
    pub direct_payload: Option<ValueId>,
    pub dom_direct_payload: Option<ValueId>,
    pub args_val: ValueId,
}

pub(crate) fn const_u32_of(module: &Module, val: ValueId) -> Option<u32> {
    let root = peel_movs(module, val);
    let cid = match module.value(root)?.def {
        ValueDef::Const(c) => c,
        ValueDef::Inst(iid) => match &module.inst(iid)?.op {
            Op::LoadConst(c) => *c,
            _ => return None,
        },
        ValueDef::Param(_) | ValueDef::ExceptionParam(_) => return None,
    };
    match module.consts.get(cid)? {
        Const::Int8(v) => Some(u32::from(*v)),
        Const::Int32(v) => Some(*v),
        Const::Int64(v) => u32::try_from(*v).ok(),
        Const::UInt64(v) => u32::try_from(*v).ok(),
        Const::Float32(bits) => {
            let f = f32::from_bits(*bits);
            (f.is_finite() && f >= 0.0 && f.fract() == 0.0 && f <= u32::MAX as f32)
                .then_some(f as u32)
        }
        Const::Number(bits) => {
            let f = f64::from_bits(*bits);
            (f.is_finite() && f >= 0.0 && f.fract() == 0.0 && f <= f64::from(u32::MAX))
                .then_some(f as u32)
        }
        Const::String(sym) => sym_str(module, *sym).parse::<u32>().ok(),
        _ => None,
    }
}

pub(crate) fn extract_rn_function_emit_info(
    module: &Module,
    rcall: &ArkTsRnFunctionCall,
) -> Option<RnFunctionEmitInfo> {
    if !matches!(
        rcall.rn_module.as_deref(),
        Some("RCTDeviceEventEmitter" | "DeviceEventEmitter")
    ) || rcall.rn_func.as_deref() != Some("emit")
    {
        return None;
    }
    let args_val = rcall.args_val?;
    let arr_root = peel_movs(module, args_val);
    let mut event_name: Option<String> = None;
    let mut event_sym: Option<Sym> = None;

    if let Some(ValueDef::Inst(alloc_iid)) = module.value(arr_root).map(|v| v.def)
        && let Some(Op::AllocArray {
            shape: Some(shape_cid),
        }) = module.inst(alloc_iid).map(|i| &i.op)
        && let Some(Const::ArrayLiteral(items)) = module.consts.get(*shape_cid)
        && let Some(&first_cid) = items.first()
        && let Some(Const::String(sym)) = module.consts.get(first_cid)
    {
        let s = sym_str(module, *sym);
        if !s.is_empty() {
            event_sym = Some(*sym);
            event_name = Some(s.to_owned());
        }
    }

    let mut direct_payload: Option<ValueId> = None;
    let mut same_block_before_idx1: Option<ValueId> = None;
    let mut non_dom_idx1_store = false;

    if let Some(fd) = module.func(rcall.func) {
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            let mut seen_rcall = false;
            for &iid in &bb.insts {
                if iid == rcall.inst {
                    seen_rcall = true;
                    continue;
                }
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                let elem_store = match &inst.op {
                    Op::StoreOwnPropIdx {
                        object,
                        index,
                        value,
                        ..
                    }
                    | Op::StorePropIdx {
                        object,
                        index,
                        value,
                    }
                    | Op::StoreOwnPropDyn {
                        object,
                        key: index,
                        value,
                        ..
                    }
                    | Op::StorePropDyn {
                        object,
                        key: index,
                        value,
                    } if peel_movs(module, *object) == arr_root => {
                        const_u32_of(module, *index).map(|idx| (idx, *value))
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
                    } if peel_movs(module, *object) == arr_root => sym_str(module, *name)
                        .parse::<u32>()
                        .ok()
                        .map(|idx| (idx, *value)),
                    _ => None,
                };
                match elem_store {
                    Some((0, val)) => {
                        if let Some(s) = const_string_of(module, val)
                            && !s.is_empty()
                        {
                            event_sym = const_string_sym(module, val);
                            event_name = Some(s);
                        }
                    }
                    Some((1, val)) => {
                        direct_payload = Some(val);
                        if b == rcall.block && !seen_rcall {
                            same_block_before_idx1 = Some(val);
                        } else {
                            non_dom_idx1_store = true;
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    let dom_direct_payload = if non_dom_idx1_store {
        None
    } else {
        same_block_before_idx1
    };

    Some(RnFunctionEmitInfo {
        event_name,
        event_sym,
        direct_payload,
        dom_direct_payload,
        args_val,
    })
}
