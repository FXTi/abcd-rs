//! OpenHarmony `UIAbility` / `ExtensionAbility` / `AbilityStage` / `@Entry` discovery,
//! JSON5 `module.json5` manifest parsing, and steady-state `while (*)` harness synthesis tests.

#![allow(
    dead_code,
    unused_imports,
    reason = "shared test harness helpers and re-exports across topic submodules"
)]

use erek_analysis::callgraph::CallGraph;
use erek_analysis::dataflow::ifds::CallGraphOracle;
use erek_analysis::dataflow::pta::{PtaConfig, Rung2AliasOracle, analyze};
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::module::{ClassData, FuncRole, FunctionKind, Modifiers};
use erek_ir::ty::Ty;
use erek_ir::verify::verify_module;
use erek_ir::{
    Block, BlockId, CallKind, ClassId, Const, FuncId, FunctionData, Inst, InstId, Module, Op,
    Value, ValueDef, ValueId,
};
use erek_model_ohos::lifecycle::resolve_heritage_name;
use erek_model_ohos::{
    DiscoveredComponent, OHOS_CHANNEL_CANARY_POLICY, OHOS_HARNESS_FUNC, OHOS_SPECIFIER_POLICY,
    OhosComponentKind, build_ohos_reactive_index, discover_components, parse_manifest_src_entries,
    plan_ohos_entry_model, synthesize_ohos_harness,
};
use std::sync::Arc;

fn const_method_ref_val(m: &mut Module, fid: FuncId) -> ValueId {
    let cid = m.consts.push(Const::method_ref(fid));
    let vid = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::Const(cid),
        ty: Ty::Any,
    });
    vid
}

fn emit_inst_void(m: &mut Module, b: BlockId, op: Op) -> InstId {
    let iid = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op,
        result: None,
        block: b,
        loc: None,
    });
    m.blocks[b.index()].insts.push(iid);
    iid
}

fn emit_inst_val(m: &mut Module, b: BlockId, op: Op) -> ValueId {
    let iid = InstId::new(m.insts.len() as u32);
    let vid = ValueId::new(m.values.len() as u32);
    m.insts.push(Inst {
        op,
        result: Some(vid),
        block: b,
        loc: None,
    });
    m.values.push(Value {
        def: ValueDef::Inst(iid),
        ty: Ty::Any,
    });
    m.blocks[b.index()].insts.push(iid);
    vid
}

fn synth_cloned(m: &Module, manifest_json: Option<&str>) -> Option<(Module, FuncId)> {
    let links = ModuleLinkTable::build_with_policy(m, None, OHOS_SPECIFIER_POLICY);
    let plan = plan_ohos_entry_model(m, &links, manifest_json);
    if !plan.needs_harness() {
        return None;
    }
    let mut aug = m.clone();
    let harness = synthesize_ohos_harness(&mut aug, &links, manifest_json);
    harness.func.map(|fid| (aug, fid))
}

struct EntryModelCompat {
    augmented_module: Option<Module>,
    harness_func: Option<FuncId>,
    entry_funcs: Vec<FuncId>,
    components: Vec<DiscoveredComponent>,
}

impl EntryModelCompat {
    fn build(m: &Module, manifest_json: Option<&str>) -> Self {
        let links = ModuleLinkTable::build_with_policy(m, None, OHOS_SPECIFIER_POLICY);
        let components = discover_components(m, &links, manifest_json);
        let plan = plan_ohos_entry_model(m, &links, manifest_json);
        if !plan.needs_harness() {
            let h = plan.into_noop_harness(m);
            return Self {
                augmented_module: None,
                harness_func: None,
                entry_funcs: h.entry_funcs,
                components,
            };
        }
        let mut aug = m.clone();
        let harness = plan.append(&mut aug);
        Self {
            augmented_module: Some(aug),
            harness_func: harness.func,
            entry_funcs: harness.entry_funcs,
            components,
        }
    }
}

fn add_fn(
    m: &mut Module,
    cid: ClassId,
    name: &str,
    kind: FunctionKind,
    total_params: u16,
) -> (FuncId, BlockId, Vec<ValueId>) {
    let role = match name {
        "func_main_0" => FuncRole::ModuleInit,
        "<cctor>" => FuncRole::ClassStaticInit,
        _ => FuncRole::Normal,
    };
    let sym = m.sym.intern(name);
    let fid = FuncId::new(m.functions.len() as u32);
    let mut fd = FunctionData::new(cid, sym, kind);
    fd.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
    fd.role = role;
    let bid = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    fd.blocks.push(bid);
    let mut params = Vec::new();
    for i in 0..total_params {
        let vid = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::Param(i),
            ty: Ty::Any,
        });
        fd.params.push(vid);
        params.push(vid);
    }
    m.functions.push(fd);
    m.classes[cid.index()].methods.push(fid);
    (fid, bid, params)
}

#[path = "lifecycle_suite/discovery_and_manifest.rs"]
mod discovery_and_manifest;
#[path = "lifecycle_suite/harness_and_pta.rs"]
mod harness_and_pta;
