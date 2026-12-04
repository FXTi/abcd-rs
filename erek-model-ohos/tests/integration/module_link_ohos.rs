//! OpenHarmony OHMUrl, `.ohpm`, CJS/Metro, and multi-record ESM module-link test suites.

#![allow(
    dead_code,
    unused_imports,
    reason = "shared test harness helpers and re-exports across topic submodules"
)]

//! Unit tests for cross-record ES module linking and IR module merging.

use erek_analysis::module_link::{
    ModuleLinkTable, ModuleSlotRef, merge_ir_modules_owned_with_policy,
    merge_ir_modules_with_policy,
};
use erek_ir::*;
use erek_model_ohos::OHOS_SPECIFIER_POLICY;

fn merge_ir_modules(inputs: &[(&str, &Module)]) -> Module {
    merge_ir_modules_with_policy(inputs, OHOS_SPECIFIER_POLICY)
}
fn merge_ir_modules_owned<I, S>(inputs: I) -> Module
where
    I: IntoIterator<Item = (S, Module)>,
    S: AsRef<str>,
{
    merge_ir_modules_owned_with_policy(inputs, OHOS_SPECIFIER_POLICY)
}
fn parse_normalized_ohmurl(s: &str) -> Option<(&str, &str, &str)> {
    (OHOS_SPECIFIER_POLICY.normalized_bundle_parts)(s)
}
use erek_analysis::callgraph::CallGraph;
use erek_analysis::dataflow::Rung1AliasOracle;
use erek_analysis::dataflow::ifds::CallGraphOracle;
use erek_analysis::dataflow::pta::{PtaConfig, Rung2AliasOracle, analyze};
use erek_ir::ValueDef;
use erek_ir::function::{Block, Catch, FunctionData, Inst, TryRegion, Value};
use erek_ir::module::{FieldData, FunctionKind, Modifiers, ModuleRequest};
use erek_ir::op::{CallKind, ModuleVarKind};
use erek_ir::ty::{StaticTy, Ty};
use erek_ir::verify::verify_module;

fn set_esm_record(m: &mut Module, cid: ClassId, esm: EsModule) {
    let rec_name = m.classes[cid.index()].name;
    m.classes[cid.index()].role = ClassRole::ModuleRecord;
    m.add_module_record(ModuleRecord {
        name: rec_name,
        owner_class: Some(cid),
        entry_func: None,
        kind: ModuleRecordKind::Esm(esm),
    });
}

fn push_fn_with_params(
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
    let nsym = m.sym.intern(name);
    let fid = FuncId::new(m.functions.len() as u32);
    let mut fd = FunctionData::new(cid, nsym, kind);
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

fn emit_val(m: &mut Module, b: BlockId, op: Op) -> (InstId, ValueId) {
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
    (iid, vid)
}

fn emit_void(m: &mut Module, b: BlockId, op: Op) -> InstId {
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

#[path = "module_link_suite/cjs_and_dyn_import.rs"]
mod cjs_and_dyn_import;
#[path = "module_link_suite/esm_and_merges.rs"]
mod esm_and_merges;
#[path = "module_link_suite/ohmurl_and_ohpm.rs"]
mod ohmurl_and_ohpm;
