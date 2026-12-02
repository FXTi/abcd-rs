//! Topic-organized unit tests for Rung-2 `k=1` context-sensitive PTA.

pub(super) use super::*;
pub(super) use crate::callgraph::{CallEdgeKind, CallTargets};
pub(super) use crate::dataflow::heap::AllocSiteSet;
pub(super) use crate::dataflow::ifds::CallGraphOracle;
pub(super) use crate::testutil::*;
pub(super) use erek_ir::{
    BlockId, CallKind, ClassId, Const, FuncId, InstId, Modifiers, Module, Op, ValueDef, ValueId,
};

mod arkui_primitives;
mod classes_spread_and_escapes;
mod context_and_fields;
mod ctor_super_and_view_sdk;
mod dense_graph;
mod index_and_array_length;
mod lex_env;
mod ohos_sdk_and_storage;
mod polymorphic_this_filter;
mod root_slicing;
mod scaling_and_session;
mod wave10_corpus_xrays;
mod wave11_storage_enum_and_this_filter;
mod wave13_mega_storage;
mod wave17_dyn_import_carriers;
mod whole_app_sealing;

/// Run the engine with the default config over `m`.
fn run(m: &Module) -> PtaOutcome {
    let base = CallGraph::build(m);
    analyze(m, &base, &PtaConfig::default())
}

/// A STATIC callee helper (the vendored 0xF frame-slot default applies,
/// so argument binding is precise — the es2abc shape).
fn add_static_func(m: &mut Module, name: &str, formals: u16) -> (FuncId, Vec<ValueId>) {
    let f = add_func_named(m, name);
    m.func_mut(f).unwrap().modifiers = Modifiers::STATIC;
    // func, newTarget, this, then the formals (N66).
    let mut params = Vec::new();
    for i in 0..(3 + formals) {
        params.push(add_param(m, f, i));
    }
    (f, params)
}

/// Define + allocate a closure of `body` in block `b`.
fn closure_of(m: &mut Module, b: BlockId, body: FuncId) -> ValueId {
    let def = emit(
        m,
        b,
        Op::DefineFunc {
            env: erek_ir::EnvBase::Current,
            body,
            captures: vec![],
            length: 0,
        },
    );
    emit(m, b, Op::AllocClosure { func: def })
}

/// Emit a `NewLexEnv` with its result value wired (emit() asserts
/// has_result; NewLexEnv does produce the env).
fn new_lex_env(m: &mut Module, b: BlockId) -> InstId {
    emit(
        m,
        b,
        Op::NewLexEnv {
            parent: erek_ir::EnvBase::Current,
            num_vars: 1,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    InstId::new(m.insts.len() as u32 - 1)
}

fn add_record_fn(
    m: &mut Module,
    cid: ClassId,
    name: &str,
    formals: u16,
) -> (FuncId, BlockId, Vec<ValueId>) {
    let role = match name {
        "func_main_0" => erek_ir::FuncRole::ModuleInit,
        "<cctor>" => erek_ir::FuncRole::ClassStaticInit,
        _ => erek_ir::FuncRole::Normal,
    };
    let sym = m.sym.intern(name);
    let fid = FuncId::new(m.functions.len() as u32);
    let mut fd = erek_ir::FunctionData::new(cid, sym, erek_ir::FunctionKind::Function);
    fd.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
    fd.role = role;
    let bid = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(erek_ir::function::Block::default());
    fd.blocks.push(bid);
    let mut params = Vec::new();
    for i in 0..(3 + formals) {
        let vid = ValueId::new(m.values.len() as u32);
        m.values.push(erek_ir::function::Value {
            def: ValueDef::Param(i),
            ty: erek_ir::ty::Ty::Any,
        });
        fd.params.push(vid);
        params.push(vid);
    }
    m.functions.push(fd);
    m.classes[cid.index()].methods.push(fid);
    (fid, bid, params)
}
