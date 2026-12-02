//! OpenHarmony ArkTS / ArkUI declarative decompiler extension (`ArkUiDecompileExtension`)
//! and OHMUrl `--split-modules` (`OHOS_SPLIT_POLICY`) integration tests.

#![cfg(feature = "decompile")]
#![allow(
    dead_code,
    unused_imports,
    reason = "shared test harness helpers and re-exports across topic submodules"
)]

pub(crate) use erek_decompile::emit::{EmitOptions, decompile_module, decompile_module_to_writer};
pub(crate) use erek_decompile::split::{
    SplitDecompiledModule, SplitFile, SplitFileKind, decompile_module_split,
    decompile_module_split_each, normalize_record_path_with_policy,
};
pub(crate) use erek_ir::consts::Const;
pub(crate) use erek_ir::function::{Block, FunctionData, Inst, Loc, Value};
pub(crate) use erek_ir::id::{BlockId, ClassId, ConstId, FuncId, InstId, ValueId};
pub(crate) use erek_ir::module::{
    ClassData, ClassRole, EsModule, ExportDecl, FieldData, FuncRole, FunctionKind, ImportDecl,
    Modifiers, Module, ModuleRecord, ModuleRecordKind, ModuleRequest,
};
pub(crate) use erek_ir::op::{BinOp, CallKind, CmpOp, DefineClassData, ModuleVarKind, Op, UnOp};
pub(crate) use erek_ir::ty::Ty;
pub(crate) use erek_ir::{Edge, EdgeKind, Sym, ValueDef};
pub(crate) use erek_model_ohos::decompile::{
    OHOS_SPLIT_POLICY, arkui_emit_options, arkui_extension,
};

pub(crate) fn ohos_normalize_record_path(
    raw_desc: &str,
    is_json: bool,
    default_ext: &str,
) -> Option<String> {
    normalize_record_path_with_policy(raw_desc, is_json, default_ext, &OHOS_SPLIT_POLICY)
}

pub(crate) fn with_ohos_split_policy(opts: &EmitOptions) -> EmitOptions {
    let mut out = opts.clone();
    if out.split_policy.is_none() {
        out.split_policy = Some(OHOS_SPLIT_POLICY);
    }
    out
}

pub(crate) fn ohos_decompile_module_split(
    module: &Module,
    opts: &EmitOptions,
) -> SplitDecompiledModule {
    let ohos_opts = with_ohos_split_policy(opts);
    decompile_module_split(module, &ohos_opts)
}

pub(crate) fn ohos_decompile_module_split_each<E>(
    module: &Module,
    opts: &EmitOptions,
    on_file: impl FnMut(SplitFile) -> Result<(), E>,
) -> Result<erek_decompile::emit::DecompileStats, E> {
    let ohos_opts = with_ohos_split_policy(opts);
    decompile_module_split_each(module, &ohos_opts, on_file)
}

pub(crate) fn add_record_class(m: &mut Module, desc: &str) -> ClassId {
    let cid = ClassId::new(m.classes.len() as u32);
    let sym = m.sym.intern(desc);
    m.classes.push(ClassData::new(sym, sym));
    cid
}

pub(crate) fn add_fn_in_class(
    m: &mut Module,
    cid: ClassId,
    name: &str,
    kind: FunctionKind,
) -> FuncId {
    let sym = m.sym.intern(name);
    let fid = FuncId::new(m.functions.len() as u32);
    let mut fd = FunctionData::new(cid, sym, kind);
    fd.modifiers |= erek_ir::Modifiers::STATIC;
    m.functions.push(fd);
    m.classes[cid.index()].methods.push(fid);
    let bid = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    m.func_mut(fid).unwrap().blocks.push(bid);
    for _ in 0..3 {
        add_param(m, fid);
    }
    fid
}

pub(crate) fn add_param(m: &mut Module, fid: FuncId) -> ValueId {
    let idx = m.func(fid).unwrap().params.len() as u16;
    let vid = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::Param(idx),
        ty: Ty::Any,
    });
    m.func_mut(fid).unwrap().params.push(vid);
    vid
}

pub(crate) fn add_block(m: &mut Module, fid: FuncId) -> BlockId {
    let bid = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    m.func_mut(fid).unwrap().blocks.push(bid);
    bid
}

pub(crate) fn entry_of(m: &Module, fid: FuncId) -> BlockId {
    m.func(fid).unwrap().blocks[0]
}

pub(crate) fn emit_val(m: &mut Module, b: BlockId, op: Op) -> ValueId {
    assert!(op.has_result(), "{op:?} has no result");
    let iid = erek_ir::InstId::new(m.insts.len() as u32);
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
    m.block_mut(b).unwrap().insts.push(iid);
    vid
}

pub(crate) fn emit_void(m: &mut Module, b: BlockId, op: Op) {
    assert!(!op.has_result(), "{op:?} has a result");
    let iid = erek_ir::InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op,
        result: None,
        block: b,
        loc: None,
    });
    m.block_mut(b).unwrap().insts.push(iid);
}

pub(crate) fn load_str(m: &mut Module, b: BlockId, s: &str) -> ValueId {
    let sym = m.sym.intern(s);
    let cid = m.consts.push(Const::String(sym));
    emit_val(m, b, Op::LoadConst(cid))
}

pub(crate) fn load_num(m: &mut Module, b: BlockId, x: f64) -> ValueId {
    let cid = m.consts.push(Const::number(x));
    emit_val(m, b, Op::LoadConst(cid))
}

pub(crate) fn load_bool(m: &mut Module, b: BlockId, v: bool) -> ValueId {
    let cid = m.consts.push(Const::Bool(v));
    emit_val(m, b, Op::LoadConst(cid))
}

pub(crate) fn try_global(m: &mut Module, b: BlockId, name: &str) -> ValueId {
    let sym = m.sym.intern(name);
    let undef_cid = m.consts.push(Const::Undefined);
    let default = emit_val(m, b, Op::LoadConst(undef_cid));
    emit_val(
        m,
        b,
        Op::TryGetGlobal {
            name: sym,
            default: Some(default),
        },
    )
}

// ── Phase 2: Path normalization & `--split-modules` ───────────────────────

#[path = "decompile_suite/common.rs"]
mod dec_common;

#[path = "decompile_suite/arkui_regressions.rs"]
mod arkui_regressions;
#[path = "decompile_suite/arkui_struct_and_ui.rs"]
mod arkui_struct_and_ui;
#[path = "decompile_suite/split_and_ohmurl.rs"]
mod split_and_ohmurl;
