//! Shared programmatic `erek_ir::Module` builder helpers for `erek-model-rn`
//! L1 integration tests (zero binary blobs, 100% `verify_module`-validated).

#![allow(
    dead_code,
    reason = "shared test builder methods used selectively across integration suites"
)]

use erek_ir::consts::{Const, LitMethodKind};
use erek_ir::frame::FrameAbi;
use erek_ir::function::{Block, FunctionData, Inst, Value, ValueDef};
use erek_ir::id::{BlockId, ClassId, ConstId, FuncId, InstId, Sym, ValueId};
use erek_ir::module::{
    ClassData, ClassRole, EsModule, ExportDecl, FuncRole, FunctionKind, ImportDecl, Module,
    ModuleRecord, ModuleRecordKind, ModuleRequest,
};
use erek_ir::op::{CallKind, DefineClassData, EnvBase, LexEnvKind, ModuleVarKind, Op};
use erek_ir::ty::Ty;

pub struct IrTestBuilder {
    pub module: Module,
    pub global_cid: ClassId,
}

impl IrTestBuilder {
    pub fn new() -> Self {
        let mut module = Module::new();
        let desc = module.sym.intern("L_GLOBAL;");
        let name = module.sym.intern("_GLOBAL");
        let mut cls = ClassData::new(desc, name);
        cls.role = ClassRole::Global;
        let global_cid = ClassId::new(0);
        module.classes.push(cls);
        Self { module, global_cid }
    }

    pub fn intern(&mut self, s: &str) -> Sym {
        self.module.sym.intern(s)
    }

    pub fn add_esm_class(&mut self, rel_path: &str) -> ClassId {
        let desc_s = format!("L{rel_path};");
        let desc = self.module.sym.intern(&desc_s);
        let name = self.module.sym.intern(rel_path);
        let mut cls = ClassData::new(desc, name);
        cls.role = ClassRole::ModuleRecord;
        let cid = ClassId::new(self.module.classes.len() as u32);
        self.module.classes.push(cls);
        cid
    }

    pub fn attach_esm_record(
        &mut self,
        cid: ClassId,
        name_str: &str,
        entry_func: FuncId,
        imports: &[(&str, &str, &str)],
        local_exports: &[(&str, &str)],
    ) {
        let name = self.module.sym.intern(name_str);
        let mut esm = EsModule::default();
        for &(local, import_name, req) in imports {
            let req_sym = self.module.sym.intern(req);
            if !esm.module_requests.iter().any(|r| r.specifier == req_sym) {
                esm.module_requests.push(ModuleRequest {
                    specifier: req_sym,
                    lazy: false,
                });
            }
            esm.imports.push(ImportDecl::Regular {
                local_name: self.module.sym.intern(local),
                import_name: self.module.sym.intern(import_name),
                module_request: req_sym,
            });
        }
        for &(local, export_name) in local_exports {
            esm.exports.push(ExportDecl::Local {
                local_name: self.module.sym.intern(local),
                export_name: self.module.sym.intern(export_name),
            });
        }
        self.module.add_module_record(ModuleRecord {
            name,
            owner_class: Some(cid),
            entry_func: Some(entry_func),
            kind: ModuleRecordKind::Esm(esm),
        });
    }

    pub fn add_func(
        &mut self,
        cid: ClassId,
        name: &str,
        kind: FunctionKind,
        role: FuncRole,
        abi: FrameAbi,
        formal_count: usize,
    ) -> (FuncId, BlockId, Vec<ValueId>) {
        let sym = self.module.sym.intern(name);
        let fid = FuncId::new(self.module.functions.len() as u32);
        let mut fd = FunctionData::new(cid, sym, kind);
        fd.role = role;
        fd.frame_abi = abi;

        let hidden = match abi {
            FrameAbi::HERMES_DEFAULT => 1usize,
            _ => 3usize,
        };
        let total_params = hidden + formal_count;
        let mut params = Vec::with_capacity(total_params);
        for i in 0..total_params {
            let vid = ValueId::new(self.module.values.len() as u32);
            self.module.values.push(Value {
                def: ValueDef::Param(i as u16),
                ty: Ty::Any,
            });
            params.push(vid);
        }
        fd.params.clone_from(&params);

        let bid = BlockId::new(self.module.blocks.len() as u32);
        self.module.blocks.push(Block {
            preds: Vec::new(),
            insts: Vec::new(),
        });
        fd.blocks.push(bid);

        self.module.functions.push(fd);
        self.module.classes[cid.index()].methods.push(fid);
        (fid, bid, params)
    }

    pub fn emit_val(&mut self, block: BlockId, op: Op) -> (InstId, ValueId) {
        let iid = InstId::new(self.module.insts.len() as u32);
        let vid = ValueId::new(self.module.values.len() as u32);
        self.module.values.push(Value {
            def: ValueDef::Inst(iid),
            ty: Ty::Any,
        });
        self.module.insts.push(Inst {
            op,
            result: Some(vid),
            block,
            loc: None,
        });
        self.module.blocks[block.index()].insts.push(iid);
        (iid, vid)
    }

    pub fn emit_void(&mut self, block: BlockId, op: Op) -> InstId {
        let iid = InstId::new(self.module.insts.len() as u32);
        self.module.insts.push(Inst {
            op,
            result: None,
            block,
            loc: None,
        });
        self.module.blocks[block.index()].insts.push(iid);
        iid
    }

    pub fn const_undef(&mut self, block: BlockId) -> ValueId {
        let cid = self.module.consts.intern(Const::Undefined);
        self.emit_val(block, Op::LoadConst(cid)).1
    }

    pub fn const_i32(&mut self, block: BlockId, n: u32) -> ValueId {
        let cid = self.module.consts.intern(Const::Int32(n));
        self.emit_val(block, Op::LoadConst(cid)).1
    }

    pub fn const_str(&mut self, block: BlockId, s: &str) -> ValueId {
        let sym = self.module.sym.intern(s);
        let cid = self.module.consts.intern(Const::String(sym));
        self.emit_val(block, Op::LoadConst(cid)).1
    }

    pub fn const_u32_array(&mut self, block: BlockId, elems: &[u32]) -> ValueId {
        let items: Vec<ConstId> = elems
            .iter()
            .map(|&n| self.module.consts.intern(Const::Int32(n)))
            .collect();
        let shape = self.module.consts.push(Const::ArrayLiteral(items));
        self.emit_val(block, Op::AllocArray { shape: Some(shape) })
            .1
    }

    pub fn empty_object(&mut self, block: BlockId) -> ValueId {
        let shape = self.module.consts.push(Const::ObjectLiteral {
            keys: Vec::new(),
            values: Vec::new(),
        });
        self.emit_val(block, Op::AllocObject { shape }).1
    }

    pub fn get_global(&mut self, block: BlockId, name: &str) -> ValueId {
        let undef = self.const_undef(block);
        let sym = self.module.sym.intern(name);
        self.emit_val(
            block,
            Op::TryGetGlobal {
                name: sym,
                default: Some(undef),
            },
        )
        .1
    }

    pub fn load_prop(&mut self, block: BlockId, obj: ValueId, prop: &str) -> ValueId {
        let sym = self.module.sym.intern(prop);
        self.emit_val(
            block,
            Op::LoadProp {
                object: obj,
                name: sym,
            },
        )
        .1
    }

    pub fn load_idx(&mut self, block: BlockId, obj: ValueId, idx: u32) -> ValueId {
        let idx_v = self.const_i32(block, idx);
        self.emit_val(
            block,
            Op::LoadPropIdx {
                object: obj,
                index: idx_v,
            },
        )
        .1
    }

    pub fn store_prop(&mut self, block: BlockId, obj: ValueId, prop: &str, val: ValueId) {
        let sym = self.module.sym.intern(prop);
        self.emit_void(
            block,
            Op::StoreProp {
                object: obj,
                name: sym,
                value: val,
            },
        );
    }

    pub fn store_idx(&mut self, block: BlockId, obj: ValueId, idx: u32, val: ValueId) {
        let idx_v = self.const_i32(block, idx);
        self.emit_void(
            block,
            Op::StorePropIdx {
                object: obj,
                index: idx_v,
                value: val,
            },
        );
    }

    pub fn define_func(&mut self, block: BlockId, body: FuncId, length: u16) -> ValueId {
        self.emit_val(
            block,
            Op::DefineFunc {
                body,
                env: EnvBase::Current,
                captures: Vec::new(),
                length,
            },
        )
        .1
    }

    pub fn define_class(
        &mut self,
        block: BlockId,
        ctor: FuncId,
        heritage: Option<ValueId>,
        methods: &[(&str, FuncId)],
    ) -> ValueId {
        let mut items = Vec::with_capacity(methods.len() * 2);
        for &(mname, mfid) in methods {
            let s = self.module.sym.intern(mname);
            items.push(self.module.consts.intern(Const::String(s)));
            items.push(self.module.consts.intern(Const::MethodRef {
                func: mfid,
                kind: LitMethodKind::Method,
            }));
        }
        let members = self.module.consts.push(Const::ArrayLiteral(items));
        self.emit_val(
            block,
            Op::DefineClass(Box::new(DefineClassData {
                ctor,
                heritage,
                members,
                member_attrs: Vec::new(),
                count: 0,
            })),
        )
        .1
    }

    pub fn new_lex_env(&mut self, block: BlockId, num_vars: u16) -> ValueId {
        self.emit_val(
            block,
            Op::NewLexEnv {
                parent: EnvBase::Current,
                num_vars,
                kind: LexEnvKind::Plain,
            },
        )
        .1
    }

    pub fn put_lex(&mut self, block: BlockId, level: u16, slot: u16, val: ValueId) {
        self.emit_void(
            block,
            Op::PutLexVar {
                env: EnvBase::Current,
                level,
                slot,
                value: val,
                kind: LexEnvKind::Plain,
            },
        );
    }

    pub fn get_lex(&mut self, block: BlockId, level: u16, slot: u16) -> ValueId {
        self.emit_val(
            block,
            Op::GetLexVar {
                env: EnvBase::Current,
                level,
                slot,
                kind: LexEnvKind::Plain,
            },
        )
        .1
    }

    pub fn load_external_var(&mut self, block: BlockId, index: u32) -> ValueId {
        self.emit_val(
            block,
            Op::LoadModuleVar {
                index,
                kind: ModuleVarKind::External,
            },
        )
        .1
    }

    pub fn store_local_var(&mut self, block: BlockId, index: u32, val: ValueId) {
        self.emit_void(block, Op::StoreModuleVar { index, value: val });
    }

    pub fn call(
        &mut self,
        block: BlockId,
        callee: ValueId,
        this: Option<ValueId>,
        args: Vec<ValueId>,
    ) -> ValueId {
        self.emit_val(
            block,
            Op::Call {
                callee,
                this,
                args,
                kind: CallKind::Direct,
            },
        )
        .1
    }

    pub fn call_method(
        &mut self,
        block: BlockId,
        recv: ValueId,
        method: &str,
        args: Vec<ValueId>,
    ) -> ValueId {
        let fn_v = self.load_prop(block, recv, method);
        self.call(block, fn_v, Some(recv), args)
    }

    pub fn call_new(&mut self, block: BlockId, callee: ValueId, args: Vec<ValueId>) -> ValueId {
        self.emit_val(
            block,
            Op::Call {
                callee,
                this: None,
                args,
                kind: CallKind::New,
            },
        )
        .1
    }

    pub fn ret(&mut self, block: BlockId, val: Option<ValueId>) {
        self.emit_void(block, Op::Return { value: val });
    }
}

impl Default for IrTestBuilder {
    fn default() -> Self {
        Self::new()
    }
}
