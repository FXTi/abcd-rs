//! Ergonomic, verifier-clean SSA [`FuncBuilder`] over [`Module`].

use crate::cfg::normal_succs;
use crate::consts::Const;
use crate::frame::FrameAbi;
use crate::function::{Block, Edge, EdgeKind, FunctionData, Inst, Loc, TryRegion, Value, ValueDef};
use crate::id::{BlockId, ClassId, FuncId, InstId, Sym, ValueId};
use crate::module::{
    ClassData, ClassRole, Dialect, FuncRole, FunctionKind, Modifiers, Module, Signature,
};
use crate::op::Op;
use crate::ty::{DynPrim, StaticTy, Ty};

#[inline]
const fn is_scalar_loadable_const(c: &Const) -> bool {
    !matches!(
        c,
        Const::Accessor(_)
            | Const::MethodAffiliate(_)
            | Const::BuiltinTypeIndex(_)
            | Const::ArrayLiteral(_)
            | Const::TypedArrayLiteral { .. }
            | Const::ObjectLiteral { .. }
            | Const::LiteralBufferRef(_)
            | Const::MethodRef { .. }
    )
}

#[inline]
const fn infer_const_ty(c: &Const) -> Ty {
    match c {
        Const::Undefined => Ty::DynPrim(DynPrim::Undefined),
        Const::Null => Ty::DynPrim(DynPrim::Null),
        Const::Bool(_) => Ty::DynPrim(DynPrim::Bool),
        Const::Int8(_) | Const::Int32(_) | Const::Float32(_) | Const::Number(_) => {
            Ty::DynPrim(DynPrim::Number)
        }
        Const::String(_) => Ty::DynPrim(DynPrim::String),
        Const::BigInt(_) => Ty::DynPrim(DynPrim::BigInt),
        Const::Int64(_) => Ty::Static(StaticTy::I64),
        Const::UInt64(_) => Ty::Static(StaticTy::U64),
        _ => Ty::Any,
    }
}

fn ensure_default_owner_class(module: &mut Module) -> ClassId {
    if let Some((idx, _)) = module
        .classes
        .iter()
        .enumerate()
        .find(|(_, c)| c.role == ClassRole::Global)
    {
        return ClassId::new(idx as u32);
    }
    if !module.classes.is_empty() {
        return ClassId::new(0);
    }
    let desc = module.sym.intern("LMain;");
    let name = module.sym.intern("Main");
    let mut cls = ClassData::new(desc, name);
    cls.role = ClassRole::Global;
    let cid = ClassId::new(module.classes.len() as u32);
    module.classes.push(cls);
    cid
}

/// Ergonomic builder for constructing a verified [`FunctionData`] body inside a [`Module`].
pub struct FuncBuilder<'a> {
    module: &'a mut Module,
    func_id: FuncId,
    class_id: ClassId,
    entry: BlockId,
    cur_block: BlockId,
    cur_loc: Option<Loc>,
}

impl<'a> FuncBuilder<'a> {
    /// Start building a new function in `module`, automatically selecting or
    /// creating a top-level owning class, allocating the entry block, and
    /// materializing `ValueDef::Param` slots for `param_tys`.
    pub fn new(
        module: &'a mut Module,
        name: Sym,
        kind: FunctionKind,
        dialect: Dialect,
        frame_abi: FrameAbi,
        param_tys: &[Ty],
    ) -> Self {
        let class_id = ensure_default_owner_class(module);
        Self::in_class(module, class_id, name, kind, dialect, frame_abi, param_tys)
    }

    /// Start building a new function owned by an explicit `class_id` in `module`.
    pub fn in_class(
        module: &'a mut Module,
        class_id: ClassId,
        name: Sym,
        kind: FunctionKind,
        dialect: Dialect,
        frame_abi: FrameAbi,
        param_tys: &[Ty],
    ) -> Self {
        let entry = BlockId::new(module.blocks.len() as u32);
        module.blocks.push(Block::default());

        let mut fd = FunctionData::with_dialect(class_id, name, kind, dialect);
        fd.frame_abi = frame_abi;
        fd.blocks.push(entry);
        fd.params.reserve(param_tys.len());
        for (idx, ty) in param_tys.iter().enumerate() {
            let vid = ValueId::new(module.values.len() as u32);
            module.values.push(Value {
                def: ValueDef::Param(idx as u16),
                ty: ty.clone(),
            });
            fd.params.push(vid);
        }

        let func_id = FuncId::new(module.functions.len() as u32);
        module.functions.push(fd);
        if let Some(cls) = module.classes.get_mut(class_id.index())
            && !cls.methods.contains(&func_id)
        {
            cls.methods.push(func_id);
        }

        Self {
            module,
            func_id,
            class_id,
            entry,
            cur_block: entry,
            cur_loc: None,
        }
    }

    /// Reserved [`FuncId`] of the function being constructed.
    #[must_use]
    #[inline]
    pub const fn func_id(&self) -> FuncId {
        self.func_id
    }

    /// Owning [`ClassId`] of the function being constructed.
    #[must_use]
    #[inline]
    pub const fn class_id(&self) -> ClassId {
        self.class_id
    }

    /// Immutable access to the underlying [`Module`].
    #[must_use]
    #[inline]
    pub fn module(&self) -> &Module {
        self.module
    }

    /// Mutable access to the underlying [`Module`].
    #[must_use]
    #[inline]
    pub fn module_mut(&mut self) -> &mut Module {
        self.module
    }

    /// Entry [`BlockId`] of this function (`blocks[0]`).
    #[must_use]
    #[inline]
    pub const fn entry_block(&self) -> BlockId {
        self.entry
    }

    /// Currently active insertion [`BlockId`].
    #[must_use]
    #[inline]
    pub const fn current_block(&self) -> BlockId {
        self.cur_block
    }

    /// Allocate a new empty [`Block`], append it to this function's block list,
    /// and return its [`BlockId`].
    pub fn new_block(&mut self) -> BlockId {
        let bb = BlockId::new(self.module.blocks.len() as u32);
        self.module.blocks.push(Block::default());
        if let Some(fd) = self.module.functions.get_mut(self.func_id.index()) {
            fd.blocks.push(bb);
        }
        bb
    }

    /// Switch the insertion cursor to `bb`.
    #[inline]
    pub fn switch_to_block(&mut self, bb: BlockId) {
        self.cur_block = bb;
    }

    /// Set the source location attached to subsequently emitted instructions.
    #[inline]
    pub fn set_loc(&mut self, loc: Option<Loc>) {
        self.cur_loc = loc;
    }

    /// Set [`FunctionData::role`] on the function being constructed.
    #[inline]
    pub fn set_role(&mut self, role: FuncRole) {
        if let Some(fd) = self.module.functions.get_mut(self.func_id.index()) {
            fd.role = role;
        }
    }

    /// Update [`FunctionData::modifiers`] (synchronizing static-dialect [`FrameAbi`] if needed).
    #[inline]
    pub fn set_modifiers(&mut self, modifiers: Modifiers) {
        if let Some(fd) = self.module.functions.get_mut(self.func_id.index()) {
            fd.set_modifiers(modifiers);
        }
    }

    /// Set [`FunctionData::sig`] on the function being constructed.
    #[inline]
    pub fn set_sig(&mut self, sig: Option<Signature>) {
        if let Some(fd) = self.module.functions.get_mut(self.func_id.index()) {
            fd.sig = sig;
        }
    }

    /// Look up parameter `idx` (`None` if `idx >= params.len()`).
    #[must_use]
    #[inline]
    pub fn param(&self, idx: usize) -> Option<ValueId> {
        self.module
            .functions
            .get(self.func_id.index())?
            .params
            .get(idx)
            .copied()
    }

    /// Slice of all parameter [`ValueId`]s of this function.
    #[must_use]
    #[inline]
    pub fn params(&self) -> &[ValueId] {
        self.module
            .functions
            .get(self.func_id.index())
            .map_or(&[], |fd| fd.params.as_slice())
    }

    /// Allocate a [`ValueDef::ExceptionParam`] bound to [`Self::current_block`].
    pub fn exception_param(&mut self, ty: Ty) -> ValueId {
        self.exception_param_for(self.cur_block, ty)
    }

    /// Allocate a [`ValueDef::ExceptionParam`] bound to `handler`.
    pub fn exception_param_for(&mut self, handler: BlockId, ty: Ty) -> ValueId {
        let vid = ValueId::new(self.module.values.len() as u32);
        self.module.values.push(Value {
            def: ValueDef::ExceptionParam(handler),
            ty,
        });
        vid
    }

    /// Materialize a function-scoped [`ValueDef::Const`] entry registered in
    /// [`FunctionData::frame_init_consts`].
    pub fn frame_const(&mut self, c: Const, ty: Ty) -> ValueId {
        let cid = self.module.consts.intern(c);
        let vid = ValueId::new(self.module.values.len() as u32);
        self.module.values.push(Value {
            def: ValueDef::Const(cid),
            ty,
        });
        if let Some(fd) = self.module.functions.get_mut(self.func_id.index()) {
            fd.frame_init_consts.push(vid);
        }
        vid
    }

    /// Intern `c` into [`Module::consts`] and emit a constant value in the
    /// current block (`Op::LoadConst` for loadable scalar constants;
    /// [`Self::frame_const`] for non-scalar shapes and `MethodRef`s).
    pub fn const_val(&mut self, c: Const) -> ValueId {
        let ty = infer_const_ty(&c);
        if is_scalar_loadable_const(&c) {
            let cid = self.module.consts.intern(c);
            self.emit_val(Op::LoadConst(cid), ty)
        } else {
            self.frame_const(c, ty)
        }
    }

    /// Emit `undefined` in the current block.
    pub fn const_undefined(&mut self) -> ValueId {
        self.const_val(Const::Undefined)
    }

    /// Emit `null` in the current block.
    pub fn const_null(&mut self) -> ValueId {
        self.const_val(Const::Null)
    }

    /// Emit boolean literal `b` in the current block.
    pub fn const_bool(&mut self, b: bool) -> ValueId {
        self.const_val(Const::Bool(b))
    }

    /// Emit 32-bit signed integer literal `n` in the current block.
    pub fn const_i32(&mut self, n: i32) -> ValueId {
        self.const_val(Const::Int32(n as u32))
    }

    /// Emit IEEE-754 `f64` number literal `v` in the current block.
    pub fn const_f64(&mut self, v: f64) -> ValueId {
        self.const_val(Const::number(v))
    }

    /// Intern `s` in [`Module::sym`] and emit a [`Const::String`] in the current block.
    pub fn const_str(&mut self, s: &str) -> ValueId {
        let sym = self.module.sym.intern(s);
        self.const_val(Const::String(sym))
    }

    /// Append a result-producing instruction `(op, ty)` to [`Self::current_block`],
    /// returning `(inst_id, result_val)`. If `op` is [`Op::Phi`], inserts at the
    /// end of the block's leading phi prefix.
    pub fn emit_val_with_id(&mut self, op: Op, ty: Ty) -> (InstId, ValueId) {
        let is_phi = op.is_phi();
        let iid = InstId::new(self.module.insts.len() as u32);
        let vid = ValueId::new(self.module.values.len() as u32);
        self.module.values.push(Value {
            def: ValueDef::Inst(iid),
            ty,
        });
        self.module.insts.push(Inst {
            op,
            result: Some(vid),
            block: self.cur_block,
            loc: self.cur_loc,
        });
        let bb_idx = self.cur_block.index();
        if is_phi {
            let phi_len = self.module.blocks.get(bb_idx).map_or(0, |blk| {
                blk.insts
                    .iter()
                    .take_while(|&&existing| {
                        self.module
                            .insts
                            .get(existing.index())
                            .is_some_and(|i| i.op.is_phi())
                    })
                    .count()
            });
            if let Some(blk) = self.module.blocks.get_mut(bb_idx) {
                blk.insts.insert(phi_len, iid);
            }
        } else if let Some(blk) = self.module.blocks.get_mut(bb_idx) {
            blk.insts.push(iid);
        }
        (iid, vid)
    }

    /// Append a result-producing instruction `(op, ty)` to [`Self::current_block`],
    /// returning its result [`ValueId`].
    pub fn emit_val(&mut self, op: Op, ty: Ty) -> ValueId {
        self.emit_val_with_id(op, ty).1
    }

    /// Append a void/terminator instruction `op` to [`Self::current_block`],
    /// automatically wiring deduplicated [`EdgeKind::Normal`] predecessor edges
    /// when `op.is_terminator()` is `true`.
    pub fn emit_void(&mut self, op: Op) -> InstId {
        let succs = if op.is_terminator() {
            Some(normal_succs(&op))
        } else {
            None
        };
        let iid = InstId::new(self.module.insts.len() as u32);
        self.module.insts.push(Inst {
            op,
            result: None,
            block: self.cur_block,
            loc: self.cur_loc,
        });
        if let Some(blk) = self.module.blocks.get_mut(self.cur_block.index()) {
            blk.insts.push(iid);
            if let Some(targets) = succs {
                let from = self.cur_block;
                for &succ in targets.as_slice() {
                    if let Some(succ_bb) = self.module.blocks.get_mut(succ.index()) {
                        let edge = Edge {
                            from,
                            kind: EdgeKind::Normal,
                        };
                        if !succ_bb.preds.contains(&edge) {
                            succ_bb.preds.push(edge);
                        }
                    }
                }
            }
        }
        iid
    }

    /// Emit an [`Op::Phi`] at the leading phi prefix of [`Self::current_block`]
    /// from `(pred_block, value)` pairs, inferring [`EdgeKind::Exceptional`] when
    /// `pred_block` already connects solely via an exceptional edge and
    /// defaulting to [`EdgeKind::Normal`] otherwise.
    pub fn emit_phi(&mut self, inputs: Vec<(BlockId, ValueId)>, ty: Ty) -> ValueId {
        let preds = self
            .module
            .blocks
            .get(self.cur_block.index())
            .map_or(&[][..], |blk| blk.preds.as_slice());
        let entries: Vec<(Edge, ValueId)> = inputs
            .into_iter()
            .map(|(pred_bb, val)| {
                let has_normal = preds
                    .iter()
                    .any(|e| e.from == pred_bb && e.kind == EdgeKind::Normal);
                let has_exc = preds
                    .iter()
                    .any(|e| e.from == pred_bb && e.kind == EdgeKind::Exceptional);
                let kind = if !has_normal && has_exc {
                    EdgeKind::Exceptional
                } else {
                    EdgeKind::Normal
                };
                (
                    Edge {
                        from: pred_bb,
                        kind,
                    },
                    val,
                )
            })
            .collect();
        self.emit_phi_edges(entries, ty)
    }

    /// Emit an [`Op::Phi`] with explicit kind-qualified [`Edge`] entries at the
    /// leading phi prefix of [`Self::current_block`].
    pub fn emit_phi_edges(&mut self, entries: Vec<(Edge, ValueId)>, ty: Ty) -> ValueId {
        self.emit_val(Op::Phi { entries }, ty)
    }

    /// Emit `Op::Return { value }` in [`Self::current_block`].
    pub fn ret(&mut self, value: Option<ValueId>) -> InstId {
        self.emit_void(Op::Return { value })
    }

    /// Emit `Op::Branch { dest: target }` and wire `current_block -> target` (`Normal`).
    pub fn branch(&mut self, target: BlockId) -> InstId {
        self.emit_void(Op::Branch { dest: target })
    }

    /// Emit `Op::CondBranch` and wire deduplicated `Normal` edges to `if_true` and `if_false`.
    pub fn cond_branch(&mut self, cond: ValueId, if_true: BlockId, if_false: BlockId) -> InstId {
        self.emit_void(Op::CondBranch {
            cond,
            true_dest: if_true,
            false_dest: if_false,
        })
    }

    /// Emit `Op::Throw { value: exc }` in [`Self::current_block`].
    pub fn throw(&mut self, exc: ValueId) -> InstId {
        self.emit_void(Op::Throw { value: exc })
    }

    /// Attach a [`TryRegion`] to the function and wire deduplicated
    /// [`EdgeKind::Exceptional`] edges from every `protected` block onto each
    /// catch handler's `Block::preds`.
    pub fn add_try_region(&mut self, region: TryRegion) {
        for &prot in &region.protected {
            for catch in &region.catches {
                if let Some(handler_bb) = self.module.blocks.get_mut(catch.handler.index()) {
                    let edge = Edge {
                        from: prot,
                        kind: EdgeKind::Exceptional,
                    };
                    if !handler_bb.preds.contains(&edge) {
                        handler_bb.preds.push(edge);
                    }
                }
            }
        }
        if let Some(fd) = self.module.functions.get_mut(self.func_id.index()) {
            fd.try_regions.push(region);
        }
    }

    /// Finalize construction and return the built [`FuncId`].
    #[must_use]
    #[inline]
    pub fn finish(self) -> FuncId {
        self.func_id
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::function::Catch;
    use crate::op::{BinOp, CallKind};
    use crate::verify::verify_module;

    #[test]
    fn func_builder_diamond_phi_and_try_catch_verify_cleanly() {
        let mut module = Module::new();
        let fname = module.sym.intern("compute");
        let param_tys = vec![Ty::Any; 5]; // DYNAMIC_DEFAULT H=3 + 2 formals
        let mut b = FuncBuilder::new(
            &mut module,
            fname,
            FunctionKind::Function,
            Dialect::DynamicEcma,
            FrameAbi::DYNAMIC_DEFAULT,
            &param_tys,
        );

        let entry = b.entry_block();
        let left = b.new_block();
        let right = b.new_block();
        let join = b.new_block();
        let handler = b.new_block();

        let p_a = b.param(3).unwrap();
        let p_b = b.param(4).unwrap();
        assert_eq!(b.param(99), None);

        let flag = b.const_bool(true);
        b.cond_branch(flag, left, right);

        b.switch_to_block(left);
        let ten = b.const_i32(10);
        let sum_l = b.emit_val(
            Op::BinaryOp {
                op: BinOp::Add,
                lhs: p_a,
                rhs: ten,
            },
            Ty::Any,
        );
        b.branch(join);

        b.switch_to_block(right);
        let msg = b.const_str("boom");
        let _ = b.const_undefined();
        let _ = b.const_null();
        let half = b.const_f64(0.5);
        let call_v = b.emit_val(
            Op::Call {
                kind: CallKind::Dynamic,
                callee: p_b,
                this: None,
                args: vec![msg, half],
            },
            Ty::Any,
        );
        b.branch(join);

        b.switch_to_block(join);
        let merged = b.emit_phi(vec![(left, sum_l), (right, call_v)], Ty::Any);
        b.ret(Some(merged));

        b.switch_to_block(handler);
        let exc = b.exception_param(Ty::Any);
        b.ret(Some(exc));

        b.add_try_region(TryRegion {
            protected: vec![right],
            catches: vec![Catch {
                handler,
                exception: exc,
                type_class: None,
            }],
        });

        let fid = b.finish();
        assert_eq!(fid, FuncId::new(0));
        assert_eq!(module.functions[0].blocks[0], entry);

        let report = verify_module(&module);
        assert!(report.is_ok(), "verify errors: {:?}", report.errors);
    }

    #[test]
    fn func_builder_out_of_bounds_cursor_is_panic_free() {
        let mut module = Module::new();
        let fname = module.sym.intern("oob_safe");
        let mut b = FuncBuilder::new(
            &mut module,
            fname,
            FunctionKind::Function,
            Dialect::DynamicEcma,
            FrameAbi::HERMES_DEFAULT,
            &[Ty::Any],
        );
        let p0 = b.param(0).unwrap();
        let entry = b.entry_block();

        // Switching to a bogus out-of-bounds `BlockId` must never panic on emit:
        b.switch_to_block(BlockId::new(9_999));
        let _ = b.const_i32(42);
        let _ = b.emit_phi(vec![(entry, p0)], Ty::Any);
        let _ = b.branch(entry);
        let _ = b.ret(None);

        // Entry block was not polluted with bogus predecessor edges from OOB block:
        assert!(b.module().blocks[entry.index()].preds.is_empty());
    }
}
