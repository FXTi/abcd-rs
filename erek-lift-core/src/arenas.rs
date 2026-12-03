//! Backing arena abstraction, worker-local IR arenas, leading-phi instruction
//! emission, and post-lift capacity shrinking (`#84`, `#110`).

use erek_ir::{
    Block, BlockId, FunctionData, Inst, InstId, Loc, Module, Op, Ty, Value, ValueDef, ValueId,
};

/// Backing arena storage (`blocks`, `insts`, `values`) for SSA construction and
/// instruction emission ([`Module`] in sequential lifting; [`LocalArenas`] on
/// parallel workers).
pub trait IrArenas {
    /// Immutable view of the block arena.
    fn blocks(&self) -> &[Block];

    /// Mutable view of the block arena.
    fn blocks_mut(&mut self) -> &mut Vec<Block>;

    /// Immutable view of the instruction arena.
    fn insts(&self) -> &[Inst];

    /// Mutable view of the instruction arena.
    fn insts_mut(&mut self) -> &mut Vec<Inst>;

    /// Immutable view of the SSA value arena.
    fn values(&self) -> &[Value];

    /// Mutable view of the SSA value arena.
    fn values_mut(&mut self) -> &mut Vec<Value>;

    /// Disjoint mutable borrow of both the block and instruction arenas.
    fn blocks_and_insts_mut(&mut self) -> (&mut Vec<Block>, &mut Vec<Inst>);
}

impl IrArenas for Module {
    #[inline]
    fn blocks(&self) -> &[Block] {
        &self.blocks
    }

    #[inline]
    fn blocks_mut(&mut self) -> &mut Vec<Block> {
        &mut self.blocks
    }

    #[inline]
    fn insts(&self) -> &[Inst] {
        &self.insts
    }

    #[inline]
    fn insts_mut(&mut self) -> &mut Vec<Inst> {
        &mut self.insts
    }

    #[inline]
    fn values(&self) -> &[Value] {
        &self.values
    }

    #[inline]
    fn values_mut(&mut self) -> &mut Vec<Value> {
        &mut self.values
    }

    #[inline]
    fn blocks_and_insts_mut(&mut self) -> (&mut Vec<Block>, &mut Vec<Inst>) {
        (&mut self.blocks, &mut self.insts)
    }
}

/// Isolated per-function IR arenas (`0`-based local IDs) for parallel lifting
/// workers prior to deterministic module-wide ID remapping.
#[derive(Clone, Debug, Default)]
pub struct LocalArenas {
    /// Function-local basic blocks.
    pub blocks: Vec<Block>,
    /// Function-local instructions.
    pub insts: Vec<Inst>,
    /// Function-local SSA values.
    pub values: Vec<Value>,
}

impl LocalArenas {
    /// Construct empty local arenas.
    #[must_use]
    #[inline]
    pub fn new() -> Self {
        Self::default()
    }

    /// Construct local arenas pre-reserved for the given capacities.
    #[must_use]
    pub fn with_capacity(blocks: usize, insts: usize, values: usize) -> Self {
        Self {
            blocks: Vec::with_capacity(blocks),
            insts: Vec::with_capacity(insts),
            values: Vec::with_capacity(values),
        }
    }
}

impl IrArenas for LocalArenas {
    #[inline]
    fn blocks(&self) -> &[Block] {
        &self.blocks
    }

    #[inline]
    fn blocks_mut(&mut self) -> &mut Vec<Block> {
        &mut self.blocks
    }

    #[inline]
    fn insts(&self) -> &[Inst] {
        &self.insts
    }

    #[inline]
    fn insts_mut(&mut self) -> &mut Vec<Inst> {
        &mut self.insts
    }

    #[inline]
    fn values(&self) -> &[Value] {
        &self.values
    }

    #[inline]
    fn values_mut(&mut self) -> &mut Vec<Value> {
        &mut self.values
    }

    #[inline]
    fn blocks_and_insts_mut(&mut self) -> (&mut Vec<Block>, &mut Vec<Inst>) {
        (&mut self.blocks, &mut self.insts)
    }
}

/// Emit an IR instruction in `block`, allocating a result [`ValueId`] (`Ty::Any`)
/// when `op.has_result()` is `true` and preserving the leading-phi invariant on
/// `block.insts` (late Braun [`Op::Phi`] nodes insert immediately after any
/// existing leading phi prefix).
pub fn emit_inst<A: IrArenas>(
    arenas: &mut A,
    block: BlockId,
    op: Op,
    loc: Option<Loc>,
) -> (InstId, Option<ValueId>) {
    let has_result = op.has_result();
    let is_phi = op.is_phi();
    let inst_id = InstId::new(arenas.insts().len() as u32);
    let result = if has_result {
        let values = arenas.values_mut();
        let val = ValueId::new(values.len() as u32);
        values.push(Value {
            def: ValueDef::Inst(inst_id),
            ty: Ty::Any,
        });
        Some(val)
    } else {
        None
    };
    arenas.insts_mut().push(Inst {
        op,
        result,
        block,
        loc,
    });
    let (blocks, insts) = arenas.blocks_and_insts_mut();
    let bb = &mut blocks[block.index()];
    if is_phi {
        // Phis form the block's leading prefix: insert after the existing phi
        // run so late Braun phi materialization never violates verifier order.
        let phi_len = bb
            .insts
            .iter()
            .take_while(|&&iid| insts.get(iid.index()).is_some_and(|i| i.op.is_phi()))
            .count();
        bb.insts.insert(phi_len, inst_id);
    } else {
        bb.insts.push(inst_id);
    }
    (inst_id, result)
}

/// Release excess capacity across `fd`'s owned vectors (`params`,
/// `frame_init_consts`, `blocks`, `try_regions`, `annotations`, `debug`) and
/// per-block `insts` / `preds` slices in `arenas` (`#71`).
pub fn shrink_function_data<A: IrArenas>(fd: &mut FunctionData, arenas: &mut A) {
    fd.params.shrink_to_fit();
    fd.frame_init_consts.shrink_to_fit();
    fd.blocks.shrink_to_fit();
    for region in &mut fd.try_regions {
        region.protected.shrink_to_fit();
        region.catches.shrink_to_fit();
    }
    fd.try_regions.shrink_to_fit();
    fd.annotations.shrink_to_fit();
    if let Some(dbg) = &mut fd.debug {
        dbg.line_table.shrink_to_fit();
        dbg.column_table.shrink_to_fit();
        dbg.local_names.shrink_to_fit();
        dbg.param_names.shrink_to_fit();
    }
    let blocks = arenas.blocks_mut();
    for &bid in &fd.blocks {
        if let Some(blk) = blocks.get_mut(bid.index()) {
            blk.insts.shrink_to_fit();
            blk.preds.shrink_to_fit();
        }
    }
}
