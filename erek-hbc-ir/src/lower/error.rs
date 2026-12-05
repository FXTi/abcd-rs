//! Configuration options, lowering telemetry, and typed error variants for `erek_hbc_ir::lower`.

use erek_ir::{BlockId, FuncId, ValueId};

/// Options controlling [`erek_ir::Module`] → Hermes V1 (`v99` `.hbc`) lowering.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LowerOptions {
    /// Emit `HbcDebugInfo` (`FunctionSourceLocations` line/column tables) when
    /// functions carry [`erek_ir::DebugData`] or instruction [`erek_ir::Loc`]s.
    ///
    /// Defaults to `true`.
    pub emit_debug_info: bool,
}

impl Default for LowerOptions {
    #[inline]
    fn default() -> Self {
        Self {
            emit_debug_info: true,
        }
    }
}

/// Summary statistics recorded while lowering an [`erek_ir::Module`] to `v99` `.hbc`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LowerStats {
    /// Total functions emitted into the `v99` `.hbc` container (including synthesized
    /// coroutine state-machine functions).
    pub functions_lowered: usize,
    /// Number of coroutine functions (`Generator` / `Async`) lowered to V1 state machines
    /// or native V1 coroutine wrappers.
    pub coroutines_lowered: usize,
    /// Total semantic [`erek_hbc::isa::HbcOp`] instructions emitted across all functions.
    pub instructions_emitted: usize,
    /// Total serialized `.hbc` container size in bytes (`0` when using
    /// [`crate::lower::lower_to_hbc_builder_v99`] prior to `.build()`).
    pub bytes_emitted: usize,
}

/// Typed errors returned when lowering an [`erek_ir::Module`] to `v99` `.hbc`.
#[derive(Debug, thiserror::Error)]
pub enum LowerError {
    /// A non-external function has zero basic blocks (or the module has zero functions).
    #[error("function {0:?} has no basic blocks to lower")]
    EmptyFunction(FuncId),

    /// Virtual register allocation or `SHLocals` call-frame layout overflowed `u32` / `u16` bounds.
    #[error("register frame overflow while lowering function {0:?}")]
    RegisterOverflow(FuncId),

    /// An instruction referenced an SSA [`ValueId`] that received no register home.
    #[error("unallocated SSA operand {value:?} in function {func:?}")]
    UnallocatedOperand {
        /// Enclosing function ID.
        func: FuncId,
        /// Unallocated SSA value ID.
        value: ValueId,
    },

    /// A catch-handler `Op::Phi` violated CSSA isolation or lacked a reserved cycle-breaking slot.
    #[error("catch-handler phi register conflict in function {0:?}")]
    HandlerPhiConflict(FuncId),

    /// A parallel copy remained on an exceptional CFG edge (`pred -> handler`), violating `N21`.
    #[error(
        "exceptional CFG edge ({pred:?} -> {handler:?}) in function {func:?} cannot carry copies (N21)"
    )]
    ExceptionEdgeCopy {
        /// Enclosing function ID.
        func: FuncId,
        /// Protected predecessor block.
        pred: BlockId,
        /// Catch handler target block.
        handler: BlockId,
    },

    /// `.hbc` container table or section assembly failed.
    #[error("HBC container encoding error: {0}")]
    ContainerEncode(#[from] erek_hbc::Error),

    /// `v99` instruction encoding or branch relaxation failed.
    #[error("HBC ISA encoding error: {0}")]
    IsaEncode(#[from] erek_hbc::isa::IsaError),

    /// Encountered a non-ECMAScript / static-only construct unsupported by Meta Hermes dynamic JS.
    #[error("unsupported instruction in function {func:?}: {message}")]
    UnsupportedInstruction {
        /// Enclosing function ID.
        func: FuncId,
        /// Diagnostic description of the unsupported construct.
        message: String,
    },
}
