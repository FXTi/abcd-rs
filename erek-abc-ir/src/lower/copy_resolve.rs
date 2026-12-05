//! Slot-level parallel-copy resolution (`design/ir.md` §5, `N20`).
//!
//! Phi elimination produces, per CFG edge, a set of parallel copies: every
//! destination must receive the value its source held *before* any copy of
//! the set ran. After register allocation (and coalescing) distinct SSA
//! values may share one slot, so the copy set must be sequentialized in
//! *slot* space — a value-space order that looks safe can clobber a shared
//! source slot, and a slot-space cycle can exist where value space has none.
//!
//! [`resolve_slot_copies`] delegates directly to
//! [`erek_ir::parallel_copy::resolve_parallel_copies`] (`O(N)` Kahn topological
//! peel + reserved `copy_temp` cycle breaker). [`emit_copy`] maps one resolved
//! slot pair to its Panda `.abc` `Mov` bytecode; `layout` places those resolved
//! sequences before single-successor terminators (`Branch` / empty `Switch`) or
//! inside per-`(pred, succ)` trampolines for multi-way `CondBranch` and `Switch`
//! critical edges.

use erek_abc::isa::{Bytecode, Reg};
use erek_ir::parallel_copy::{CopyResolveError as IrCopyResolveError, resolve_parallel_copies};

use crate::lower::regalloc::RegSlot;

/// Error returned when a copy set cannot be sequentialized.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum CopyResolveError {
    /// A slot cycle needs a temporary slot, but none was reserved (or the
    /// reserved temporary itself participates in the copy set).
    #[error("slot-level copy cycle requires a reserved temporary slot")]
    CycleNeedsTemp,
}

/// Sequentialize a parallel copy set in slot space (`O(N)`, `N20`, `#61` `R3-X7`)
/// via [`erek_ir::parallel_copy::resolve_parallel_copies`].
///
/// `copies` are `(src_slot, dst_slot)` pairs. `temp` is the per-function
/// reserved temporary slot ([`crate::lower::regalloc::RegAlloc::copy_temp`]); it
/// must be a slot that does not participate in any remaining cycle.
///
/// Same-slot copies are dropped (they are no-ops). The remaining copies are
/// returned in an order that preserves parallel-copy semantics when emitted
/// sequentially.
///
/// Every slot is a register (`ADR-03` / `B4`: the accumulator is an
/// emission-time resource, not a coloring class), so the resolved pairs all
/// lower to the auto-widening `Mov` — acc never appears in copy slots.
pub fn resolve_slot_copies(
    copies: &[(RegSlot, RegSlot)],
    temp: Option<RegSlot>,
) -> Result<Vec<(RegSlot, RegSlot)>, CopyResolveError> {
    resolve_parallel_copies(copies, temp)
        .map_err(|IrCopyResolveError::CycleNeedsTemp| CopyResolveError::CycleNeedsTemp)
}

/// Emit one resolved slot-level copy as its bytecode. Every slot is a
/// register, so this is always the auto-widening `Mov` (encodable at any
/// register height — no scratch routing, no acc involvement).
pub fn emit_copy(src: RegSlot, dst: RegSlot) -> Bytecode {
    match (src, dst) {
        (RegSlot::Reg(s), RegSlot::Reg(d)) => Bytecode::Mov(Reg(d), Reg(s)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn r(n: u16) -> RegSlot {
        RegSlot::Reg(n)
    }

    #[test]
    fn empty_copy_set_resolves_to_empty() {
        assert_eq!(resolve_slot_copies(&[], Some(r(9))), Ok(vec![]));
        assert_eq!(resolve_slot_copies(&[], None), Ok(vec![]));
    }

    #[test]
    fn singleton_copy_set_is_unchanged() {
        assert_eq!(
            resolve_slot_copies(&[(r(1), r(2))], Some(r(9))),
            Ok(vec![(r(1), r(2))])
        );
    }

    #[test]
    fn same_slot_copies_are_dropped() {
        assert_eq!(resolve_slot_copies(&[(r(1), r(1))], Some(r(9))), Ok(vec![]));
    }

    #[test]
    fn war_hazard_emits_reader_first() {
        // (R1→R2) must not run before (R2→R3) has read R2.
        assert_eq!(
            resolve_slot_copies(&[(r(1), r(2)), (r(2), r(3))], Some(r(9))),
            Ok(vec![(r(2), r(3)), (r(1), r(2))])
        );
    }

    #[test]
    fn two_cycle_is_broken_with_temp() {
        assert_eq!(
            resolve_slot_copies(&[(r(1), r(2)), (r(2), r(1))], Some(r(9))),
            Ok(vec![(r(1), r(9)), (r(2), r(1)), (r(9), r(2))])
        );
    }

    #[test]
    fn three_cycle_is_broken_with_temp() {
        assert_eq!(
            resolve_slot_copies(&[(r(1), r(2)), (r(2), r(3)), (r(3), r(1))], Some(r(9))),
            Ok(vec![(r(1), r(9)), (r(3), r(1)), (r(2), r(3)), (r(9), r(2))])
        );
    }

    #[test]
    fn cycle_without_temp_is_an_error_not_a_panic() {
        assert_eq!(
            resolve_slot_copies(&[(r(1), r(2)), (r(2), r(1))], None),
            Err(CopyResolveError::CycleNeedsTemp)
        );
    }

    #[test]
    fn temp_participating_in_cycle_is_an_error() {
        // Reserved temp collides with a copy participant: refuse rather than
        // silently emitting a corrupt sequence.
        assert_eq!(
            resolve_slot_copies(&[(r(1), r(2)), (r(2), r(1))], Some(r(1))),
            Err(CopyResolveError::CycleNeedsTemp)
        );
    }

    #[test]
    fn emit_copy_maps_slot_pairs_to_a_mov() {
        // `Bytecode` does not implement PartialEq; match structurally.
        assert!(matches!(
            emit_copy(r(1), r(2)),
            Bytecode::Mov(Reg(2), Reg(1))
        ));
        // Reg→Reg at any height is the auto-widening mov — no scratch.
        assert!(matches!(
            emit_copy(r(300), r(600)),
            Bytecode::Mov(Reg(600), Reg(300))
        ));
    }
}
