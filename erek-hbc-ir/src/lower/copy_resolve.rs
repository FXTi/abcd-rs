//! Deterministic (`N20`) slot-level parallel-copy sequentialization (`O(N)` Kahn
//! topological peel + reserved `copy_temp` cycle breaker), delegated to
//! [`erek_ir::parallel_copy::resolve_parallel_copies`].

use erek_hbc::isa::{HbcOp, Reg};
pub use erek_ir::parallel_copy::CopyResolveError;

/// Sequentialize parallel `(src_reg, dst_reg)` copies in physical [`Reg`] space (`O(N)`),
/// breaking register-swap cycles via `copy_temp`.
#[inline]
pub fn resolve_reg_copies(
    copies: &[(Reg, Reg)],
    copy_temp: Option<Reg>,
) -> Result<Vec<(Reg, Reg)>, CopyResolveError> {
    erek_ir::parallel_copy::resolve_parallel_copies(copies, copy_temp)
}

/// Lower a resolved `(src, dst)` register copy to [`HbcOp::Mov`] (automatically
/// widened to `MovLong` by `erek_hbc::isa::encode` when `dst.0 > 255 || src.0 > 255`).
#[inline]
#[must_use]
pub const fn emit_reg_copy(src: Reg, dst: Reg) -> HbcOp {
    HbcOp::Mov { dst, src }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reg_parallel_copies_peel_chains_and_break_cycles_via_r0() {
        assert_eq!(resolve_reg_copies(&[], Some(Reg(0))), Ok(Vec::new()));
        assert_eq!(
            resolve_reg_copies(&[(Reg(6), Reg(6))], Some(Reg(0))),
            Ok(Vec::new())
        );
        assert_eq!(
            resolve_reg_copies(&[(Reg(6), Reg(7)), (Reg(7), Reg(8))], Some(Reg(0))),
            Ok(vec![(Reg(7), Reg(8)), (Reg(6), Reg(7))])
        );
        let resolved =
            resolve_reg_copies(&[(Reg(6), Reg(7)), (Reg(7), Reg(6))], Some(Reg(0))).unwrap();
        assert_eq!(
            resolved,
            vec![(Reg(6), Reg(0)), (Reg(7), Reg(6)), (Reg(0), Reg(7))]
        );
        assert_eq!(
            emit_reg_copy(Reg(6), Reg(0)),
            HbcOp::Mov {
                dst: Reg(0),
                src: Reg(6),
            }
        );
        assert_eq!(
            resolve_reg_copies(&[(Reg(6), Reg(7)), (Reg(7), Reg(6))], None),
            Err(CopyResolveError::CycleNeedsTemp)
        );
    }
}
