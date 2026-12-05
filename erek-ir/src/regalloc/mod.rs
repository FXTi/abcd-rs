//! Shared VM-neutral Hack–Grund–Goos dominance-tree SSA register allocator,
//! Boissinot CSSA `N21` catch-handler phi store planner, coloring soundness
//! verifier, and `N43` protected `TryRegion` span merger (`N20`).

pub mod color;
pub mod types;
pub mod verify;

pub use color::{
    ColorResult, DomColorer, RegAllocResult, allocate_registers, allocate_registers_with_hooks,
    allocate_registers_with_skip, collect_entry_consts, count_colorable_values,
    count_colorable_values_with_hooks,
};
pub use types::{
    ColorConfig, ColorError, DefaultRegAllocHooks, FnSkipHooks, HandlerStorePlan, RegAllocConfig,
    RegAllocCoreError, RegAllocHooks, ValueOrder, merge_pc_spans, merge_try_block_ranges,
    partition_handler_phi_stores, partition_handler_phi_stores_with_options,
};
pub use verify::{ColoringConflict, verify_coloring, verify_coloring_with_hooks};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::build::FuncBuilder;
    use crate::frame::FrameAbi;
    use crate::function::{Catch, Edge, EdgeKind, TryRegion};
    use crate::id::BlockId;
    use crate::module::{Dialect, FunctionKind, Module};
    use crate::op::{BinOp, CallKind, Op};
    use crate::ty::Ty;

    #[test]
    fn n21_handler_phi_store_plan_overflow_and_try_span_merge() {
        let mut module = Module::new();
        let fname = module.sym.intern("try_phi");
        let mut b = FuncBuilder::new(
            &mut module,
            fname,
            FunctionKind::Function,
            Dialect::DynamicEcma,
            FrameAbi::HERMES_DEFAULT,
            &[Ty::Any, Ty::Any],
        );
        let entry = b.entry_block();
        let prot_b = b.new_block();
        let handler = b.new_block();
        let unused_handler = b.new_block();

        let p0 = b.param(0).unwrap();
        let p1 = b.param(1).unwrap();
        let (mov_iid, v_entry) = b.emit_val_with_id(Op::Mov { src: p0 }, Ty::Any);
        let _ = b.emit_val(
            Op::Call {
                kind: CallKind::Dynamic,
                callee: p1,
                this: Some(p0),
                args: vec![v_entry],
            },
            Ty::Any,
        );
        b.branch(prot_b);

        b.switch_to_block(prot_b);
        let c99 = b.const_i32(99);
        let _ = b.emit_val(
            Op::Call {
                kind: CallKind::Dynamic,
                callee: p1,
                this: Some(p0),
                args: vec![c99],
            },
            Ty::Any,
        );
        b.ret(Some(c99));

        b.switch_to_block(handler);
        let exc = b.exception_param(Ty::Any);
        b.switch_to_block(unused_handler);
        let unused_exc = b.exception_param(Ty::Any);
        let c0 = b.const_i32(0);
        b.ret(Some(c0));
        b.add_try_region(TryRegion {
            protected: vec![entry, prot_b],
            catches: vec![
                Catch {
                    handler,
                    exception: exc,
                    type_class: None,
                },
                Catch {
                    handler: unused_handler,
                    exception: unused_exc,
                    type_class: None,
                },
            ],
        });
        b.switch_to_block(handler);
        let h_phi = b.emit_phi_edges(
            vec![
                (
                    Edge {
                        from: entry,
                        kind: EdgeKind::Exceptional,
                    },
                    v_entry,
                ),
                (
                    Edge {
                        from: prot_b,
                        kind: EdgeKind::Exceptional,
                    },
                    p0,
                ),
            ],
            Ty::Any,
        );
        let sum_h = b.emit_val(
            Op::BinaryOp {
                op: BinOp::Add,
                lhs: h_phi,
                rhs: exc,
            },
            Ty::Any,
        );
        b.ret(Some(sum_h));
        let fid = b.finish();
        assert!(crate::verify_module(&module).is_ok());

        let cfg = ColorConfig::register_vm(6, 65_536);
        let res = DomColorer::allocate(&module, fid, &cfg).unwrap();
        assert_eq!(verify_coloring(&module, fid, &res, &cfg), Ok(()));
        assert_eq!(
            res.handler_phi_stores,
            vec![(entry, v_entry, h_phi), (prot_b, p0, h_phi)]
        );
        assert_eq!(res.store_plan.after_inst(mov_iid), &[(v_entry, h_phi)]);
        assert_eq!(res.store_plan.at_block_entry(prot_b), &[(p0, h_phi)]);
        assert_eq!(
            count_colorable_values(&module, fid, &res.rpo, true),
            res.allocation.len()
        );

        let pre = [(p0, 10), (p1, 11)];
        let acc_cfg = ColorConfig::accumulator_vm(65_536, &pre, &[]);
        let acc_res = DomColorer::allocate(&module, fid, &acc_cfg).unwrap();
        assert_eq!(verify_coloring(&module, fid, &acc_res, &acc_cfg), Ok(()));
        assert_eq!(acc_res.color_of(unused_exc), None);
        assert_eq!(acc_res.allocation.len() + 1, res.allocation.len());
        assert_eq!(
            count_colorable_values_with_hooks(
                &module,
                fid,
                &acc_res.rpo,
                false,
                &DefaultRegAllocHooks,
            ),
            acc_res.allocation.len()
        );

        // Tight `max_colors` returns typed `ColorError::RegisterOverflow`!
        let tiny_cfg = ColorConfig::register_vm(6, 7);
        assert!(matches!(
            DomColorer::allocate(&module, fid, &tiny_cfg),
            Err(ColorError::RegisterOverflow { max: 7, .. })
        ));

        // `merge_try_block_ranges` merges contiguous spans and splits around gaps/empty blocks:
        let b0 = BlockId::new(0);
        let b1 = BlockId::new(1);
        let b2 = BlockId::new(2);
        let b3 = BlockId::new(3);
        let merged = merge_try_block_ranges(&[b2, b0, b1, b3], |bb| match bb.raw() {
            0 => Some((0, 4)),
            1 => Some((4, 10)),
            2 => Some((10, 10)), // empty span ignored
            3 => Some((15, 20)), // non-contiguous after unprotected gap [10..15)
            _ => None,
        });
        assert_eq!(merged, vec![(0, 10), (15, 20)]);
    }
}
