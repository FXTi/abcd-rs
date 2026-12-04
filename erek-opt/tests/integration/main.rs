//! Consolidated integration test suite for `erek-opt`.

mod common;

mod opt_adce_observable_loads;
mod opt_cfg_and_loop_soundness;
mod opt_const_eval_and_debug_prune;
mod opt_dce_cfg_edges;
mod opt_empty_jump_phi_guard;
mod opt_exceptional_edges;
mod opt_fold_int_conversion;
mod opt_fold_operand_order;
mod opt_inline;
mod opt_inline_cache_eviction;
mod opt_inline_e2e;
mod opt_inline_red;
mod opt_inline_skip_reasons;
mod opt_merge_empty_phi;
mod opt_sccp_exception_soundness;
mod opt_sccp_folds;
mod opt_switch_and_abi;
mod opt_try_handler_survives;
mod opt_typed_and_sendable_ops;
