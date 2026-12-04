//! Consolidated pure-Rust integration test suite for `erek-hbc-lift`.

#![forbid(unsafe_code)]

mod lift_compute_and_cfg;
mod lift_coro_scale_and_errors;
mod lift_env_and_builtins;
mod lift_semantic_refinements;
mod lift_try_escape_and_debug;
mod v1_lift;
