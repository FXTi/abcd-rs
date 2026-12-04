//! Consolidated integration and 256 KiB-stack scale test suite for `erek-ir`.

#![forbid(unsafe_code)]

mod common;

mod op_effects_and_layout;
mod stack_and_scale_guards;
mod verifier_and_module_invariants;
