//! Consolidated integration test suite for `erek-decompile`.

mod common;

mod closures_and_scopes_fidelity;
mod folds_and_esm_conformance;
mod golden_async;
mod golden_async_generator;
mod golden_class;
mod golden_expr;
mod golden_generator;
mod golden_module;
mod golden_split_extension;
mod golden_structure;
mod golden_template;
mod hermes_v1_emission;
mod regions_crafted;
mod split_module_records;
mod stack_and_scale_safety;
mod structure_cuts;
mod surface_and_surrogates;
