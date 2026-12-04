//! Consolidated integration test suite for `erek-taint`.

mod common;

mod callback_and_carrier_edge_cases;
mod corridor_inductive;
mod flow_arms;
mod gap_names_mov_phi;
mod ifds_and_summary_soundness;
mod mechanisms;
mod prototype_arms;
mod pta_and_summary_scaling;
mod rung_matrix;
mod scopes_and_dispatch;
mod shallow_copy_and_telemetry;
mod summary_and_corridor_evolution;
mod taint_engine_conformance;
