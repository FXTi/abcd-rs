//! # erek-analysis — static analysis infrastructure on `erek-ir`
//!
//! Engine-neutral, format-independent static analysis library
//! (`design/analysis.md`, `design/ir.md`, `ADR-26` §3): everything here
//! consumes only [`erek_ir`] (and `hashbrown` for compact index-only
//! deduplication), never container, ISA, lift, lower, optimizer, or
//! framework-model crates.
//!
//! Core module families:
//!
//! - [`builtins`] — canonical ECMA-262 built-in constructor, prototype family,
//!   array/function prototype method, primitive-return, callback-gap,
//!   container-extraction, and `console.*` telemetry classifiers.
//! - [`control`] — control-flow analyses: successor relations (`Normal` and
//!   exception-augmented) and reverse post-order delegated to [`erek_ir::cfg`],
//!   reachability, Georgiadis Semi-NCA dominators/post-dominators, coroutine
//!   pairing, and back-edge / natural-loop detection.
//! - [`dataflow`] — use-def chains, constant-string carrier analysis
//!   ([`dataflow::const_strings`]), the deterministic IFDS tabulation solver
//!   ([`dataflow::ifds`], with separated uncaught-exception edges and zero-copy
//!   [`dataflow::ifds::FlowSink::pass_through`]), alloc-site heap keying and
//!   concrete-singleton classification ([`dataflow::heap`], rung 0), the
//!   on-demand backward alias engine ([`dataflow::alias`], rung 1), and the
//!   whole-module `k=1` context-sensitive pointer analysis ([`dataflow::pta`],
//!   rung 2, co-evolving with the call graph).
//! - [`frame`] — the frontend-neutral frame-slot adapter: inspects each
//!   function's [`erek_ir::Dialect`] and [`erek_ir::FrameAbi`] to identify
//!   leading implicit `params` slots (`[func][new.target][this]`, `[this]`, or
//!   `H = 0` static frames) for interprocedural argument↔parameter binding.
//! - [`callgraph`] — the on-the-fly call graph, closed-dispatch prover
//!   ([`callgraph::closed_dispatch`]), and zero-vtable pre-indexed reactive
//!   component/channel model ([`callgraph::reactive::ReactiveModelIndex`]).
//! - [`module_link`] and [`lifecycle`] — pluggable multi-record module linking
//!   ([`module_link::SpecifierPolicy`]) and steady-state `while (*)` lifecycle
//!   harness synthesis ([`lifecycle::EntryPlan`]).
//!
//! See `erek-analysis/README.md` for the module map and precision ladder.

#![forbid(unsafe_code)]
#![deny(missing_docs)]
#![cfg_attr(not(test), deny(clippy::unwrap_used))]

pub mod builtins;
pub mod callgraph;
pub mod control;
pub mod dataflow;
pub mod frame;
pub mod lifecycle;
pub mod module_link;

pub use dataflow::heap;

#[cfg(test)]
mod testutil;
