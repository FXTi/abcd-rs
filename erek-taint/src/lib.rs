//! # erek-taint — interprocedural IFDS taint analysis on `erek-ir`
//!
//! Engine-neutral taint-analysis library (`design/analysis.md`, `design/decisions.md`,
//! `ADR-26` §3) built as a client of `erek-analysis`'s
//! [`erek_analysis::dataflow::ifds::IfdsProblem`] tabulation solver:
//!
//! - [`fact`] — the fact domain: [`fact::Fact`] = `Λ` (zero fact) or a
//!   [`fact::TaintFact`] access path (`base` + `k`-capped field chain),
//!   applying strong or weak updates via the rungs 0–2 alias oracle ladder
//!   ([`oracle`]).
//! - [`names`] — callee-name resolution through global, module-import, and
//!   property load definition chains (`TryGetGlobal`/`LoadModuleVar`/`LoadProp` →
//!   qualified name candidates), parameterized on cold paths by [`platform::PlatformNameRules`].
//! - [`summary`] — builtin, framework, and user summary registry
//!   (`Map<(Sym, Arity), Summary>`): endpoint flows, clears, `is_alias`,
//!   callback gap specifications, `returns_primitive` / `json_stringify_like`
//!   flags, `exclusive` dispatch, negative caching, and hit/miss telemetry.
//! - [`gap`] — callback-gap propagation: summary call sites taking higher-order
//!   callbacks (`Array.prototype.map`, `forEach`, `Promise.prototype.then`, …)
//!   materialize synthetic call edges into resolved callback bodies and wire
//!   tainted formals and return values back to the summary result.
//! - [`platform`] and [`reactive`] — pluggable [`platform::TaintPlatformModel`]
//!   & [`platform::PlatformNameRules`] cold-path contracts and the monomorphic
//!   (`0` `dyn Trait`) [`reactive::ReactiveTaintIndex`] consumed by IFDS flows.
//! - [`problem`] — [`problem::TaintProblem`]: normal, call, return, and
//!   call-to-return flow functions driven by `Op::operands()`/`Op::has_result()`,
//!   explicit property/global/module/lexical/reactive transfer rules, sparse
//!   intraprocedural jumping, and exception-edge propagation.
//! - [`driver`] — source/sink configuration, [`driver::PreparedModule`]
//!   lifecycle preparation, solver execution, and witness-path reconstruction
//!   with source line/column attribution (`Inst.loc`).
//! - [`prototype`] — receiver prototype-family inference from allocation kinds,
//!   constant definition chains, and global-store provenance, resolving
//!   instance method calls (e.g. `arr.pop()` → `Array.prototype.pop`).
//!
//! Library `[dependencies]` reference only `erek-ir` and `erek-analysis`,
//! preserving strict format and framework independence.

#![forbid(unsafe_code)]
#![deny(missing_docs)]
#![cfg_attr(not(test), deny(clippy::unwrap_used))]

pub mod driver;
pub mod fact;
pub mod gap;
pub mod names;
pub mod oracle;
pub mod platform;
pub mod problem;
pub mod prototype;
pub mod reactive;
pub mod summary;

pub use driver::{
    PathStep, PreparedModule, SinkHit, SinkSpec, SourceSpec, TaintConfig, TaintReport, run_taint,
    run_taint_full, run_taint_prepared, run_taint_prepared_full,
};
pub use fact::{Fact, HeapKey, TaintBase, TaintFact, UNCAUGHT_EXCEPTION_VALUE};
pub use gap::GapCallGraph;
pub use oracle::Oracle;
pub use platform::{
    EmptyPlatformNameRules, JsBridgeRegistrationSpec, PlatformNameRules, ReactiveTaintBuildCtx,
    ReactiveTaintViewCtx, TaintPlatformModel,
};
pub use problem::TaintProblem;
pub use prototype::{FamilyAnswer, ProtoFamily, PrototypeResolver};
pub use reactive::ReactiveTaintIndex;
pub use summary::{
    CallbackGap, Endpoint, Flow, GapEnter, RegistryStats, Summary, SummaryRegistry,
    builtin_summaries,
};
