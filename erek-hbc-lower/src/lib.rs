//! SSA [`erek_ir::Module`] → Meta Hermes V1 (`v99`) `.hbc` lowerer and bytecode rewriter
//! (`ADR-26` §2.2, `#111`).
//!
//! Lowers verified `erek-ir` SSA modules—originating from Hermes `.hbc` (`v84`–`v99`),
//! OpenHarmony/ArkCompiler `.abc`, or standalone programmatic IR—into deterministic (`N20`)
//! Hermes V1 (`HbcVersion::V99`) `.hbc` binaries accepted by upstream `hermes` and `hbcdump`:
//!
//! 1. **Pre-Regalloc Coroutine Lowering**: Converts IR-level generators (`SuspendGenerator` /
//!    `ResumeGenerator` / `GetResumeMode`) and async functions (`Await` / `AwaitUncaught` /
//!    `AsyncFunctionEnter` / `AsyncResolve` / `AsyncReject`) into Hermes V1 lexical-environment
//!    state machines backed by `CreateGenerator` and `HermesBuiltin.spawnAsync`, while preserving
//!    already-lowered V1 coroutines with zero double-wrapping.
//! 2. **Dominance-Tree SSA Register Allocation & `N21` CSSA**: Colors SSA values via
//!    Hack–Grund–Goos dominance-tree chordal coloring (`r0` parallel-copy temp, `r1..=r5`
//!    `Reg8` staging scratches, optional `r6` lexical environment tracker) and lowers
//!    catch-handler `Phi`s via write-through CSSA stores without exception-edge splitting.
//! 3. **Exhaustive `v99` Instruction Selection**: Covers all `97` [`erek_ir::Op`] variants with
//!    zero wildcard arms, staging `Reg32` (`> 255`) operands via `MovLong`, staging `SHLocals`
//!    outgoing call frames via [`erek_hbc_isa::call_arg_reg_for`], and assigning dense inline
//!    cache slots (`0..=254`, saturating at `0xFF`).
//! 4. **Container & `DebugInfo` Assembly**: Emits `BytecodeFileHeader`, deduplicated string /
//!    `BigInt` / `RegExp` / V1 `ShapeTable` SLD pools, `CjsModuleEntry` & `FunctionSourceEntry`
//!    tables, `HBCExceptionHandlerInfo` intervals, V1 SLEB128 `DebugInfo`, and SHA-1 footers via
//!    [`erek_hbc_file::HbcBuilder`].

#![forbid(unsafe_code)]
#![deny(missing_docs)]
#![deny(unconditional_recursion)]
#![cfg_attr(not(test), deny(clippy::unwrap_used))]

mod copy_resolve;
mod coroutine_lower;
mod error;
mod isel;
mod layout;
mod module_lower;
mod pool;
mod regalloc;

pub use error::{LowerError, LowerOptions, LowerStats};
pub use module_lower::{lower_to_hbc_builder_v99, lower_to_hbc_v99, lower_to_hbc_v99_with_options};
