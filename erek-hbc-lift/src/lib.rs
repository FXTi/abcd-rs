//! Meta Hermes Bytecode (`.hbc` `v84`–`v99`) → frontend-neutral [`erek_ir::Module`]
//! SSA lifter (`ADR-26` §2, `#110`, `#111`).
//!
//! Converts decoded [`erek_hbc_file::HbcFile`] containers across Legacy Hermes
//! (`v84`, `v85`, `v89`, `v90`, `v94`, `v96`) and Hermes V1 (`v98`, `v99`) into
//! verified [`erek_ir::Module`] graphs (`erek_ir::verify_module(&module).is_ok()`):
//! - **Lossless `ADR-09` Strings & Literals**: preserves unpaired UTF-16 surrogates via
//!   `SymbolTable::intern_raw_mutf8`, `HbcBigInt` arbitrary-precision literals, compiled
//!   `RegExp` flags, Legacy `SLD` buffers, and V1 `ShapeTable` + `PutOwnBySlotIdx` /
//!   `GetOwnBySlotIdx` property recovery.
//! - **CommonJS & Metro Module Records**: maps dynamic filename and static numeric
//!   `CjsModuleEntry` tables + V1 `CallRequire` into [`erek_ir::ModuleRecord`] + carrier
//!   [`erek_ir::ClassData`].
//! - **Calling Convention, Classes & Environments**: lifts `FrameAbi::HERMES_DEFAULT`
//!   (`params[0]` = `this`, `params[1..]` = explicit formals), version-aware outgoing
//!   frame-tail calls (`CallerExtraRegistersAtEnd = 6` on `v84`–`v96`, `7` on `v98`–`v99`),
//!   `CreateThis` / `CreateThisForNew` + `Construct` / `CallWithNewTarget` + `SelectObject`,
//!   V1 ES6 `CreateBaseClass` / `CreateDerivedClass` + `#private` WeakMap brand checks, and
//!   captured lexical scope chains (`ADR-26` §3).
//! - **Structured Control, Exceptions & Coroutines**: builds CFGs and Braun SSA via
//!   [`erek_ir::ssa_build`], isolates `try`-protected register writes (`R2-D1`), preserves `NaN`
//!   semantics on `JNotLess*` branches, lifts `SwitchImm` / `UIntSwitchImm` / `StringSwitchImm`
//!   and `TypeOfIs` / `JmpTypeOfIs`, expands `for..of` / `IteratorClose` micro-diamonds, and
//!   lifts both Legacy VM coroutines and V1 state-machine generators / `spawnAsync` `Promise`s.
//! - **`N20` Parallel Determinism**: Rayon worker fragments replay encounter-ordered symbol and
//!   constant events in `0..fn_count` order so `parallel: true` and `parallel: false` produce
//!   bit-identical [`erek_ir::Module`] output (`modules_structurally_eq`).

#![forbid(unsafe_code)]
#![deny(missing_docs)]
#![cfg_attr(not(test), deny(clippy::unwrap_used))]

mod backend;
mod cfg;
mod debug;
mod diamond;
mod error;
mod helpers;
mod prescan;
mod translate;

use std::sync::atomic::{AtomicUsize, Ordering};

use rayon::prelude::*;

use erek_hbc_file::HbcFile;
use erek_ir::{Dialect, FuncId, Module};

use crate::backend::{
    FuncFragment, ParBackend, SeqBackend, SharedModuleBase, replay_and_merge_fragments,
};
use crate::helpers::synthesize_helpers;
use crate::prescan::prescan_module;
use crate::translate::lift_function;

pub use error::LiftError;

/// Default cumulative SLD literal element budget per lifted `.hbc` module
/// (`4,000,000` constant slots across `NewArrayWithBuffer` elements and
/// `NewObjectWithBuffer` key/value pairs).
pub const DEFAULT_MAX_SLD_ELEMENTS: usize = 4_000_000;

/// Configuration options controlling `.hbc` → [`erek_ir::Module`] lifting.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LiftOptions {
    /// Retain slack `Vec` capacity on lifted arenas and function/class records
    /// when immediate in-place optimization passes follow (`false` by default).
    pub retain_tail_capacity: bool,
    /// Lift function bodies in parallel across Rayon workers with deterministic
    /// `N20` event-stream replay (`true` by default).
    pub parallel: bool,
    /// Maximum cumulative serialized-literal (`SLD`) element slots materialized
    /// across the module (`NewArrayWithBuffer` charges `static_elements`,
    /// `NewObjectWithBuffer` charges `static_elements * 2`; defaults to
    /// [`DEFAULT_MAX_SLD_ELEMENTS`]).
    pub max_sld_elements: usize,
}

impl Default for LiftOptions {
    #[inline]
    fn default() -> Self {
        Self {
            retain_tail_capacity: false,
            parallel: true,
            max_sld_elements: DEFAULT_MAX_SLD_ELEMENTS,
        }
    }
}

/// Lift a decoded [`HbcFile`] (`v84`–`v99`) into an [`erek_ir::Module`] using
/// [`LiftOptions::default`].
pub fn lift_hbc(file: &HbcFile) -> Result<Module, LiftError> {
    lift_hbc_with_options(file, LiftOptions::default())
}

/// Lift a decoded [`HbcFile`] (`v84`–`v99`) into an [`erek_ir::Module`] with
/// explicit [`LiftOptions`].
pub fn lift_hbc_with_options(file: &HbcFile, options: LiftOptions) -> Result<Module, LiftError> {
    let mut module = Module::new();
    module.dialect = Dialect::DynamicEcma;

    let base = SharedModuleBase::build(file, &mut module);
    let prescan = prescan_module(
        file,
        &base.str_to_sym,
        base.wk.global,
        options.max_sld_elements,
        &mut module,
    )?;
    let fn_count = file.functions.len();

    if options.parallel && fn_count >= 2 {
        let base_sym_len = module.sym.len();
        let base_const_len = module.consts.len();
        let min_err_idx = AtomicUsize::new(usize::MAX);

        let results: Vec<Result<FuncFragment, LiftError>> = {
            let base_sym = &module.sym;
            let base_consts = &module.consts;
            (0..fn_count)
                .into_par_iter()
                .map(|fi| {
                    if min_err_idx.load(Ordering::Relaxed) < fi {
                        return Err(LiftError::InvalidGlobalCodeIndex {
                            index: 0,
                            function_count: 0,
                        });
                    }
                    let insn_hint = file.functions[fi].instructions.len();
                    let mut par_backend = ParBackend::new(&base, base_sym, base_consts, insn_hint);
                    match lift_function(
                        file,
                        fi,
                        &prescan,
                        &mut par_backend,
                        options.retain_tail_capacity,
                    ) {
                        Ok(fd) => Ok(FuncFragment {
                            fd,
                            arenas: par_backend.arenas,
                            events: par_backend.events,
                        }),
                        Err(err) => {
                            min_err_idx.fetch_min(fi, Ordering::Relaxed);
                            Err(err)
                        }
                    }
                })
                .collect()
        };

        let mut fragments = Vec::with_capacity(fn_count);
        for res in results {
            fragments.push(res?);
        }
        replay_and_merge_fragments(&mut module, base_sym_len, base_const_len, fragments)?;
    } else {
        module.functions.reserve(fn_count);
        for fi in 0..fn_count {
            let fd = {
                let mut seq_backend = SeqBackend {
                    base: &base,
                    module: &mut module,
                };
                lift_function(
                    file,
                    fi,
                    &prescan,
                    &mut seq_backend,
                    options.retain_tail_capacity,
                )?
            };
            module.functions.push(fd);
        }
    }

    synthesize_helpers(
        &mut module,
        &base,
        prescan.helpers,
        options.retain_tail_capacity,
    );

    // Populate `ClassData::methods` in deterministic `FuncId` order (`N20`).
    for (fi, fd) in module.functions.iter().enumerate() {
        module.classes[fd.class_id.index()]
            .methods
            .push(FuncId::new(fi as u32));
    }

    if !options.retain_tail_capacity {
        for cls in &mut module.classes {
            cls.methods.shrink_to_fit();
        }
        module.classes.shrink_to_fit();
        module.module_records.shrink_to_fit();
        module.functions.shrink_to_fit();
        module.blocks.shrink_to_fit();
        module.insts.shrink_to_fit();
        module.values.shrink_to_fit();
    }

    Ok(module)
}
