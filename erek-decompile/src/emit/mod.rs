//! Stage C — emission (`design/decompile.md` §4.3): precedence-correct
//! expression printing, statement emission with indentation, module /
//! class / function emission, and loud fallback comments (never silent).
//!
//! ## Precedence-correct printing
//!
//! [`Expr::precedence`] drives a standard parenthesization rule: a
//! child prints parenthesized when its precedence is strictly below the
//! context's; right operands of left-associative operators use
//! `prec + 1`. Special cases: `**` is right-associative and a unary
//! left operand of `**` is always parenthesized (JS syntax rule);
//! unary minus applied to a unary operand is parenthesized (`- -x`,
//! never `--x`); object literals parenthesize inside any operator
//! context and at statement position; `yield` parenthesizes inside any
//! operator.
//!
//! ## Fallback honesty
//!
//! Every [`Stmt::Fallback`]/[`Stmt::Elided`]/[`Expr::Fallback`] and
//! every hard-7 plumbing node prints as an annotated comment with the
//! op name and source location — never silently dropped
//! (`design/decompile.md` §5, `design/decisions.md`).
//! [`DecompileStats::fallback_comments`] counts them per op for the
//! corpus gate.
//!
//! ## Emitter invariants
//!
//! - Lexical bindings that `folds::scope_fold` cannot prove single-run
//!   block-local hoist to function-top `let`/`var` declarations (`const`
//!   vs `let` requires cross-closure reassignment proofs).
//! - `SuperForwardAllArgs` prints `super(...arguments)`.
//! - Template literals emit backtick raw+cooked forms when both lists
//!   resolve, degrading loudly to cooked-only comments when raw arrays
//!   are absent.
//! - Multiple catch handlers per region (typed catches — no JS surface)
//!   merge into the single `catch` clause with explicit bindings.
//! - Vendor bigint inc/dec polymorphism (`5n--` → `4n`) has no corpus
//!   coverage under the pure `x - 1` form.
//! - `--ts` annotations reflect only what the format carries: signatures
//!   exist on ≤11-format files; 12+/24 functions keep bare parameter
//!   lists under the flag.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::io::Write;

use erek_ir::function::Loc;
use erek_ir::module::{ExportDecl, FunctionKind, ImportDecl, Module, Signature};
use erek_ir::op::{BinOp, CallKind, CmpOp, UnOp};
use erek_ir::ty::{DynPrim, StaticTy, Ty};
use erek_ir::{FuncId, Op, ValueDef};
use rayon::prelude::*;

use crate::consts::{
    ConstMethodRefCache, lit_of, render_lit_m, render_pool_string, render_sym_string, sym_str,
};
use crate::expr::{ArrayElem, Expr, IterOp, Lit, NodeStatus, ObjEntry};
use crate::folds::{self, FoldStats};
use crate::legalize::{Legalizer, is_legal_ident, sanitize};
use crate::names::DecompileIndex;
use crate::recover::{RecoveredFunc, Stmt, recover_func, recover_func_with_index};
use crate::structure::{Leaf, SNode, StructStats, structure_func};

mod decl;
mod expr;

mod stmt;
#[cfg(test)]
mod tests;

use expr::fmt_loc;

pub(crate) use stmt::escaped_temps;
pub(in crate::emit) use stmt::{InlineHeaderStyle, PrintRoot, PrintTask};
pub use stmt::{lex_decls, stmt_exprs};

/// Pluggable syntax-sugar extension for Stage-C emission and multi-module
/// `--split-modules` directory splitting (`ADR-26` §3).
///
/// Downstream framework model crates (under `feature = "decompile"`)
/// implement this trait to inspect pre-structured [`PreparedFunc`] bodies,
/// precompute nested component/class renderings into [`Emitter`]'s component
/// cache, and customize module-initializer emission without coupling
/// `erek-decompile` to platform frameworks.
pub trait DecompileExtension: std::fmt::Debug + Send + Sync {
    /// Optional default file extension (without leading dot, e.g. `Some("ets")`)
    /// used by [`crate::split::decompile_module_split`] when this extension is
    /// active.
    fn default_split_ext(&self) -> Option<&'static str> {
        None
    }

    /// Whether [`crate::split::decompile_module_split`] should omit the
    /// standard `// Decompiled by erek-decompile ...` comment preamble on split
    /// source files.
    fn suppress_split_preamble(&self) -> bool {
        false
    }

    /// Whether inline closure and method [`PreparedFunc`] entries should be
    /// retained across lookups (`peek_prepared`) rather than consumed once from
    /// the per-batch map.
    fn retain_inline_prepared(&self) -> bool {
        false
    }

    /// Top-level declaration names emitted directly by
    /// [`Self::try_emit_module_init`] for `pre`, allowing `--split-modules` to
    /// suppress redundant `let <Name>;` module-slot predeclarations while still
    /// reserving `<Name>` in the scope legalizer.
    fn main_suppressed_let_names(&self, _pre: &PreparedFunc) -> BTreeSet<String> {
        BTreeSet::new()
    }

    /// Precompute any nested component/class syntax-sugar renderings reachable
    /// from `func` before `func` is emitted, registering results via
    /// [`Emitter::insert_sugar_component`].
    fn precompute_components(&self, _em: &mut Emitter<'_>, _func: FuncId) {}

    /// Attempt to emit a module-initializer function (`func_main_0` or
    /// `FuncRole::ModuleInit`) at module top level.
    ///
    /// Returns `true` when handled and written to `out`, or `false` to fall back
    /// to standard top-level function emission.
    fn try_emit_module_init(
        &self,
        _em: &mut Emitter<'_>,
        _func: FuncId,
        _out: &mut String,
    ) -> bool {
        false
    }
}

/// Emitter options.
#[derive(Clone, Debug, Default)]
pub struct EmitOptions {
    /// Print `// line N` anchors before statements whose SSA value
    /// carries a source location.
    pub line_anchors: bool,
    /// TypeScript annotations from the IR `Signature` metadata (d-P8).
    /// Honest scope: the file format carries signatures only on
    /// ≤11-format files (format fact #A7 — 12+/24 functions emit BARE
    /// parameter lists under this flag, never fabricated `any`s), and
    /// JS sources declare `any` everywhere, so on a JS corpus the flag
    /// only adds `: any` on ≤11 fixtures. Static (ArkTS) annotations —
    /// including `Reference` types resolved through the module's class
    /// table — render as their TS names when present.
    pub ts: bool,
    /// Append a `func_main_0.call(this);` call after the top-level
    /// functions so the module entry point actually executes (the d-P4
    /// recompile gate needs it: the abc entry is invoked by the VM, but
    /// JS source declares it). The `.call(this)` passes the emitted
    /// file's own top-level receiver — the VM binds a script main's
    /// `this` to the global object, and a plain call would rebind it to
    /// `undefined` under es2abc's strict functions (N74). Off by
    /// default — human-facing output stays clean.
    pub call_entry: bool,
    /// Optional syntax-sugar / component recovery extension (`ADR-26` §3).
    /// `None` by default so baseline emission stays pure ECMAScript/TypeScript.
    pub extension: Option<std::sync::Arc<dyn DecompileExtension>>,
    /// Optional path normalization and bundle specifier policy for
    /// `--split-modules` (`None` uses [`crate::split::SplitPathPolicy::STANDARD`]).
    pub split_policy: Option<crate::split::SplitPathPolicy>,
}

/// Emission counters (the corpus gate prints them verbatim).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DecompileStats {
    /// Functions decompiled.
    pub functions: usize,
    /// Functions containing at least one fallback comment.
    pub functions_with_fallbacks: usize,
    /// Fallback comments per op (includes hard-7 plumbing).
    pub fallback_comments: BTreeMap<&'static str, usize>,
    /// Elided-guard comments per op.
    pub elided_comments: BTreeMap<&'static str, usize>,
    /// Classes reconstructed.
    pub classes: usize,
    /// Class methods emitted.
    pub class_methods: usize,
    /// Closures emitted inline.
    pub closures: usize,
    /// Aggregate structuring counters.
    pub structure: StructStats,
    /// Aggregate fold firing counters.
    pub folds: FoldStats,
    /// Function BODIES emitted (top-level + closures + class members +
    /// ctors; handlers re-emitted for split try wrappers count again —
    /// this is ≥ the module's function count).
    pub function_bodies: usize,
}

/// A decompiled module.
#[derive(Clone, Debug)]
pub struct DecompiledModule {
    /// The JS text.
    pub text: String,
    /// The counters.
    pub stats: DecompileStats,
}

/// Maximum total deduplicated instruction weight (`sum` of per-function
/// `block.insts.len().max(1)`) materialized as [`PreparedFunc`] ASTs in a
/// single parallel batch (`65,536`), preventing giant functions (`10k+`
/// instructions each) from pinning millions of AST nodes simultaneously while
/// allowing small getters/closures to batch efficiently up to
/// [`MAX_BATCH_PREPARED_FUNCS`].
pub(crate) const MAX_BATCH_PREPARED_INSTS: usize = 65_536;

/// Secondary cap on total deduplicated functions (roots + transitive inline
/// closures/methods) materialized as [`PreparedFunc`] ASTs in a single
/// parallel batch (`512`).
pub(crate) const MAX_BATCH_PREPARED_FUNCS: usize = 512;

/// Instruction-weight and function-count budget for parallel [`PreparedFunc`]
/// batching.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct BatchLimits {
    pub(crate) max_insts: usize,
    pub(crate) max_funcs: usize,
}

impl Default for BatchLimits {
    fn default() -> Self {
        Self {
            max_insts: MAX_BATCH_PREPARED_INSTS,
            max_funcs: MAX_BATCH_PREPARED_FUNCS,
        }
    }
}

/// Number of candidate functions scanned per parallel chunk during the
/// lightweight Stage-A orphan lexical-slot pass.
pub(crate) const ORPHAN_SCAN_BATCH: usize = 512;

/// Cap retained capacity of the reusable per-function string buffer (`1 MiB`)
/// so a single outlier function never pins a huge allocation across the run.
const MAX_RETAINED_FN_BUF: usize = 1024 * 1024;

/// Decompile a whole module to JS text.
pub fn decompile_module(module: &Module, opts: &EmitOptions) -> DecompiledModule {
    let mut buf = Vec::new();
    let stats = decompile_module_to_writer(module, opts, &mut buf).unwrap_or_default();
    let text = String::from_utf8(buf)
        .unwrap_or_else(|e| String::from_utf8_lossy(&e.into_bytes()).into_owned());
    DecompiledModule { text, stats }
}

/// Test-only helper exposing [`decompile_module`] with custom [`BatchLimits`].
#[cfg(test)]
pub(crate) fn decompile_module_with_limits(
    module: &Module,
    opts: &EmitOptions,
    limits: BatchLimits,
) -> DecompiledModule {
    let mut buf = Vec::new();
    let stats =
        decompile_module_to_writer_with_limits(module, opts, limits, &mut buf).unwrap_or_default();
    let text = String::from_utf8(buf)
        .unwrap_or_else(|e| String::from_utf8_lossy(&e.into_bytes()).into_owned());
    DecompiledModule { text, stats }
}

/// Stream a decompiled module directly to `out` without buffering all function
/// ASTs or the full module source text in memory.
///
/// Top-level functions and their transitive inline functions (closures, class
/// constructors/methods, object-shape methods, and extension-managed prototype
/// methods) are prepared in bounded parallel batches (`65,536` deduplicated
/// instructions / `512` functions), emitted in deterministic [`FuncId`] order,
/// written per function to `out`, and immediately dropped. Output bytes and
/// [`DecompileStats`] are 100% identical to [`decompile_module`].
pub fn decompile_module_to_writer<W: Write>(
    module: &Module,
    opts: &EmitOptions,
    out: &mut W,
) -> std::io::Result<DecompileStats> {
    decompile_module_to_writer_with_limits(module, opts, BatchLimits::default(), out)
}

pub(crate) fn decompile_module_to_writer_with_limits<W: Write>(
    module: &Module,
    opts: &EmitOptions,
    limits: BatchLimits,
    out: &mut W,
) -> std::io::Result<DecompileStats> {
    // Consumed functions: closure bodies, class ctors, and every
    // MethodRef in the const pool (emitted inline, never top-level).
    let index = DecompileIndex::build(module);
    let consumed = consumed_functions_cached(module, &index.const_method_refs);
    let inst_weights = precompute_func_inst_weights(module);
    let orphan_names = collect_module_orphan_lexenv_names(module, &index);

    let mut em = Emitter {
        module,
        index: Some(&index),
        opts,
        stats: DecompileStats::default(),
        fn_names: Legalizer::new(),
        current_fn_has_fallback: false,
        current_kind: FunctionKind::Function,
        class_depth: 0,
        hoisted: BTreeSet::new(),
        prepared: BTreeMap::new(),
        emitting_funcs: HashSet::new(),
        sugar_components: HashMap::new(),
        split_rewrite: None,
    };
    out.write_all("// Decompiled by erek-decompile (erek) — Stage B + emission v1.\n".as_bytes())?;
    out.write_all(
        "// Fallback honesty: `/* fallback Op … */` marks unrecoverable ops; `/* elided … */` marks deliberately dropped compiler guards.\n"
            .as_bytes(),
    )?;
    if opts.ts {
        out.write_all(
            "// TypeScript mode: annotations come from IR signatures (≤11-format files only, format fact #A7); functions without signatures keep bare parameter lists.\n"
                .as_bytes(),
        )?;
    }

    let slot_names = &index.slot_names;
    let primary_cid = (0..module.classes.len())
        .map(|i| erek_ir::ClassId::new(i as u32))
        .find(|&cid| {
            module
                .class(cid)
                .is_some_and(|c| c.role.is_global() || sym_str(module, c.descriptor) == "L_GLOBAL;")
        })
        .unwrap_or_else(|| erek_ir::ClassId::new(0));
    let record_env = index.per_class_env.as_ref().and_then(|m| {
        m.get(&primary_cid)
            .or_else(|| m.get(&erek_ir::ClassId::new(0)))
    });
    let fallback_cls_esm = (module.imports.is_empty()
        && module.exports.is_empty()
        && module.module_requests.is_empty())
    .then(|| module.class_es_module(primary_cid))
    .flatten();
    let eff_imports = fallback_cls_esm
        .map(|e| e.imports.as_slice())
        .unwrap_or(&module.imports);
    let eff_exports = fallback_cls_esm
        .map(|e| e.exports.as_slice())
        .unwrap_or(&module.exports);
    let eff_requests = fallback_cls_esm
        .map(|e| e.module_requests.as_slice())
        .unwrap_or(&module.module_requests);

    // Imports (1:1 enum mapping, plus side-effect-only module requests in exact
    // `[[RequestedModules]]` index order).
    let mut import_buf = String::new();
    emit_esm_imports(
        module,
        eff_imports,
        eff_exports,
        eff_requests,
        record_env.map(|env| env.import_locals.as_slice()),
        &mut em.fn_names,
        &|spec| render_sym_string(module, spec),
        &mut import_buf,
    );
    out.write_all(import_buf.as_bytes())?;

    // Global-binding name RESERVATION (the hoist itself is now
    // module-only — see below): `StoreGlobal`/`StoreGlobalRecord`/
    // `TryStoreGlobal` names must not collide with minted temporaries.
    // Module outputs still hoist `var name;` per name: undeclared
    // stores are an early error under es2abc's module mode (d-P4 — the
    // recompile gate found this: ReferenceError on every global store).
    // N72-C4: record stores (source-level `let`/`const`/`class` at
    // global scope) share this story — the module-scope `var` shadows
    // the global object inside the emitted module exactly like the
    // lexical record did (recover.rs `Stmt::GlobalStore` fold).
    let is_hermes_abi = module
        .functions
        .first()
        .is_some_and(|f| f.frame_abi == erek_ir::FrameAbi::HERMES_DEFAULT);
    let mut globals = BTreeSet::new();
    let mut record_globals = BTreeSet::new();
    for inst in &module.insts {
        match &inst.op {
            Op::TryStoreGlobal { name, .. } => {
                let n = sanitize(&sym_str(module, *name));
                if globals.insert(n.clone()) {
                    em.fn_names.reserve(&n);
                }
            }
            Op::StoreGlobal { name, .. } => {
                let n = sanitize(&sym_str(module, *name));
                em.fn_names.reserve(&n);
                if !is_hermes_abi {
                    globals.insert(n);
                }
            }
            Op::StoreGlobalRecord { name, .. } => {
                let n = sanitize(&sym_str(module, *name));
                if record_globals.insert(n.clone()) {
                    em.fn_names.reserve(&n);
                }
            }
            _ => {}
        }
    }
    for g in &globals {
        writeln!(out, "var {g};")?;
    }
    // N74 residual (decl-lex-configurable-global): a name stored ONLY
    // via StoreGlobalRecord is a source-level LEXICAL global
    // (let/const/class at script top level). A `var` hoist lowers to
    // `stglobalvar` under es2abc script mode — a REAL store that
    // clobbers a same-named configurable global-object property
    // (ark_js_vm overwrites it: `var Array;` made `this.Array` read
    // undefined). Hoist as `let` instead: `sttoglobalrecord`, the
    // declarative record — the global object stays untouched.
    for g in record_globals.difference(&globals) {
        writeln!(out, "let {g};")?;
    }
    // N74-W4: the hoisted `var` initializes the binding at module
    // evaluation, destroying the undeclared-read/TDZ windows (a sloppy
    // store creates the global AT the store; es2abc compiles function
    // bodies STRICT, so an undeclared STORE is itself a ReferenceError
    // — the hoist cannot simply be dropped, probe probe2.js). The
    // window is instead restored per-binding by
    // [`folds::late_decl_fold`], which converts the first root-level
    // store into the declaration (a function-scope `let` shadowing the
    // module `var`: reads before it throw the same ReferenceError).

    // Module-slot predeclarations (gap G2: `module_slot_names` resolves
    // the slot↔binding-name correspondence from file evidence — TDZ
    // guard names and stored definitions; evidence-free slots keep the
    // synthetic `m{index}` fallback). Declaring them at module scope
    // keeps the output strict-mode-parseable AND gives the trailing
    // `export { name }` records a binding to reference.
    let mut local_slots = BTreeSet::new();
    let mut unresolved_ns_slots = BTreeSet::new();
    for inst in &module.insts {
        match &inst.op {
            Op::LoadModuleVar {
                index: sidx,
                kind:
                    erek_ir::ModuleVarKind::Local
                    | erek_ir::ModuleVarKind::SendableLocal
                    | erek_ir::ModuleVarKind::SendableClass,
            }
            | Op::StoreModuleVar { index: sidx, .. } => {
                local_slots.insert(*sidx);
            }
            Op::GetModuleNamespace { index: ns_idx }
                if record_env
                    .and_then(|env| env.namespace_slots.get(ns_idx))
                    .is_none() =>
            {
                unresolved_ns_slots.insert(*ns_idx);
            }
            _ => {}
        }
    }
    // Top-level functions (computed ahead of local-slot predeclarations so an
    // active `DecompileExtension` can suppress duplicate `let <Struct>;` hoists
    // consistently with `--split-modules`).
    let top_funcs: Vec<FuncId> = (0..module.functions.len())
        .map(|i| FuncId::new(i as u32))
        .filter(|f| !consumed.contains(f))
        .collect();

    let mut suppressed_lets = BTreeSet::new();
    let mut pre_prepared_inits: BTreeMap<FuncId, PreparedFunc> = BTreeMap::new();
    if !opts.call_entry
        && !local_slots.is_empty()
        && let Some(ext) = opts.extension.as_deref()
    {
        let init_funcs: Vec<FuncId> = top_funcs
            .iter()
            .copied()
            .filter(|&f| {
                module.func(f).is_some_and(|fd| {
                    fd.role.is_module_init() || sym_str(module, fd.name) == "func_main_0"
                })
            })
            .collect();
        match init_funcs.as_slice() {
            [] => {}
            &[f] => {
                let pre = prepare_func_only(module, Some(&index), f, true);
                suppressed_lets.extend(ext.main_suppressed_let_names(&pre));
                pre_prepared_inits.insert(f, pre);
            }
            _ => {
                let prepared_inits: Vec<(FuncId, PreparedFunc)> = init_funcs
                    .into_par_iter()
                    .map(|f| (f, prepare_func_only(module, Some(&index), f, true)))
                    .collect();
                for (f, pre) in prepared_inits {
                    suppressed_lets.extend(ext.main_suppressed_let_names(&pre));
                    pre_prepared_inits.insert(f, pre);
                }
            }
        }
    }
    for sname in &suppressed_lets {
        em.fn_names.reserve(sname);
    }

    let mut declared_module_locals = suppressed_lets;
    for s in &local_slots {
        let name = record_env
            .and_then(|env| env.local_slots.get(s))
            .or_else(|| slot_names.get(s))
            .cloned()
            .unwrap_or_else(|| crate::names::module_slot_fallback(*s));
        em.fn_names.reserve(&name);
        if declared_module_locals.insert(name.clone()) {
            writeln!(out, "let {name};")?;
        }
    }
    for ns_idx in &unresolved_ns_slots {
        let name = crate::names::namespace_fallback(*ns_idx);
        em.fn_names.reserve(&name);
        if declared_module_locals.insert(name.clone()) {
            writeln!(out, "let {name};")?;
        }
    }

    // Orphan lexical-slot predeclarations (G1; see
    // `orphan_lexenv_names_in_func`).
    for name in orphan_names {
        em.fn_names.reserve(&name);
        writeln!(out, "let {name}; /* orphan lexenv slot (G1) */")?;
    }

    // Emit top-level functions in bounded parallel batches.
    let mut entry_call: Option<String> = None;
    let mut fn_buf = String::new();
    let mut cursor = 0usize;
    while cursor < top_funcs.len() {
        let (take, batch_fids) = next_bounded_top_batch_cached(
            module,
            &index.const_method_refs,
            &inst_weights,
            &top_funcs[cursor..],
            limits,
        );
        let chunk = &top_funcs[cursor..cursor + take];
        cursor += take;
        let mut reused_batch: BTreeMap<FuncId, PreparedFunc> = BTreeMap::new();
        let mut to_prepare: Vec<FuncId> = Vec::with_capacity(batch_fids.len());
        for fid in batch_fids {
            let top_level = !consumed.contains(&fid);
            if let Some(pre) = pre_prepared_inits.remove(&fid) {
                if pre.top_level == top_level {
                    reused_batch.insert(fid, pre);
                    continue;
                }
                pre_prepared_inits.insert(fid, pre);
            }
            to_prepare.push(fid);
        }
        if !to_prepare.is_empty() {
            let prepared_batch: Vec<(FuncId, PreparedFunc)> = to_prepare
                .into_par_iter()
                .map(|fid| {
                    let top_level = !consumed.contains(&fid);
                    (fid, prepare_func_only(module, Some(&index), fid, top_level))
                })
                .collect();
            reused_batch.extend(prepared_batch);
        }
        folds::desugar_hbc_v1_coroutines(module, &mut reused_batch);
        em.prepared = reused_batch;

        for &f in chunk {
            fn_buf.clear();
            if let Some(ext) = opts.extension.as_deref() {
                ext.precompute_components(&mut em, f);
            }
            let is_module_init = module.func(f).is_some_and(|fd| {
                fd.role.is_module_init() || sym_str(module, fd.name) == "func_main_0"
            });
            if !opts.call_entry
                && is_module_init
                && opts
                    .extension
                    .as_deref()
                    .is_some_and(|ext| ext.try_emit_module_init(&mut em, f, &mut fn_buf))
            {
                em.sugar_components.clear();
                out.write_all(fn_buf.as_bytes())?;
                if fn_buf.capacity() > MAX_RETAINED_FN_BUF {
                    fn_buf = String::new();
                }
                continue;
            }
            let emitted = em.emit_top_level_function(f, &mut fn_buf);
            if opts.call_entry && (is_module_init || emitted.1 == "func_main_0") {
                entry_call = Some(emitted.0);
            }
            if opts.extension.is_some() {
                em.sugar_components.clear();
            }
            out.write_all(fn_buf.as_bytes())?;
            if fn_buf.capacity() > MAX_RETAINED_FN_BUF {
                fn_buf = String::new();
            }
        }
        // Drop any remaining ASTs in this batch (e.g. skipped synthetic extension methods)
        // before starting the next batch.
        em.prepared.clear();
        em.sugar_components.clear();
    }

    // The recompile gate: invoke the module entry point WITH the
    // script-level receiver. The VM binds a script main's `this` to
    // the global object at entry (ark sloppy script semantics; the
    // this-role frame slot, erek_ir::frame) — a plain call would give
    // the wrapper `undefined` under es2abc's strict functions (N74:
    // test262 dream-gate class `top-level-this-undefined`). The
    // emitted file's own top-level `this` is exactly that receiver:
    // globalThis in a script, undefined in a module (matching module
    // semantics — the plain call already behaved correctly there).
    if let Some(name) = entry_call {
        writeln!(out, "{name}.call(this);")?;
    }

    // Exports (1:1 enum mapping). The local side is a module-scope
    // binding (resolved G2 slot names included); the `as` side is a
    // ModuleExportName — an IdentifierName, reserved words legal.
    let export_index = ExportLocalIndex::build(module, eff_exports, record_env);
    for exp in eff_exports {
        match exp {
            ExportDecl::Local {
                local_name,
                export_name,
            } => {
                let local = export_index.resolve(&sym_str(module, *local_name));
                let export = module_facing_name(module, &sym_str(module, *export_name));
                if local == export {
                    writeln!(out, "export {{ {local} }};")?;
                } else {
                    writeln!(out, "export {{ {local} as {export} }};")?;
                }
            }
            ExportDecl::Indirect {
                export_name,
                import_name,
                module_request,
            } => {
                let import = module_facing_name(module, &sym_str(module, *import_name));
                let export = module_facing_name(module, &sym_str(module, *export_name));
                let spec = render_sym_string(module, *module_request);
                writeln!(out, "export {{ {import} as {export} }} from {spec};")?;
            }
            ExportDecl::Star { module_request } => {
                let spec = render_sym_string(module, *module_request);
                writeln!(out, "export * from {spec};")?;
            }
        }
    }

    out.flush()?;
    Ok(em.stats)
}

/// Emit ES `import` declarations and side-effect-only `import "spec";` requests
/// in exact `module_requests` (`[[RequestedModules]]`) evaluation order, using
/// `import_locals` to disambiguate any import bindings colliding with module-top
/// declarations (`import { foo as foo$1 }`).
#[allow(
    clippy::too_many_arguments,
    reason = "ESM import emitter coordinates module pool, import/export/request slices, disambiguated locals, legalizer, and specifier formatter"
)]
pub(crate) fn emit_esm_imports(
    module: &Module,
    imports: &[ImportDecl],
    exports: &[ExportDecl],
    module_requests: &[erek_ir::module::ModuleRequest],
    import_locals: Option<&[String]>,
    fn_names: &mut Legalizer,
    resolve_spec: &dyn Fn(erek_ir::Sym) -> String,
    out: &mut String,
) {
    let mut indirect_or_star = HashSet::new();
    for exp in exports {
        match exp {
            ExportDecl::Indirect { module_request, .. } | ExportDecl::Star { module_request } => {
                indirect_or_star.insert(*module_request);
            }
            ExportDecl::Local { .. } => {}
        }
    }

    let emit_one_import =
        |imp_idx: usize, imp: &ImportDecl, fn_names: &mut Legalizer, out: &mut String| match imp {
            ImportDecl::Regular {
                local_name,
                import_name,
                module_request,
            } => {
                let local = import_locals
                    .and_then(|v| v.get(imp_idx))
                    .cloned()
                    .unwrap_or_else(|| sanitize(&sym_str(module, *local_name)));
                let import = module_facing_name(module, &sym_str(module, *import_name));
                let spec = resolve_spec(*module_request);
                fn_names.reserve(&local);
                if import == "default" && is_legal_ident(&local) {
                    out.push_str(&format!("import {local} from {spec};\n"));
                } else if local == import && is_legal_ident(&local) {
                    out.push_str(&format!("import {{ {local} }} from {spec};\n"));
                } else {
                    out.push_str(&format!("import {{ {import} as {local} }} from {spec};\n"));
                }
            }
            ImportDecl::Namespace {
                local_name,
                module_request,
            } => {
                let local = import_locals
                    .and_then(|v| v.get(imp_idx))
                    .cloned()
                    .unwrap_or_else(|| sanitize(&sym_str(module, *local_name)));
                let spec = resolve_spec(*module_request);
                fn_names.reserve(&local);
                out.push_str(&format!("import * as {local} from {spec};\n"));
            }
        };

    let mut imports_by_req: HashMap<erek_ir::Sym, Vec<usize>> =
        HashMap::with_capacity(imports.len());
    for (imp_idx, imp) in imports.iter().enumerate() {
        let req_sym = match imp {
            ImportDecl::Regular { module_request, .. }
            | ImportDecl::Namespace { module_request, .. } => *module_request,
        };
        imports_by_req.entry(req_sym).or_default().push(imp_idx);
    }

    let mut emitted_imp = vec![false; imports.len()];
    let mut seen_req_specs = HashSet::new();
    for req in module_requests {
        if !seen_req_specs.insert(req.specifier) {
            continue;
        }
        if let Some(indices) = imports_by_req.get(&req.specifier) {
            for &imp_idx in indices {
                emitted_imp[imp_idx] = true;
                emit_one_import(imp_idx, &imports[imp_idx], fn_names, out);
            }
        } else if !indirect_or_star.contains(&req.specifier) {
            let spec = resolve_spec(req.specifier);
            out.push_str(&format!("import {spec};\n"));
        }
    }

    for (imp_idx, imp) in imports.iter().enumerate() {
        if !emitted_imp[imp_idx] {
            emit_one_import(imp_idx, imp, fn_names, out);
        }
    }
}

/// A module-facing name (`export { x as NAME }`, `import { NAME as x }`) is an
/// ES2022 `ModuleExportName` (`IdentifierName` or `StringLiteral`): reserved
/// words are legal unquoted (`as default`), and non-identifier names emit as
/// quoted string literals (`export { x as "a-b" }`) rather than mangling the
/// public export contract.
pub(crate) fn module_facing_name(module: &Module, raw: &str) -> String {
    if crate::legalize::is_ident_name(raw) {
        raw.to_string()
    } else {
        render_pool_string(module, raw)
    }
}

/// Pre-indexed `ExportDecl::Local` lookup table for one `EsModule` record
/// (`#103` `P3-DEC-1`), resolving each local export binding in `O(1)` amortized
/// (`O(|exports| + |local_slots|)` total) while preserving exact deterministic
/// emission order (`N20`).
///
/// When `raw_local` is a compiler-synthetic default export tag (such as
/// `*default*`) whose local module slot already resolved to a concrete binding
/// in `record_env`, resolves the export clause to that slot identifier instead
/// of declaring a second uninitialized `let _default_;`.
pub(crate) struct ExportLocalIndex<'a> {
    env: Option<&'a crate::names::RecordModuleEnv>,
    env_local_names: HashSet<&'a str>,
    slot_by_raw_local: HashMap<String, u32>,
    all_sanitized: HashSet<String>,
}

impl<'a> ExportLocalIndex<'a> {
    pub(crate) fn build(
        module: &Module,
        exports: &[ExportDecl],
        record_env: Option<&'a crate::names::RecordModuleEnv>,
    ) -> Self {
        let Some(env) = record_env else {
            return Self {
                env: None,
                env_local_names: HashSet::new(),
                slot_by_raw_local: HashMap::new(),
                all_sanitized: HashSet::new(),
            };
        };
        let env_local_names: HashSet<&'a str> =
            env.local_slots.values().map(String::as_str).collect();
        let mut slot_by_raw_local: HashMap<String, u32> = HashMap::new();
        let mut all_sanitized: HashSet<String> = HashSet::new();
        let mut next_slot: usize = 0;
        for exp in exports {
            if let ExportDecl::Local { local_name, .. } = exp {
                let r = sym_str(module, *local_name);
                all_sanitized.insert(sanitize(&r));
                if let std::collections::hash_map::Entry::Vacant(e) = slot_by_raw_local.entry(r) {
                    if let Ok(slot_u32) = u32::try_from(next_slot) {
                        e.insert(slot_u32);
                    }
                    next_slot = next_slot.saturating_add(1);
                }
            }
        }
        Self {
            env: Some(env),
            env_local_names,
            slot_by_raw_local,
            all_sanitized,
        }
    }

    #[inline]
    pub(crate) fn resolve(&self, raw_local: &str) -> String {
        let sanitized = sanitize(raw_local);
        let Some(env) = self.env else {
            return sanitized;
        };
        if self.env_local_names.contains(sanitized.as_str()) {
            return sanitized;
        }
        if let Some(&slot_idx) = self.slot_by_raw_local.get(raw_local)
            && let Some(resolved) = env.local_slots.get(&slot_idx)
            && !self.all_sanitized.contains(resolved.as_str())
        {
            return resolved.clone();
        }
        sanitized
    }
}

/// The functions a module emits INLINE (closure bodies, class ctors,
/// and MethodRefs in DefineClass member buffers) — everything else
/// emits top-level. Self-referential `DefineFunc(f)` inside `f` and
/// unreachable mutual `DefineFunc` cycles keep a deterministic cycle-entry
/// root top-level so no function is ever dropped (`#87.5`).
pub fn consumed_functions(module: &Module) -> std::collections::BTreeSet<FuncId> {
    let method_refs = ConstMethodRefCache::build(module);
    consumed_functions_cached(module, &method_refs)
}

pub(crate) fn consumed_functions_cached(
    module: &Module,
    method_refs: &ConstMethodRefCache,
) -> std::collections::BTreeSet<FuncId> {
    let n = module.functions.len();
    let mut block_owner: std::collections::HashMap<erek_ir::BlockId, FuncId> =
        std::collections::HashMap::new();
    for (fi, fd) in module.functions.iter().enumerate() {
        let fid = FuncId::new(fi as u32);
        for &bid in &fd.blocks {
            block_owner.entry(bid).or_insert(fid);
        }
    }

    let mut edges: Vec<BTreeSet<FuncId>> = vec![BTreeSet::new(); n];
    let mut orphan_consumed: BTreeSet<FuncId> = BTreeSet::new();

    let mut record_target = |owner: Option<FuncId>, target: FuncId| {
        if let Some(own) = owner {
            if target != own && target.index() < n {
                edges[own.index()].insert(target);
            } else if target.index() >= n {
                orphan_consumed.insert(target);
            }
        } else {
            orphan_consumed.insert(target);
        }
    };

    for inst in &module.insts {
        let owner = block_owner.get(&inst.block).copied();
        match &inst.op {
            Op::DefineFunc { body, .. } => {
                record_target(owner, *body);
            }
            Op::DefineClass(cls) | Op::DefineSendableClass(cls) => {
                record_target(owner, cls.ctor);
                for &target in method_refs.get(cls.members) {
                    record_target(owner, target);
                }
            }
            Op::AllocObject { shape } => {
                for &target in method_refs.get(*shape) {
                    record_target(owner, target);
                }
            }
            _ => {}
        }
    }

    let mut in_degree = vec![0usize; n];
    for children in &edges {
        for &c in children {
            in_degree[c.index()] += 1;
        }
    }

    let mut consumed: BTreeSet<FuncId> = orphan_consumed.clone();
    let mut visited = vec![false; n];
    let mut stack: Vec<FuncId> = Vec::new();

    for &oc in &orphan_consumed {
        if oc.index() < n && !visited[oc.index()] {
            visited[oc.index()] = true;
            stack.push(oc);
        }
    }
    for (fi, &deg) in in_degree.iter().enumerate() {
        if deg == 0 && !visited[fi] {
            visited[fi] = true;
            stack.push(FuncId::new(fi as u32));
        }
    }

    let drain_stack =
        |stack: &mut Vec<FuncId>, visited: &mut [bool], consumed: &mut BTreeSet<FuncId>| {
            while let Some(cur) = stack.pop() {
                let Some(children) = edges.get(cur.index()) else {
                    continue;
                };
                for &child in children {
                    let ci = child.index();
                    if ci < n && !visited[ci] {
                        visited[ci] = true;
                        consumed.insert(child);
                        stack.push(child);
                    }
                }
            }
        };

    drain_stack(&mut stack, &mut visited, &mut consumed);

    // Any remaining unvisited functions belong to pure inline cycles with no
    // external non-cycle parent: keep the smallest `FuncId` of each component
    // top-level (`!consumed`) and mark the rest `consumed`.
    for fi in 0..n {
        if !visited[fi] {
            visited[fi] = true;
            stack.push(FuncId::new(fi as u32));
            drain_stack(&mut stack, &mut visited, &mut consumed);
        }
    }

    consumed
}

/// Test-only helper delegating single-root `MethodRef` extraction to
/// [`ConstMethodRefCache`].
#[cfg(test)]
pub(crate) fn collect_method_refs(
    module: &Module,
    root_cid: erek_ir::ConstId,
    out: &mut BTreeSet<FuncId>,
) {
    out.extend(
        ConstMethodRefCache::build(module)
            .get(root_cid)
            .iter()
            .copied(),
    );
}

/// Compute the instruction weight of `fid` (`sum` of `block.insts.len().max(1)`
/// across `fd.blocks`, minimum `1` for valid functions and `0` for foreign/invalid
/// [`FuncId`]s).
pub(crate) fn func_inst_weight(module: &Module, fid: FuncId) -> usize {
    let Some(fd) = module.func(fid) else {
        return 0;
    };
    let mut total = 0usize;
    for &bid in &fd.blocks {
        let w = module.block(bid).map_or(1, |b| b.insts.len().max(1));
        total = total.saturating_add(w);
    }
    total.max(1)
}

/// Precompute [`func_inst_weight`] for every function in `module` into a dense
/// `Vec<u32>` of length `module.functions.len()`.
pub(crate) fn precompute_func_inst_weights(module: &Module) -> Vec<u32> {
    (0..module.functions.len())
        .map(|i| func_inst_weight(module, FuncId::new(i as u32)).min(u32::MAX as usize) as u32)
        .collect()
}

#[inline]
fn cached_inst_weight(inst_weights: &[u32], fid: FuncId) -> usize {
    inst_weights.get(fid.index()).copied().unwrap_or(0) as usize
}

/// Try to insert `roots` and all inline functions transitively referenced from
/// them (`DefineFunc`, `DefineClass`/`DefineSendableClass` ctor & `MethodRef`
/// members, and `AllocObject` shape `MethodRef`s) into `visited` using an
/// explicit heap workstack and cycle guard, accumulating newly admitted
/// instruction weights from `inst_weights` into `batch_inst_weight`.
///
/// Functions already present in `visited` are skipped without re-walking their
/// bodies or double-counting their weight. When `abort_over` is `Some(limits)`
/// and `visited.len() > limits.max_funcs || *batch_inst_weight > limits.max_insts`,
/// rolls back every [`FuncId`] added by this call, restores `*batch_inst_weight`,
/// and returns `false` (leaving `visited` and `*batch_inst_weight` untouched).
pub(crate) fn try_extend_batch_funcs_cached(
    module: &Module,
    method_refs: &ConstMethodRefCache,
    inst_weights: &[u32],
    roots: &[FuncId],
    visited: &mut BTreeSet<FuncId>,
    batch_inst_weight: &mut usize,
    abort_over: Option<BatchLimits>,
) -> bool {
    try_extend_batch_funcs_split_cached(
        module,
        method_refs,
        inst_weights,
        roots,
        visited,
        batch_inst_weight,
        abort_over,
        &BTreeSet::new(),
    )
}

#[allow(
    clippy::too_many_arguments,
    reason = "split batch extender threads module, cached method refs, instruction weights, roots, visited set, budget, and foreign record-entry barrier set"
)]
pub(crate) fn try_extend_batch_funcs_split_cached(
    module: &Module,
    method_refs: &ConstMethodRefCache,
    inst_weights: &[u32],
    roots: &[FuncId],
    visited: &mut BTreeSet<FuncId>,
    batch_inst_weight: &mut usize,
    abort_over: Option<BatchLimits>,
    stop_at: &BTreeSet<FuncId>,
) -> bool {
    let orig_weight = *batch_inst_weight;
    let mut added_weight = 0usize;
    let mut added: Vec<FuncId> = Vec::new();
    let mut stack: Vec<FuncId> = Vec::new();

    let exceeds = |visited_len: usize, cur_weight: usize| -> bool {
        abort_over.is_some_and(|lim| visited_len > lim.max_funcs || cur_weight > lim.max_insts)
    };

    for &r in roots {
        if visited.insert(r) {
            added.push(r);
            stack.push(r);
            added_weight = added_weight.saturating_add(cached_inst_weight(inst_weights, r));
            let cur_weight = orig_weight.saturating_add(added_weight);
            if exceeds(visited.len(), cur_weight) {
                for f in added {
                    visited.remove(&f);
                }
                *batch_inst_weight = orig_weight;
                return false;
            }
        }
    }

    while let Some(fid) = stack.pop() {
        let Some(fd) = module.func(fid) else {
            continue;
        };
        for &bid in &fd.blocks {
            let Some(block) = module.block(bid) else {
                continue;
            };
            for &iid in &block.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::DefineFunc { body, .. } => {
                        if !stop_at.is_empty()
                            && stop_at.contains(body)
                            && module.func(*body).map(|f| f.class_id) != Some(fd.class_id)
                        {
                            continue;
                        }
                        if visited.insert(*body) {
                            added.push(*body);
                            stack.push(*body);
                            added_weight = added_weight
                                .saturating_add(cached_inst_weight(inst_weights, *body));
                        }
                    }
                    Op::DefineClass(cls) | Op::DefineSendableClass(cls) => {
                        if visited.insert(cls.ctor) {
                            added.push(cls.ctor);
                            stack.push(cls.ctor);
                            added_weight = added_weight
                                .saturating_add(cached_inst_weight(inst_weights, cls.ctor));
                        }
                        for &m in method_refs.get(cls.members) {
                            if visited.insert(m) {
                                added.push(m);
                                stack.push(m);
                                added_weight = added_weight
                                    .saturating_add(cached_inst_weight(inst_weights, m));
                            }
                        }
                    }
                    Op::AllocObject { shape } => {
                        for &m in method_refs.get(*shape) {
                            if visited.insert(m) {
                                added.push(m);
                                stack.push(m);
                                added_weight = added_weight
                                    .saturating_add(cached_inst_weight(inst_weights, m));
                            }
                        }
                    }
                    _ => {}
                }
                let cur_weight = orig_weight.saturating_add(added_weight);
                if exceeds(visited.len(), cur_weight) {
                    for f in added {
                        visited.remove(&f);
                    }
                    *batch_inst_weight = orig_weight;
                    return false;
                }
            }
        }
    }
    *batch_inst_weight = orig_weight.saturating_add(added_weight);
    true
}

#[cfg(test)]
pub(crate) fn try_extend_batch_funcs(
    module: &Module,
    inst_weights: &[u32],
    roots: &[FuncId],
    visited: &mut BTreeSet<FuncId>,
    batch_inst_weight: &mut usize,
    abort_over: Option<BatchLimits>,
) -> bool {
    let method_refs = ConstMethodRefCache::build(module);
    try_extend_batch_funcs_cached(
        module,
        &method_refs,
        inst_weights,
        roots,
        visited,
        batch_inst_weight,
        abort_over,
    )
}

/// Collect `roots` plus every inline [`FuncId`] transitively referenced from
/// them in deterministic ascending [`FuncId`] order.
#[cfg(test)]
pub(crate) fn collect_batch_funcs(module: &Module, roots: &[FuncId]) -> Vec<FuncId> {
    let method_refs = ConstMethodRefCache::build(module);
    let inst_weights = precompute_func_inst_weights(module);
    let mut visited = BTreeSet::new();
    let mut weight = 0usize;
    let _ = try_extend_batch_funcs_cached(
        module,
        &method_refs,
        &inst_weights,
        roots,
        &mut visited,
        &mut weight,
        None,
    );
    visited.into_iter().collect()
}

/// Select a non-empty prefix `&top_funcs[..take]` (`take >= 1` whenever
/// `!top_funcs.is_empty()`) whose deduplicated transitive function set stays
/// within `limits` (`max_insts` and `max_funcs`), always taking at least
/// `top_funcs[0]` even if that single root + its transitive inline closures
/// exceed `limits`, returning `(take, batch_fids)`.
pub(crate) fn next_bounded_top_batch_cached(
    module: &Module,
    method_refs: &ConstMethodRefCache,
    inst_weights: &[u32],
    top_funcs: &[FuncId],
    limits: BatchLimits,
) -> (usize, Vec<FuncId>) {
    next_bounded_top_batch_split_cached(
        module,
        method_refs,
        inst_weights,
        top_funcs,
        limits,
        &BTreeSet::new(),
    )
}

pub(crate) fn next_bounded_top_batch_split_cached(
    module: &Module,
    method_refs: &ConstMethodRefCache,
    inst_weights: &[u32],
    top_funcs: &[FuncId],
    limits: BatchLimits,
    stop_at: &BTreeSet<FuncId>,
) -> (usize, Vec<FuncId>) {
    let mut visited = BTreeSet::new();
    let mut batch_inst_weight = 0usize;
    let mut take = 0usize;
    for (idx, &root) in top_funcs.iter().enumerate() {
        let cap = (idx > 0).then_some(limits);
        let ok = if stop_at.is_empty() {
            try_extend_batch_funcs_cached(
                module,
                method_refs,
                inst_weights,
                &[root],
                &mut visited,
                &mut batch_inst_weight,
                cap,
            )
        } else {
            try_extend_batch_funcs_split_cached(
                module,
                method_refs,
                inst_weights,
                &[root],
                &mut visited,
                &mut batch_inst_weight,
                cap,
                stop_at,
            )
        };
        if !ok {
            break;
        }
        take = idx + 1;
        if visited.len() >= limits.max_funcs || batch_inst_weight >= limits.max_insts {
            break;
        }
    }
    (take, visited.into_iter().collect())
}

#[cfg(test)]
pub(crate) fn next_bounded_top_batch(
    module: &Module,
    inst_weights: &[u32],
    top_funcs: &[FuncId],
    limits: BatchLimits,
) -> (usize, Vec<FuncId>) {
    let method_refs = ConstMethodRefCache::build(module);
    next_bounded_top_batch_cached(module, &method_refs, inst_weights, top_funcs, limits)
}

/// Stateful Stage-C source emitter shared across top-level functions, inline
/// closures/classes, and [`DecompileExtension`] syntax-sugar hooks.
pub struct Emitter<'m> {
    pub(crate) module: &'m Module,
    pub(crate) index: Option<&'m DecompileIndex>,
    pub(crate) opts: &'m EmitOptions,
    pub(crate) stats: DecompileStats,
    /// Module-scope name legalizer (top-level function names).
    pub(crate) fn_names: Legalizer,
    pub(crate) current_fn_has_fallback: bool,
    /// The kind of the function currently being emitted (`yield` is
    /// only printable inside generator kinds; in plain async functions
    /// the `SuspendGenerator` op is async machinery — R4).
    pub(crate) current_kind: FunctionKind,
    /// Nesting depth of class-body emission (private names are only
    /// printable `#x` inside a class body; es2abc's out-of-class
    /// instance initializers print the loud string-key fallback).
    pub(crate) class_depth: usize,
    /// Temporaries of the CURRENT function whose uses escape their
    /// declaration's structured block (JS `const`/`let`/`class` are
    /// block-scoped; SSA dominance is not block-aligned). They are
    /// hoisted: `var name;` at the function top, `name = value;` at
    /// the original site. (d-P4 dream gate: `ReferenceError: _funcObj$1
    /// is not defined` — a class declared inside a `try` block, used
    /// after it.)
    pub(crate) hoisted: BTreeSet<String>,
    /// Bounded batch of precomputed per-function Stage A + Stage B + Folds
    /// outputs. Entries are removed (never cloned) on first emission and
    /// dropped immediately after each function finishes emitting; the `< 0.1%`
    /// tail-duplicated inline closures re-run `prepare_func_only` on demand.
    pub(crate) prepared: BTreeMap<FuncId, PreparedFunc>,
    /// Active function emission stack to break cyclic `DefineFunc` / `MethodRef`
    /// inline chains without stack overflow (`#87.5`).
    pub(crate) emitting_funcs: HashSet<FuncId>,
    /// Precomputed component/class syntax-sugar outputs keyed by
    /// `(ctor, var_name)` so [`Emitter::step_start_class`] splices extension
    /// renderings without mutual call-graph cycles.
    pub(crate) sugar_components: HashMap<(FuncId, String), (String, DecompileStats, bool)>,
    /// Optional per-record `require(...)` specifier rewrite context active
    /// during `--split-modules` emission (`None` in single-file mode).
    pub(crate) split_rewrite: Option<crate::split_records::SplitRequireContext<'m>>,
}

/// Precomputed per-function Stage A → Stage B → desugar-folds bundle.
#[derive(Clone, Debug)]
pub struct PreparedFunc {
    /// Whether `late_decl_fold` prepared this body for top-level emission.
    pub top_level: bool,
    /// Stage-A recovered function metadata, parameters, and block statements.
    pub rf: RecoveredFunc,
    /// Stage-B structured and folded statement tree.
    pub body: Vec<SNode>,
    /// Structuring counters accumulated while building `body`.
    pub struct_stats: StructStats,
    /// Desugar-fold counters accumulated while folding `body`.
    pub fold_stats: FoldStats,
}

impl PreparedFunc {
    /// Borrow the Stage-A [`RecoveredFunc`] header and block statements.
    #[inline]
    #[must_use]
    pub fn rf(&self) -> &RecoveredFunc {
        &self.rf
    }

    /// Borrow the Stage-B structured and folded [`SNode`] sequence.
    #[inline]
    #[must_use]
    pub fn body(&self) -> &[SNode] {
        &self.body
    }
}

/// Whether `name` matches the synthetic unnamed-lexenv fallback shape
/// `v<digits>_<digits>`.
pub(crate) fn is_fallback_lexenv_name(name: &str) -> bool {
    let b = name.as_bytes();
    if !b.starts_with(b"v") {
        return false;
    }
    let rest = &name[1..];
    let Some((a, bb)) = rest.split_once('_') else {
        return false;
    };
    !a.is_empty()
        && !bb.is_empty()
        && a.bytes().all(|c| c.is_ascii_digit())
        && bb.bytes().all(|c| c.is_ascii_digit())
}

/// Whether any resolved module/namespace slot name in `index` happens to have
/// the `v<digits>_<digits>` shape.
pub(crate) fn index_has_fallback_module_slot(index: &DecompileIndex) -> bool {
    if index
        .slot_names
        .values()
        .any(|n| is_fallback_lexenv_name(n))
    {
        return true;
    }
    if let Some(per_cls) = &index.per_class_env {
        for env in per_cls.values() {
            if env
                .external_slots
                .values()
                .chain(env.local_slots.values())
                .chain(env.namespace_slots.values())
                .any(|n| is_fallback_lexenv_name(n))
            {
                return true;
            }
        }
    }
    false
}

/// Sound prefilter for [`orphan_lexenv_names_in_func`]: returns `false` only
/// when Stage A recovery of `func` cannot possibly emit a `Stmt::LexStore` or
/// `Expr::Ident` matching `v<digits>_<digits>`.
pub(crate) fn func_may_have_orphan_lexenv(
    module: &Module,
    func: FuncId,
    index: &DecompileIndex,
    has_fallback_module_slot: bool,
) -> bool {
    let Some(fd) = module.func(func) else {
        return false;
    };
    if let Some(dbg) = &fd.debug {
        for &psym in &dbg.param_names {
            if is_fallback_lexenv_name(&sanitize(&sym_str(module, psym))) {
                return true;
            }
        }
        for ln in &dbg.local_names {
            if is_fallback_lexenv_name(&sanitize(&sym_str(module, ln.name))) {
                return true;
            }
        }
    }
    let mut has_lexvar = false;
    for &bid in &fd.blocks {
        let Some(block) = module.block(bid) else {
            continue;
        };
        for &iid in &block.insts {
            let Some(inst) = module.inst(iid) else {
                continue;
            };
            match &inst.op {
                Op::GetLexVar { .. } | Op::PutLexVar { .. } => has_lexvar = true,
                Op::TryGetGlobal { name, .. }
                    if is_fallback_lexenv_name(&sanitize(&sym_str(module, *name))) =>
                {
                    return true;
                }
                Op::LoadModuleVar { .. } | Op::GetModuleNamespace { .. }
                    if has_fallback_module_slot =>
                {
                    return true;
                }
                _ => {}
            }
        }
    }
    if !has_lexvar {
        return false;
    }
    let scopes = crate::names::NameScopes::build_with_index(module, func, Some(index));
    if scopes.has_fallback_lexenv_name() {
        return true;
    }
    for &bid in &fd.blocks {
        let Some(block) = module.block(bid) else {
            continue;
        };
        for &iid in &block.insts {
            if let Some(inst) = module.inst(iid)
                && matches!(inst.op, Op::GetLexVar { .. } | Op::PutLexVar { .. })
                && scopes.name_of(iid).is_none()
            {
                return true;
            }
        }
    }
    false
}

/// Collect orphan lexenv names across `fids` in bounded parallel chunks,
/// running only Stage A on candidate functions and dropping each
/// [`RecoveredFunc`] immediately inside the worker closure.
pub(crate) fn collect_orphans_for_funcs(
    module: &Module,
    index: &DecompileIndex,
    fids: &[FuncId],
    has_fallback_module_slot: bool,
) -> BTreeSet<String> {
    let candidates: Vec<FuncId> = fids
        .par_iter()
        .copied()
        .filter(|&fid| func_may_have_orphan_lexenv(module, fid, index, has_fallback_module_slot))
        .collect();
    let mut orphan_names = BTreeSet::new();
    for chunk in candidates.chunks(ORPHAN_SCAN_BATCH) {
        let sets: Vec<BTreeSet<String>> = chunk
            .par_iter()
            .map(|&fid| {
                let rf = recover_func_with_index(module, fid, index);
                orphan_lexenv_names_in_func(&rf)
            })
            .collect();
        for s in sets {
            orphan_names.extend(s);
        }
    }
    orphan_names
}

/// Collect orphan lexenv names across the entire module without retaining
/// recovered ASTs.
pub(crate) fn collect_module_orphan_lexenv_names(
    module: &Module,
    index: &DecompileIndex,
) -> BTreeSet<String> {
    let has_fallback_slot = index_has_fallback_module_slot(index);
    let candidates: Vec<FuncId> = (0..module.functions.len())
        .into_par_iter()
        .map(|i| FuncId::new(i as u32))
        .filter(|&fid| func_may_have_orphan_lexenv(module, fid, index, has_fallback_slot))
        .collect();
    let mut orphan_names = BTreeSet::new();
    for chunk in candidates.chunks(ORPHAN_SCAN_BATCH) {
        let sets: Vec<BTreeSet<String>> = chunk
            .par_iter()
            .map(|&fid| {
                let rf = recover_func_with_index(module, fid, index);
                orphan_lexenv_names_in_func(&rf)
            })
            .collect();
        for s in sets {
            orphan_names.extend(s);
        }
    }
    orphan_names
}

/// Orphan lexical bindings (IR gap G1): unnamed lexenv slots get
/// fallback names `v{level}_{slot}`; when the slot's OWNING function
/// never stores to it textually (write-only-from-inner-closure), no
/// `let` is ever emitted and the capture is a free reference (dream
/// gate: for-update-continue-1, "v2_1 is not defined"). Declaring the
/// fallback names at module top is sound under textual nesting:
/// functions that DO declare the name shadow it locally.
pub(crate) fn orphan_lexenv_names_in_func(rf: &RecoveredFunc) -> BTreeSet<String> {
    fn walk_expr(root: &Expr, out: &mut BTreeSet<String>) {
        let mut stack: Vec<&Expr> = vec![root];
        while let Some(e) = stack.pop() {
            if let Expr::Ident(name) = e
                && is_fallback_lexenv_name(name)
            {
                out.insert(name.clone());
            }
            for c in crate::folds::expr_children(e).into_iter().rev() {
                stack.push(c);
            }
        }
    }
    let mut out = BTreeSet::new();
    for b in &rf.blocks {
        for st in &b.stmts {
            if let Stmt::LexStore { name, .. } = st {
                let clean = sanitize(name);
                if is_fallback_lexenv_name(&clean) {
                    out.insert(clean);
                }
            }
            for e in stmt_exprs(st) {
                walk_expr(e, &mut out);
            }
        }
    }
    out
}

fn finish_prepare(
    module: &Module,
    index: Option<&DecompileIndex>,
    mut rf: RecoveredFunc,
    top_level: bool,
) -> PreparedFunc {
    let mut structured = structure_func(module, &rf);
    let mut fstats = FoldStats::default();
    folds::generator_machine_fold(&mut structured.body, rf.kind, &mut fstats);
    folds::async_driver_fold(&mut structured.body, rf.kind, &mut fstats);
    folds::async_machine_fold(&mut structured.body, rf.kind, &mut fstats);
    folds::async_generator_machine_fold(&mut structured.body, rf.kind, &mut fstats);
    folds::yield_star_fold(&mut structured.body, rf.kind, &mut fstats);
    folds::fold(&mut structured.body, &mut fstats);
    folds::scope_fold(&mut structured.body, &rf.params, &mut fstats);
    let is_strict_or_hermes = module.func(rf.func).is_some_and(|fd| {
        fd.modifiers.contains(erek_ir::Modifiers::STRICT)
            || fd.frame_abi == erek_ir::FrameAbi::HERMES_DEFAULT
    });
    let has_global_obj = match index {
        Some(idx) => idx.has_load_global_object(),
        None => module
            .insts
            .iter()
            .any(|i| matches!(i.op, Op::LoadGlobalObject)),
    };
    let allow_lex_global_let = top_level && !is_strict_or_hermes;
    let allow_var_global_let = allow_lex_global_let && !has_global_obj;
    folds::late_decl_fold_with_var_global(
        &mut structured.body,
        &rf.params,
        allow_lex_global_let,
        allow_var_global_let,
        &mut fstats,
    );
    folds::rest_param_fold(
        &mut structured.body,
        &mut rf.params,
        rf.hidden_params,
        &mut fstats,
    );
    folds::unnest_deep_abrupt_else_chains(&mut structured.body);
    PreparedFunc {
        top_level,
        rf,
        body: structured.body,
        struct_stats: structured.stats,
        fold_stats: fstats,
    }
}

/// Pure per-function pipeline: Stage A → Stage B → folds (without orphan scan).
pub(crate) fn prepare_func_only(
    module: &Module,
    index: Option<&DecompileIndex>,
    func: FuncId,
    top_level: bool,
) -> PreparedFunc {
    #[cfg(test)]
    prepare_count_tracker::record(module, func, top_level);
    let rf = match index {
        Some(idx) => recover_func_with_index(module, func, idx),
        None => recover_func(module, func),
    };
    finish_prepare(module, index, rf, top_level)
}

/// Pure per-function pipeline: Stage A → orphan scan → Stage B → folds.
pub(crate) fn prepare_func(
    module: &Module,
    index: Option<&DecompileIndex>,
    func: FuncId,
    top_level: bool,
) -> (PreparedFunc, BTreeSet<String>) {
    let rf = match index {
        Some(idx) => recover_func_with_index(module, func, idx),
        None => recover_func(module, func),
    };
    let orphans = orphan_lexenv_names_in_func(&rf);
    (finish_prepare(module, index, rf, top_level), orphans)
}

/// Public state accessors and per-function Stage A → Stage B → folds helpers on [`Emitter`].
impl<'m> Emitter<'m> {
    /// Underlying [`Module`] being emitted.
    #[inline]
    #[must_use]
    pub fn module(&self) -> &'m Module {
        self.module
    }

    /// Optional prebuilt module-wide [`DecompileIndex`].
    #[inline]
    #[must_use]
    pub fn index(&self) -> Option<&'m DecompileIndex> {
        self.index
    }

    /// Active [`EmitOptions`] governing this emission pass.
    #[inline]
    #[must_use]
    pub fn opts(&self) -> &'m EmitOptions {
        self.opts
    }

    /// Immutable view of the accumulated [`DecompileStats`].
    #[inline]
    #[must_use]
    pub fn stats(&self) -> &DecompileStats {
        &self.stats
    }

    /// Mutable access to the accumulated [`DecompileStats`].
    #[inline]
    pub fn stats_mut(&mut self) -> &mut DecompileStats {
        &mut self.stats
    }

    /// Whether the function currently being emitted recorded at least one
    /// fallback comment.
    #[inline]
    #[must_use]
    pub fn current_fn_has_fallback(&self) -> bool {
        self.current_fn_has_fallback
    }

    /// Update whether the function currently being emitted recorded a fallback.
    #[inline]
    pub fn set_current_fn_has_fallback(&mut self, v: bool) {
        self.current_fn_has_fallback = v;
    }

    /// [`FunctionKind`] of the function currently being emitted.
    #[inline]
    #[must_use]
    pub fn current_kind(&self) -> FunctionKind {
        self.current_kind
    }

    /// Set the [`FunctionKind`] of the function currently being emitted.
    #[inline]
    pub fn set_current_kind(&mut self, k: FunctionKind) {
        self.current_kind = k;
    }

    /// Current nesting depth of class-body emission (`> 0` enables `#private`
    /// syntax).
    #[inline]
    #[must_use]
    pub fn class_depth(&self) -> usize {
        self.class_depth
    }

    /// Set the current nesting depth of class-body emission.
    #[inline]
    pub fn set_class_depth(&mut self, d: usize) {
        self.class_depth = d;
    }

    /// Escaped temporary names hoisted to `var` in the active function scope.
    #[inline]
    #[must_use]
    pub fn hoisted(&self) -> &BTreeSet<String> {
        &self.hoisted
    }

    /// Mutable access to the escaped temporary names hoisted in the active
    /// function scope.
    #[inline]
    pub fn hoisted_mut(&mut self) -> &mut BTreeSet<String> {
        &mut self.hoisted
    }

    /// Return `true` if a precomputed syntax-sugar component rendering is
    /// already cached for `(ctor, name)`.
    #[inline]
    #[must_use]
    pub fn has_sugar_component(&self, ctor: FuncId, name: &str) -> bool {
        self.sugar_components
            .contains_key(&(ctor, name.to_string()))
    }

    /// Register a precomputed syntax-sugar component rendering for `(ctor, name)`
    /// so subsequent non-sendable, non-hoisted `Expr::Class` declarations splice
    /// `rendered` and fold `stats` / `had_fb` into this [`Emitter`].
    #[inline]
    pub fn insert_sugar_component(
        &mut self,
        ctor: FuncId,
        name: String,
        rendered: String,
        stats: DecompileStats,
        had_fb: bool,
    ) {
        self.sugar_components
            .insert((ctor, name), (rendered, stats, had_fb));
    }

    /// Inspect (or prepare on-demand) `func` without consuming its batch slot.
    pub fn peek_prepared(&mut self, func: FuncId, top_level: bool) -> Cow<'_, PreparedFunc> {
        if !self.prepared.contains_key(&func) {
            let pre = prepare_func_only(self.module, self.index, func, top_level);
            self.prepared.insert(func, pre);
        }
        if let Some(p) = self.prepared.get(&func)
            && p.top_level == top_level
        {
            if let Some(ctx) = &self.split_rewrite
                && crate::split_records::nodes_have_require_call(&p.body)
            {
                let mut owned = p.clone();
                crate::split_records::rewrite_split_prepared_func(ctx, &mut owned);
                return Cow::Owned(owned);
            }
            return Cow::Borrowed(p);
        }
        let mut owned = prepare_func_only(self.module, self.index, func, top_level);
        if let Some(ctx) = &self.split_rewrite {
            crate::split_records::rewrite_split_prepared_func(ctx, &mut owned);
        }
        Cow::Owned(owned)
    }

    /// Consume the precomputed Stage A → Stage B → folds output (removing it
    /// from `self.prepared` so its AST is freed immediately after emission), or
    /// recompute on demand for the `< 0.1%` tail-duplicated inline closures.
    pub fn func_nodes(&mut self, func: FuncId, top_level: bool) -> (RecoveredFunc, Vec<SNode>) {
        self.stats.function_bodies += 1;
        let mut p = match self.prepared.remove(&func) {
            Some(pre) if pre.top_level == top_level => pre,
            Some(other) => {
                self.prepared.insert(func, other);
                prepare_func_only(self.module, self.index, func, top_level)
            }
            None => prepare_func_only(self.module, self.index, func, top_level),
        };
        if let Some(ctx) = &self.split_rewrite {
            crate::split_records::rewrite_split_prepared_func(ctx, &mut p);
        }
        self.stats.structure =
            merge_struct_stats(std::mem::take(&mut self.stats.structure), &p.struct_stats);
        self.stats.folds = merge_fold_stats(std::mem::take(&mut self.stats.folds), &p.fold_stats);
        (p.rf, p.body)
    }
}

pub(crate) fn accumulate_decompile_stats(dst: &mut DecompileStats, src: &DecompileStats) {
    dst.functions += src.functions;
    dst.functions_with_fallbacks += src.functions_with_fallbacks;
    for (&k, &v) in &src.fallback_comments {
        *dst.fallback_comments.entry(k).or_insert(0) += v;
    }
    for (&k, &v) in &src.elided_comments {
        *dst.elided_comments.entry(k).or_insert(0) += v;
    }
    dst.classes += src.classes;
    dst.class_methods += src.class_methods;
    dst.closures += src.closures;
    dst.structure = merge_struct_stats(std::mem::take(&mut dst.structure), &src.structure);
    dst.folds = merge_fold_stats(std::mem::take(&mut dst.folds), &src.folds);
    dst.function_bodies += src.function_bodies;
}

pub(crate) fn merge_struct_stats(mut a: StructStats, b: &StructStats) -> StructStats {
    a.ifs += b.ifs;
    a.switches += b.switches;
    a.loops_while += b.loops_while;
    a.loops_do_while += b.loops_do_while;
    a.loops_while_true += b.loops_while_true;
    a.labeled_exits += b.labeled_exits;
    a.alternates += b.alternates;
    a.irreducible_fallbacks += b.irreducible_fallbacks;
    a.state_machine_blocks += b.state_machine_blocks;
    a.try_catches += b.try_catches;
    a.try_cuts += b.try_cuts;
    a.try_splits += b.try_splits;
    a.multi_catch += b.multi_catch;
    a.handler_shims += b.handler_shims;
    a.try_join_hoists += b.try_join_hoists;
    a.exit_phi_after_loop += b.exit_phi_after_loop;
    a.cross_arm_notes += b.cross_arm_notes;
    a.cross_arm_folds += b.cross_arm_folds;
    a.cross_arm_dup_blocks += b.cross_arm_dup_blocks;
    a.break_target_notes += b.break_target_notes;
    a.handler_tail_dups += b.handler_tail_dups;
    a.handler_tail_dup_blocks += b.handler_tail_dup_blocks;
    a.tower_deabsorbs += b.tower_deabsorbs;
    a.deabsorb_bails += b.deabsorb_bails;
    a.deabsorb_join_blocks += b.deabsorb_join_blocks;
    a.loop_cut_rewrites += b.loop_cut_rewrites;
    a.loop_cut_bails += b.loop_cut_bails;
    a
}

pub(crate) fn merge_fold_stats(mut a: FoldStats, b: &FoldStats) -> FoldStats {
    a.for_of += b.for_of;
    a.for_await_of += b.for_await_of;
    a.for_in += b.for_in;
    a.object_lit += b.object_lit;
    a.array_lit += b.array_lit;
    a.rest += b.rest;
    a.switch += b.switch;
    a.finally_fold += b.finally_fold;
    a.scope_fold += b.scope_fold;
    a.late_decl += b.late_decl;
    a.rest_param += b.rest_param;
    a.gen_driver_sites += b.gen_driver_sites;
    a.gen_driver_entry += b.gen_driver_entry;
    a.gen_driver_bound += b.gen_driver_bound;
    a.async_driver += b.async_driver;
    a.async_machine_sites += b.async_machine_sites;
    a.async_machine_bound += b.async_machine_bound;
    a.agen_entry += b.agen_entry;
    a.agen_yields += b.agen_yields;
    a.agen_bound += b.agen_bound;
    a.agen_awaits += b.agen_awaits;
    a.agen_await_bound += b.agen_await_bound;
    a.agen_returns += b.agen_returns;
    a.yield_star_sites += b.yield_star_sites;
    a.yield_star_bound += b.yield_star_bound;
    a.dead_exit_throw += b.dead_exit_throw;
    a
}

#[cfg(test)]
pub(in crate::emit) mod prepare_count_tracker {
    use std::collections::{BTreeMap, HashMap};
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::{Mutex, OnceLock};

    use erek_ir::FuncId;
    use erek_ir::module::Module;

    type TrackedCounts = HashMap<usize, BTreeMap<(FuncId, bool), usize>>;

    static ACTIVE: AtomicUsize = AtomicUsize::new(0);
    static TRACKED: OnceLock<Mutex<TrackedCounts>> = OnceLock::new();

    fn table() -> &'static Mutex<TrackedCounts> {
        TRACKED.get_or_init(|| Mutex::new(HashMap::new()))
    }

    pub(in crate::emit) fn record(module: &Module, func: FuncId, top_level: bool) {
        if ACTIVE.load(Ordering::Acquire) == 0 {
            return;
        }
        let key = std::ptr::from_ref(module) as usize;
        if let Ok(mut guard) = table().lock()
            && let Some(counts) = guard.get_mut(&key)
        {
            *counts.entry((func, top_level)).or_insert(0) += 1;
        }
    }

    pub(in crate::emit) fn measure<R>(
        module: &Module,
        f: impl FnOnce() -> R,
    ) -> (R, BTreeMap<(FuncId, bool), usize>) {
        let key = std::ptr::from_ref(module) as usize;
        if let Ok(mut guard) = table().lock() {
            guard.insert(key, BTreeMap::new());
        }
        ACTIVE.fetch_add(1, Ordering::AcqRel);
        let result = f();
        ACTIVE.fetch_sub(1, Ordering::AcqRel);
        let counts = table()
            .lock()
            .ok()
            .and_then(|mut guard| guard.remove(&key))
            .unwrap_or_default();
        (result, counts)
    }
}
