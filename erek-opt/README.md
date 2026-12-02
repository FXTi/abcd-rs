# erek-opt

Format-independent SSA optimization passes (`IR → IR`) over [`erek_ir::Module`](../erek-ir/README.md).

## 1. Purpose & Layering Contract

`erek-opt` transforms [`erek_ir::Module`](../erek-ir/README.md) in place while preserving [`erek_ir::verify_module`](../erek-ir/README.md) structural invariants, ECMAScript runtime semantics, and ArkCompiler VM exception-dispatch behavior.

- **Strict format independence**: `[dependencies]` in [`Cargo.toml`](Cargo.toml) lists **only** `erek-ir` and pure-Rust zero-dep `libm` (for cross-platform deterministic IEEE-754 math) — never `erek-abc-file`, `erek-abc-isa`, `erek-abc-file-sys`, `erek-abc-isa-sys`, `erek-abc-lift`, or `erek-abc-lower`. Container and ISA crates appear exclusively in `[dev-dependencies]` for end-to-end `decode → lift → optimize → lower` regression tests.
- **Total over arbitrary IR**: passes forbid `unsafe_code`, enforce zero direct/mutual/derived recursion, never panic on malformed or partially pruned arena data, and skip any construct that cannot be rewritten soundly.

## 2. Pass Pipeline

[`optimize_module`](src/lib.rs) and [`optimize_func`](src/lib.rs) execute a two-round pipeline with trailing copy cleanup on every function with a body:

1. **Round 1**: `Peephole` → `Sccp` → `Adce` → `CfgSimplify` → `CopyProp`
2. **Round 2 (cleanup)**: `Peephole` → `Adce` → `CfgSimplify` → `CopyProp` (+ `Adce` if copies/phis folded)

| Pass / Kernel | Module | Role |
|---------------|--------|------|
| `const_eval` | [`src/const_eval.rs`](src/const_eval.rs) | Shared ECMA-262 constant-evaluation kernel (`BinaryOp`, `Compare`, `UnaryOp`, `ToInt32`/`ToUint32`, `ecma_pow`, `ToBoolean`, `eval_strict_eq`, `Switch` evaluation, `CondBranch`/`Switch -> Branch` rewriting, batched operand substitution, and `DebugData` pruning) |
| `Peephole` | [`src/peephole.rs`](src/peephole.rs) | Local constant folding over `BinaryOp`, `Compare`, and `UnaryOp` (pooling `Op::LoadConst` in place) plus local `CondBranch` and `Switch` folding |
| `Sccp` | [`src/sccp.rs`](src/sccp.rs) | Wegman–Zadeck Sparse Conditional Constant Propagation over kinded CFG + SSA worklists with accurate entry-branch seeding and `CondBranch`/`Switch` dead-branch folding |
| `Adce` + `CfgSimplify` | [`src/dce.rs`](src/dce.rs) | Reverse mark-sweep dead-code elimination + dead `frame_init_consts` & `DebugData` sweep, paired with single-target `Switch` collapse, `O(B + I)` chain block merging, empty-jump threading, and unreachable-block removal |
| `CopyProp` | [`src/copyprop.rs`](src/copyprop.rs) | Iterative trivial-phi and `Op::Mov`-chain propagation across instruction operands (`Op::for_each_operand_mut`) with cycle/type guards |
| `Inline` *(opt-in)* | [`src/inline.rs`](src/inline.rs) | Conservative intra-module call-site inliner (`inline::inline_module`), binding `[func][new.target][this]` via `erek_ir::FrameAbi` / `FrameSlots`, scanning nested `MethodRef` / closure lexical captures, materializing fresh caller constants, enforcing `ic8` (`254`) / `u16` IC budgets, and propagating caller `TryRegion` exception edges |

CFG successor queries (`normal_succs`, `block_succs`, `compute_rpo`, `ExceptionHandlerMap`, `augmented_succs_with_map`) come directly from [`erek_ir::cfg`](../erek-ir/README.md).

> **Decompilation pipeline rule:** never run `inline::inline_module` ahead of `erek-decompile` — inlining erases source function boundaries.

## 3. Semantic & Exception-Safety Invariants

Full IR and pass specifications live in [`design/ir.md`](../design/ir.md) and soundness rulings in [`design/decisions.md`](../design/decisions.md):

- **Single shared ECMA-262 fold kernel & canonical `lhs OP rhs` order (`#107`)**: `Op::BinaryOp { op, lhs, rhs }` and `Op::Compare { op, lhs, rhs }` encode left-to-right `lhs OP rhs` across all frontends; [`src/const_eval.rs`](src/const_eval.rs) evaluates arithmetic, relational/equality, bitwise, and shift operators (`>>>` `Shr` vs `>>` `Ashr`) identically for both `Peephole` and `Sccp`, and evaluates `Op::Switch(Box<SwitchData>)` in declaration order via ECMA-262 `===`.
- **IEEE-754, `-0.0`, & deterministic `NaN` / `**` (`N37`, `N40`, `ADR-19`, `#60`)**: `Const::Number` stores raw `f64` bits with `NaN` results canonicalized to `0x7ff8_0000_0000_0000` across architectures, `BinOp::Exp` implements full ECMA-262 `Number::exponentiate` over `libm::pow`, `Sccp` compares `Number` lattice values bitwise so `phi(+0.0, -0.0)` becomes `Bottom`, and `StrictEq` uses IEEE `==` (`0 === -0` is `true`, `NaN !== NaN`).
- **Bitwise vs logical negation, `jeqz`/`jnez`, `ToBoolean`, & nullish rules (`N38`, `N39`, `N41`, `R3-X1`)**: `UnOp::BitNot` (`~ToInt32(x)`), `UnOp::LogicalNot` (`!ToBoolean(x)`), and raw VM `UnOp::{JumpEqz, JumpNez}` (`NaN -> false` / `true`, nullish & strings -> `false`) stay distinct; `ToBoolean` handles all scalar constants (`Bool`, `Int8`, `Int32`, `Int64`, `UInt64`, `Float32`, `Number`, `String`, `BigInt`, `Null`, `Undefined`) and allocation shapes; loose `Eq`/`NotEq` never `ToNumber`-coerces `null` or `undefined`, and `Ty::Static(_)` ops skip JS `f64` folding.
- **Modular 32-bit integer conversion (`N42`)**: bitwise and shift folds convert operands with ECMA-262 `ToInt32` / `ToUint32` (wrapping modulo $2^{32}$, mapping `NaN`/`±Infinity` to `+0`, and masking shift counts `& 0x1f` *after* wrapping), matching vendored `NumberHelper::DoubleToInt` rather than Rust's saturating `as` casts.
- **Effects-derived ADCE & `DebugData` hygiene (`N48`, `N50`, `R2-D2`)**: instruction essentiality is derived solely from `Op::is_terminator()`, [`Op::effects_in(&module)`](../design/ir.md), and `Effects::is_removable_if_unused()`, keeping observable dead-result loads, global stores, and untyped coercing dynamic operations alive (including effectful `CondBranch` conditions after branch folding) while sweeping pure dead instructions, `frame_init_consts`, and stale `DebugData` instruction rows (`line_table`, `column_table`, `local_names`).
- **Exception-augmented CFG & handler soundness (`N11`, `N23`, `N38`, `N47`, `#100`, `X5`)**: reachability and predecessor rebuilds traverse [`EdgeKind::Exceptional`](../design/ir.md) edges from throwing protected blocks via `erek_ir::ExceptionHandlerMap::throwing_handlers_of` (pruning non-throwing `Exceptional` edges and dead catch handlers while preserving lexical `TryRegion::protected` coverage for live blocks); `Sccp` forces `ValueDef::ExceptionParam` and handler-block phis to lattice `Bottom`.

## 4. Quick Start

```rust,no_run
let bytes = std::fs::read("input.abc")?;
let file = erek_abc_file::decode(&bytes)?;
let mut module = erek_abc_lift::lift_file(&file)?;

let _changed = erek_opt::optimize_module(&mut module);
let report = erek_ir::verify_module(&module);
assert!(report.is_ok(), "verifier errors: {:?}", report.errors);
# Ok::<(), Box<dyn std::error::Error>>(())
```

## 5. Verification

Run crate-scoped unit, integration, lint, and documentation checks:

```bash
cargo test -p erek-opt
cargo clippy -p erek-opt --all-targets -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc -p erek-opt --no-deps
```

For the full workspace gate (including host-native corpus checks when configured), run [`./scripts/test-local.sh`](../scripts/test-local.sh).
