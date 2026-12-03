# erek-hbc-isa

Pure Safe Rust instruction-set codec for Meta Hermes Bytecode (`.hbc` Legacy versions `v84, v85, v89, v90, v94, v96`), symmetric to [`erek-abc-isa`](../erek-abc-isa/README.md) (`ADR-25`, `ADR-26` §2.1, `#110`).

## Purpose & Layering Contract

`erek-hbc-isa` is a zero-workspace-dependency Layer-1 leaf crate (`Cargo.toml` depends solely on `thiserror` and `bitflags`, with zero C/C++ build or link dependencies across normal, build, and dev targets):

- Enforces `#![forbid(unsafe_code)]`, `#![deny(missing_docs)]`, `#![cfg_attr(not(test), deny(clippy::unwrap_used))]`, zero call-stack recursion, and `N20` bit-exact determinism.
- Owns pre-generated multi-version tables (`src/generated/{mod.rs, opcodes.rs, builtins.rs, regex.rs}`) emitted offline from SHA-256-locked upstream Hermes `.def` specs via `python3 scripts/vendor-gen.py codegen`, paired with [`spec/overlay.toml`](spec/overlay.toml) (`192/192` mnemonics verified against upstream doc-comment SHA-256 digests).
- Decouples instruction-level decoding and encoding from `.hbc` file headers via `CodeSlice { code, tail, base_align_mod4 }` so 4-byte file-aligned `SwitchImm` jump tables resolve cleanly without container coupling.

## Architecture / Module Map

| Module | Public Surface | Responsibility |
| :--- | :--- | :--- |
| `src/lib.rs` | Crate root & re-exports | Enforces `#![forbid(unsafe_code)]` and `#![deny(missing_docs)]`; re-exports `HbcOp`, `DecodedInst`, `CodeSlice`, `EncodedCode`, `decode`, `decode_unlinked`, `encode`, `HbcVersion`, `RawMnemonic`, `HbcBuiltin`, `HbcRegexOpcode`, `HbcOpFlags`, and `IsaError` |
| `src/generated/` | `HbcVersion`, `RawMnemonic`, `OperandType`, `HbcBuiltin`, `HbcBuiltinKind`, `HbcRegexOpcode` | Offline-generated `O(1)` per-version decode/encode, builtin-index, and compiled `RegExp` opcode tables (`v84`–`v96`) |
| `src/op.rs` | `HbcOp`, `DecodedInst`, `Reg`, `StringId`, `FunctionId`, `BigIntId`, `RegExpId`, `Label` | Single width-erased semantic instruction enum (`139` variants across `192` wire mnemonics), bit-exact `LoadConstDouble { raw_bits }` (`Eq` + `Hash`), version-aware `DirectEval { is_strict: Option<bool> }`, and wire side-band `DecodedInst` |
| `src/switch.rs` | `CodeSlice`, `MAX_SWITCH_CASES`, `MAX_FUNC_SWITCH_CASES`, `aligned_switch_table_offset`, `jump_table_padding_len` | Container-independent 4-byte file alignment (`base_align_mod4` `0..=3`) and pre-allocation per-instruction / per-function bounds checking for `SwitchImm` jump tables |
| `src/unlinked.rs` | `decode_unlinked`, `UnlinkedInst`, `RawOperand` | Zero-allocation sequential wire scanner preserving raw PC-relative byte displacements for forensic inspection |
| `src/decode.rs` | `decode` | Two-pass decoder resolving all `Addr8` / `Addr32` branches and 4-byte-aligned `SwitchImm` jump-table entries into instruction-indexed `Label(u32)`s via binary search |
| `src/pack.rs` | *(internal)* | Automatic narrowest-width `RawMnemonic` selection (`*Short` / `*` / `*Long` / `*L` / `*LongIndex`, `Mov` / `MovLong`, `LoadConstUInt8` / `LoadConstInt`) and `Reg8` / version validation |
| `src/encode.rs` | `encode`, `EncodedCode` | Deterministic (`N20`) Szymanski monotone `O(N + P * J log N)` Fenwick-tree `Addr8 -> Addr32` branch relaxation and aligned `SwitchImm` jump-table emission |
| `src/meta.rs` & `src/regs.rs` | `HbcOpFlags`, `RawOpcodeMeta`, `call_this_reg`, `call_arg_reg` | `O(1)` `may_throw`, `HbcOpFlags`, `for_each_reg_read`, `for_each_reg_read_with_frame` (`StackFrameLayout` outgoing frame-tail slots), `for_each_reg_write`, and `resolved_builtin` queries |

## Verification

```sh
./scripts/run-capped.sh python3 scripts/vendor-gen.py verify
./scripts/run-capped.sh cargo test -p erek-hbc-isa
./scripts/run-capped.sh cargo clippy -p erek-hbc-isa --all-targets -- -D warnings
./scripts/run-capped.sh bash -c 'RUSTDOCFLAGS="-D warnings" cargo doc -p erek-hbc-isa --no-deps'
```
