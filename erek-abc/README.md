# erek-abc

100% pure Safe Rust (`#![forbid(unsafe_code)]`) ArkCompiler bytecode (`.abc`) ISA, container reader/writer, and `pandasm` `.pa` assembler/disassembler.

## Purpose & Layering Contract

`erek-abc` is a zero-workspace-dependency leaf crate (`ADR-27`, `#125`) with **zero internal workspace dependencies across `[dependencies]`, `[dev-dependencies]`, and `[build-dependencies]`**, and **zero C/C++ FFI dependencies** (differential C++ `libpandafile` / `ItemContainer` / `bytecode_emitter` oracle suites are isolated in [`../oracles/abc-cpp/`](../oracles/abc-cpp/) and run via `./scripts/test-local.sh oracle`), sitting below `erek-abc-ir`, `erek`, and `erek-cli`:

- **Bytecode ISA (`erek_abc::isa`)**: Pre-generated modern (`9.0.0.0`..`24.0.0.0`) and legacy (`0.0.0.2`) instruction decoders (`isa::decode`, `isa::decode_for`, `isa::decode_legacy`), deterministic Fenwick-tree branch-relaxing encoder with inverted-condition far-jump trampolines (`isa::encode`), zero-allocation in-place entity operand relocation (`isa::relocate_entity_id`), typed `Bytecode` / `insn::*` constructors, and `Version` / HarmonyOS API-level mapping tables.
- **Container Reader & Writer (`erek_abc`)**: Zero-copy `.abc` container reader (`decode`, `decode_arc`, `decode_lazy`, `decode_with_options`, `DecodeMode::{Strict, Forensic}`, low-RSS `inspect_summary`), Adler-32 header validator, bounded pure-Rust DWARF/LNP debug decoder and multi-row encoder, flat-arena `StringPool`, deterministic layout/index/deduplication writer (`ItemContainer` + lock-free `Send + Sync` `Builder`), and offset-relocating semantic `File -> Vec<u8>` re-encoder (`encode`, `encode_with_options`).
- **Pandasm Text Disassembler & Assembler (`erek_abc::pandasm`)**: Streaming `ark_disasm`-compatible `.pa` text emitter (`pandasm::emit_file`, `pandasm::emit_file_to_writer`) and `.pa` text assembler (`pandasm::parse_file`, `pandasm::parse_file_with_version`).

## Architecture / Module Map

| Module | Public Surface | Responsibility |
|--------|----------------|----------------|
| `src/isa/` (`mod.rs`, `decoder.rs`, `legacy.rs`, `emitter.rs`, `relocation.rs`, `version.rs`, `generated/*`) | `isa::{decode, decode_for, decode_legacy, encode, relocate_entity_id, DecodeError, EncodeError, RelocationError}` + root re-exports `Bytecode`, `BytecodeFlags`, `EntityId`, `EntityKind`, `ExceptionType`, `Imm`, `Label`, `MIN_PREFIX_OPCODE`, `ModernDecodeFault`, `Operand`, `Reg`, `Version`, `insn` | Pure Safe Rust ArkCompiler bytecode instruction codec, legacy `0.0.0.2` translator, Szymanski/Fenwick monotone branch relaxation, in-place entity patching, and format version tables |
| `src/lib.rs`, `src/model.rs` | `File`, `FileType`, `Class`, `Method`, `MethodBody`, `MethodCode`, `MethodSpan`, `MethodEntities`, `Field`, `FieldValue`, `EntityRef`, `MethodIdx`, `FieldIdx`, `LiteralArrayIdx`, `Annotation*` | Core owned container model (`File::dialect()`), dual-mode eager `MethodCode::Decoded` vs. zero-copy `MethodCode::Span(MethodSpan)` bodies (`MethodBody::bytecodes()`, `MethodBody::insn_count()`), compact sorted `(EntityKind, u32) -> EntityRef` tables (`MethodEntities`), and lookup helpers |
| `src/file.rs`, `src/decode/` (`mod.rs`, `items.rs`, `summary.rs`) | `decode`, `decode_arc`, `decode_lazy`, `decode_with_options`, `DecodeMode`, `DecodeOptions`, `DecodeDiagnostic`, `DecodeDiagnostics`, `inspect_summary`, `inspect_summary_zeropadded`, `file_type`, `adler32_abc`, `validate_checksum`, `FileSummary`, `VerifySummary` | Pure Safe Rust `.abc` container reader across dynamic (`0.0.0.2`, `0.0.0.3`, `9.0.0.0`..`24.0.0.0`, 60B header) and static (`0.0.0.5` 64B, `0.0.0.6` 72B, `0.1.0.7` 72B/60B) headers, multi-`IndexHeader` region resolution, and SipHash-keyed `SummaryStrings` streaming inspection |
| `src/encode/` (`mod.rs`, `builder.rs`, `container.rs`) | `encode`, `encode_with_options`, `EncodeOptions`, `Builder`, `CodeEntity`, `CatchBlockDef`, `AnnotationElemDef`, `AnnotationElemDefEx`, `AnnotationElemValue`, `ModuleRecordDef` | Pure Safe Rust `.abc` binary container writer: upstream-parity `ItemContainer` layout/index-splitting/deduplication/serialization engine (`MAX_INDEX_16 = 65,534`), lock-free `Send + Sync` handle-based `Builder`, and semantic `File -> Vec<u8>` re-encoder |
| `src/pandasm/` (`mod.rs`, `insn_ctor.rs`, `parse/{mod.rs, scan.rs, build.rs}`, `generated/*`) | `emit_file`, `emit_file_to_writer`, `parse_file`, `parse_file_with_version`, `DEFAULT_VERSION`, `ParseError` | Pure Safe Rust byte-exact `ark_disasm`-compatible `.pa` text emitter and `.pa` assembler |
| `src/string_pool.rs` | `StringPool`, `StringId`, `StringPoolOverflow` | Flat-arena (`Arc<Arena>`) string pool storing contiguous UTF-8 text + sorted cold raw MUTF-8 lone-surrogate entries, with droppable SipHash-keyed `hashbrown::HashTable<u32>` dedup indices (`drop_index`, `has_index`, `lossy_ids`, `try_*`) |
| `src/literal.rs`, `src/module.rs`, `src/code.rs`, `src/debug.rs`, `src/types.rs`, `src/error.rs` | `LiteralArray`, `LiteralValue`, `ModuleData`, `ModuleRecord`, `TryBlock`, `CatchBlock`, `MethodDebugInfo`, `Dialect`, `Type`, `AccessFlags`, `FunctionKind`, `SourceLang`, `Error` | Tagged literal-array graphs, ECMAScript module records, instruction-boundary exception handlers, row-bounded DWARF/LNP debug tables, container dialect/flag types, and structured container errors |

## Key Invariants

- **100% Pure Safe Rust & Zero Workspace Dependencies (`#49`, `#108`, `#125`)**: Crate-wide `#![forbid(unsafe_code)]` and `#![cfg_attr(not(test), deny(clippy::unwrap_used))]`, depending solely on `thiserror`, `bitflags`, and `hashbrown`. `Builder` is an owned `Send + Sync` value type with zero process-global locks, matching upstream C++ `ItemContainer` byte-for-byte across versions `9.0.0.0`..`24.0.0.0`. `decode_lazy(Arc<[u8]>)` retains compact `MethodCode::Span(MethodSpan)` slices over the shared `Arc<[u8]>` without materializing whole-file `Vec<Bytecode>` allocations upfront.
- **`DecodeMode::{Strict, Forensic}`**: `Strict` mode fails loudly on any malformed header, item, string, bytecode, jump target, try/catch boundary, annotation, literal array, or debug table. `Forensic` mode (`decode_with_options`) records structured `DecodeDiagnostic` entries while recovering all intact classes and methods.
- **Offset-Decoupled Semantic Handles & Full Relocation (`#50`)**: Cross-entity references use dense semantic handles (`EntityRef`, `MethodIdx`, `FieldIdx`, `LiteralArrayIdx`, `CatchBlock::type_class: Option<StringId>`), with optional `source_offset: Option<u32>` provenance preserved solely for byte-exact `pandasm` disassembly. Every offset-bearing construct is relocated on `encode`.
- **Zero Recursion & `N20` Determinism**: Nested annotations, nested/cyclic literal-array graphs, and custom recursive traits use explicit heap workstacks (`256 KiB` stack budget), and ISA branch relaxation plus container layout/emission never iterate `HashMap`/`HashSet` to assign IDs or emit bytes.

Design references: [`../design/file-format.md`](../design/file-format.md), [`../design/vendor-sync.md`](../design/vendor-sync.md), and [`../design/decisions.md`](../design/decisions.md).

## Quick Start

```rust,no_run
use erek_abc::{
    AccessFlags, Builder, EncodeOptions, SourceLang, Type, decode, encode_with_options, isa,
    pandasm,
};

// 1. Decode an existing .abc file, re-encode with full relocation, and round-trip pandasm text:
let raw = std::fs::read("input.abc")?;
let file = decode(&raw)?;
let rewritten = encode_with_options(&file, EncodeOptions::default())?;
let pa_text = pandasm::emit_file(&file, "input.abc");
let reparsed = pandasm::parse_file_with_version(&pa_text, file.version)?;
assert_eq!(file.classes.len(), reparsed.classes.len());

// 2. Encode instructions via `erek_abc::isa` and construct a minimal .abc file via `Builder`:
let (code_bytes, _) = isa::encode(&[isa::insn::Returnundefined::new()]).unwrap();
let mut b = Builder::new();
b.set_api(12, "beta1");
let cls = b.add_global_class();
b.class_set_source_lang(cls, SourceLang::EcmaScript);
let proto = b.create_proto(Type::Tagged, &[]);
let main_fn = b.class_add_method(
    cls,
    "func_main_0",
    proto,
    AccessFlags::PUBLIC | AccessFlags::STATIC,
    &code_bytes,
    0,
    0,
);
b.method_set_source_lang(main_fn, SourceLang::EcmaScript);
b.deduplicate();
let built_bytes = b.finalize()?;
assert_eq!(decode(&built_bytes)?.classes.len(), 1);
# let _ = rewritten;
# Ok::<(), erek_abc::Error>(())
```

## Verification

```sh
./scripts/run-capped.sh cargo fmt -p erek-abc -- --check
./scripts/run-capped.sh cargo clippy -p erek-abc --all-targets -- -D warnings
./scripts/run-capped.sh cargo test -p erek-abc
RUSTDOCFLAGS="-D warnings" ./scripts/run-capped.sh cargo doc --no-deps -p erek-abc
./scripts/test-local.sh corpus
./scripts/test-local.sh oracle
```
