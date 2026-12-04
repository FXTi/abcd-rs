# `erek-hbc-file`

100% pure Safe Rust (`#![forbid(unsafe_code)]`) Meta Hermes Bytecode (`.hbc`) container reader, programmatic builder (`HbcBuilder`), literal/string/shape/regex/debug decoders, and `hbcdump`-style `.hasm` disassembler (`ADR-26` §2.2, `#110`, `#111`).

## Scope & Dependencies

- **Allowed internal workspace dependencies**: `erek-hbc-isa` only (`0` C/C++, `0` external crypto or bignum crates).
- **Supported versions**: Legacy Hermes `v84`, `v85`, `v89`, `v90`, `v94`, `v96` and Hermes V1 `v98` (`Early` & `Release` sub-variants) and `v99` (canonical production emit target).
- **Key modules**:
  - `header` / `sha1`: `128`-byte `BytecodeFileHeader` across Legacy (`v84`–`v85` without `BigInt`, `v89`–`v96` with `BigInt`) and Hermes V1 (`v98` Early/Release `O(1)` layout sniffer & `v99`), pure-Rust FIPS 180-4 `sha1`, `BytecodeFileFooter` validation, `epilogue` preservation, and `inspect_summary`.
  - `strings`: RLE `StringKindEntry`, Jenkins identifier hashing (`HashString.h`), `SmallStringTableEntry` + `OverflowStringTableEntry`, 8-bit Latin-1/ASCII and 16-bit UTF-16LE decoding with lossless lone-surrogate MUTF-8/CESU-8 preservation (`ADR-09`), and arbitrary-length signed two's-complement `HbcBigInt` decimal formatting.
  - `sld`: Version-aware Serialized Literal Buffer (`SLD`) RLE reader & writer across Legacy (`arrayBuffer`, `objKeyBuffer`, `objValueBuffer`) and Hermes V1 (`literalValueBuffer`, `objKeyBuffer`, `ShapeTableEntry`, `SldValue::Undefined`, `v99` `SldValue::PrivateName` key tags) with `MAX_SLD_DUMP_ITEMS` / `MAX_SLD_DISASM_ITEMS` RLE amplification bounds.
  - `regex`: `RegexBytecodeHeader` (`6B`) + all `29` `HbcRegexOpcode` instruction decoders.
  - `debug` / `debug_encode`: Global `DebugInfo` & per-function `DebugOffsets` across `v84`–`v90` (`20B` header + `lexicalData`), `v94`–`v96` (`28B` header + `scopeDescData` + `textifiedCallees` + `stringTable`), Early `v98` (`20B` header), and Release `v98` / `v99` (`16B` header + `4B` `DebugOffsets` + 4-header SLEB128 `sourceLocations` with `(ltag & 1) == 0` absent markers).
  - `decode` / `func_decode`: `DecodeMode::{Strict, Forensic}` container reader (`16B`/`31B` Legacy & `12B`/`37B`/`36B` V1 function headers, `FuncKind`, `SwitchImm` / `UIntSwitchImm` / `StringSwitchImm`) with `O(1)` overflow-checked section slicing, `DecodeOptions::max_decoded_bytes` cumulative memory-amplification budgeting, and `decode_unlinked` forensic fallback.
  - `builder` / `func_encode` / `hasm` / `hasm_inst`: Deterministic (`N20`) `HbcBuilder` (`v84`–`v99`, `BTreeMap` `ShapeTable` deduplication, `0xFF` property-cache auto-sizing, `StringSwitchImm` table-ID normalization) and streaming `hbcdump`-style `.hasm` disassembler across all `202` `HbcOp` variants.
