# `erek-hbc-file`

100% pure Safe Rust (`#![forbid(unsafe_code)]`) Meta Hermes Bytecode (`.hbc`) container reader, programmatic builder (`HbcBuilder`), literal/string/regex/debug decoders, and `hbcdump`-style `.hasm` disassembler (`ADR-26` §2.2, `#110`).

## Scope & Dependencies

- **Allowed internal workspace dependencies**: `erek-hbc-isa` only (`0` C/C++, `0` external crypto or bignum crates).
- **Supported versions**: Legacy Hermes `v84`, `v85`, `v89`, `v90`, `v94`, and `v96`.
- **Key modules**:
  - `header` / `sha1`: `128`-byte `BytecodeFileHeader` (`17` counts + `27B` pad in `v84`–`v85`; `19` counts + `19B` pad in `v89`–`v96`), pure-Rust FIPS 180-4 `sha1`, `BytecodeFileFooter` validation, `epilogue` preservation, and `inspect_summary`.
  - `strings`: RLE `StringKindEntry`, Jenkins identifier hashing (`HashString.h`), `SmallStringTableEntry` + `OverflowStringTableEntry`, 8-bit Latin-1/ASCII and 16-bit UTF-16LE decoding with lossless lone-surrogate MUTF-8/CESU-8 preservation (`ADR-09`), and arbitrary-length signed two's-complement `HbcBigInt` decimal formatting.
  - `sld`: Serialized Literal Buffer (`SLD`) RLE reader & writer (`NewArrayWithBuffer`, `NewObjectWithBuffer`) with `MAX_SLD_DUMP_ITEMS` / `MAX_SLD_DISASM_ITEMS` RLE amplification bounds.
  - `regex`: `RegexBytecodeHeader` (`6B`) + all `29` `HbcRegexOpcode` instruction decoders.
  - `debug`: Global `DebugInfo` & per-function `DebugOffsets` across both `v84`–`v90` (`20B` header + `lexicalData`) and `v94`–`v96` (`28B` header + `scopeDescData` + `textifiedCallees` + `stringTable`).
  - `decode`: `DecodeMode::{Strict, Forensic}` container reader with `O(1)` overflow-checked section slicing, `DecodeOptions::max_decoded_bytes` cumulative memory-amplification budgeting (`Error::DecodeBudgetExceeded`), and `decode_unlinked` forensic fallback.
  - `builder` / `hasm`: Deterministic (`N20`) `HbcBuilder` and streaming `hbcdump`-style `.hasm` disassembler (`disassemble_hbc_to_writer`, `disassemble_hbc`, `disassemble_function`).
