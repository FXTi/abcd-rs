//! Real `hermesc` inline micro-vectors (`v84`, `v89`, `v96`, `v98`, `v99` — always executed in L1
//! `cargo test`) plus `#[ignore]` bidirectional live differential & full `7,706`-fixture corpus
//! tests against `exports/hermes-cli/{v84,v89,v96,v98,v99}/{hermesc,hbcdump,hermes}` and
//! `exports/hbc-corpus/index.jsonl` (`#110`, `#111`).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use erek_hbc_file::{
    BigIntId, DEBUG_V1_INVALID_SOURCE_MAPPING_URL_ID, DebugFileRegion, DebugSourceLocation,
    FunctionDebugOffsets, FunctionId, FunctionSourceLocations, FunctionSpec, HbcBuilder,
    HbcDebugInfo, HbcFile, HbcOp, HbcString, HbcVersion, Label, LabelExceptionHandler, Reg,
    ShapeId, SldValue, StringId, V1_PROPERTY_CACHING_DISABLED, V98Variant, call_arg_reg_for,
    call_this_reg_for, disassemble_hbc, validate_footer_hash,
};

// Real `exports/hermes-cli/v84/hermesc -emit-binary -g` output for:
// `function f(a, b) { return a + b + "hi\uD800"; }` (362 bytes)
const HERMESC_V84_VECTOR: &[u8] = &[
    0xc6, 0x1f, 0xbc, 0x03, 0xc1, 0x03, 0x19, 0x1f, 0x54, 0x00, 0x00, 0x00, 0xd4, 0xbd, 0xa7, 0x79,
    0x70, 0x86, 0x7a, 0xa6, 0x34, 0xd1, 0xcd, 0x1d, 0xdd, 0xa3, 0x98, 0xcc, 0x77, 0xa4, 0x54, 0xb7,
    0x6a, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00,
    0x01, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0e, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x08, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0xc8, 0x00, 0x00, 0x02, 0x19, 0x00, 0x00, 0x00, 0xf8, 0x00, 0x00, 0x04, 0x00, 0x00, 0x01, 0x12,
    0xe1, 0x00, 0x00, 0x06, 0x15, 0x00, 0x01, 0x00, 0x00, 0x01, 0x00, 0x04, 0x00, 0x00, 0x00, 0x12,
    0x02, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x80, 0x07, 0x9e, 0x01, 0x00, 0x00, 0x00, 0x00, 0x06,
    0x11, 0x00, 0x00, 0x03, 0x0c, 0x00, 0x00, 0x01, 0x67, 0x6c, 0x6f, 0x62, 0x61, 0x6c, 0x66, 0x00,
    0x68, 0x00, 0x69, 0x00, 0x00, 0xd8, 0x00, 0x00, 0x31, 0x02, 0x00, 0x00, 0x00, 0x30, 0x00, 0x60,
    0x01, 0x00, 0x01, 0x00, 0x2e, 0x00, 0x37, 0x00, 0x01, 0x01, 0x02, 0x00, 0x70, 0x00, 0x5e, 0x58,
    0x00, 0x68, 0x01, 0x01, 0x68, 0x00, 0x02, 0x16, 0x01, 0x01, 0x00, 0x6d, 0x00, 0x01, 0x00, 0x16,
    0x00, 0x01, 0x00, 0x5e, 0x58, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x0e, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x06, 0x00, 0x00, 0x00,
    0x01, 0x00, 0x00, 0x00, 0x1c, 0x00, 0x00, 0x00, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x06, 0x00, 0x00, 0x00, 0x76, 0x38, 0x34, 0x2e, 0x6a, 0x73, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x01, 0x07, 0x00, 0x00, 0x07, 0x00, 0x00, 0x09,
    0x01, 0x2e, 0x01, 0x7f, 0x01, 0x01, 0x01, 0x06, 0x01, 0x1a, 0x02, 0x08, 0x00, 0x00, 0x05, 0x00,
    0x79, 0x7f, 0x7f, 0x00, 0x00, 0x00, 0xf8, 0x91, 0x6e, 0xd7, 0xe3, 0xa1, 0xd0, 0x94, 0xa6, 0xd9,
    0x7e, 0x0e, 0xd3, 0x55, 0x5c, 0x62, 0x13, 0xfa, 0xe6, 0x3f,
];

// Real `exports/hermes-cli/v89/hermesc -emit-binary -g` output for:
// `function f(a) { return a + 128n; }` (351 bytes)
const HERMESC_V89_VECTOR: &[u8] = &[
    0xc6, 0x1f, 0xbc, 0x03, 0xc1, 0x03, 0x19, 0x1f, 0x59, 0x00, 0x00, 0x00, 0xcc, 0x84, 0x57, 0xd4,
    0x24, 0x6a, 0xb7, 0x0f, 0x09, 0x6f, 0x72, 0xcb, 0x27, 0x3a, 0x98, 0xc2, 0x75, 0x3f, 0xe6, 0x9e,
    0x5f, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00,
    0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x07, 0x00, 0x00, 0x00,
    0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0xc8, 0x00, 0x00, 0x02, 0x19, 0x00, 0x00, 0x00, 0xf0, 0x00, 0x00, 0x04, 0x00, 0x00, 0x01, 0x12,
    0xe1, 0x00, 0x00, 0x04, 0x0e, 0x80, 0x00, 0x00, 0xf8, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00, 0x12,
    0x01, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x80, 0x07, 0x9e, 0x01, 0x00, 0x00, 0x00, 0x00, 0x06,
    0x0c, 0x00, 0x00, 0x01, 0x67, 0x6c, 0x6f, 0x62, 0x61, 0x6c, 0x66, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x02, 0x00, 0x00, 0x00, 0x80, 0x00, 0x00, 0x00, 0x33, 0x01, 0x00, 0x00, 0x00, 0x32, 0x00, 0x62,
    0x01, 0x00, 0x01, 0x00, 0x30, 0x00, 0x39, 0x00, 0x01, 0x01, 0x01, 0x00, 0x74, 0x00, 0x60, 0x5a,
    0x00, 0x6a, 0x01, 0x01, 0x6f, 0x00, 0x00, 0x00, 0x16, 0x00, 0x01, 0x00, 0x60, 0x5a, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0e, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00,
    0x01, 0x00, 0x00, 0x00, 0x06, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x19, 0x00, 0x00, 0x00,
    0x1d, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x06, 0x00, 0x00, 0x00, 0x76, 0x38, 0x39, 0x2e,
    0x6a, 0x73, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01,
    0x01, 0x07, 0x00, 0x00, 0x07, 0x00, 0x00, 0x09, 0x01, 0x21, 0x01, 0x7f, 0x01, 0x01, 0x01, 0x07,
    0x01, 0x17, 0x02, 0x05, 0x00, 0x79, 0x7f, 0x7f, 0x00, 0x00, 0x00, 0xd2, 0x3e, 0xef, 0x54, 0x1c,
    0x72, 0x52, 0xa4, 0xdf, 0x07, 0xc5, 0x05, 0x0c, 0x3e, 0x70, 0xc0, 0x22, 0x72, 0xbf, 0x6a,
];

// Real `exports/hermes-cli/v96/hermesc -emit-binary -g` output for:
// `function f(x) { switch(x) { case 0: return [1, 2]; case 1: return {k: 9}; default: return 0n; } }` (503 bytes)
const HERMESC_V96_VECTOR: &[u8] = &[
    0xc6, 0x1f, 0xbc, 0x03, 0xc1, 0x03, 0x19, 0x1f, 0x60, 0x00, 0x00, 0x00, 0x35, 0xb8, 0x5c, 0xcc,
    0x91, 0x1c, 0x6e, 0x58, 0xde, 0x9e, 0x9b, 0xa4, 0x49, 0x13, 0xca, 0x47, 0x55, 0xfe, 0x1f, 0x1e,
    0xf7, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00,
    0x02, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x08, 0x00, 0x00, 0x00,
    0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x38, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0xd8, 0x00, 0x00, 0x02, 0x19, 0x00, 0x00, 0x00, 0x20, 0x01, 0x00, 0x06, 0x00, 0x00, 0x01, 0x12,
    0xf1, 0x00, 0x00, 0x04, 0x2c, 0x80, 0x00, 0x00, 0x2c, 0x01, 0x00, 0x04, 0x00, 0x00, 0x00, 0x12,
    0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x80, 0x07, 0x9e, 0x01, 0x00, 0xda, 0xaa, 0x01, 0x00,
    0x00, 0x00, 0x00, 0x06, 0x0c, 0x00, 0x00, 0x01, 0x0e, 0x00, 0x00, 0x01, 0x67, 0x6c, 0x6f, 0x62,
    0x61, 0x6c, 0x66, 0x6b, 0x72, 0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x34, 0x01, 0x00, 0x00, 0x00, 0x32, 0x00, 0x64,
    0x02, 0x00, 0x01, 0x00, 0x30, 0x01, 0x3b, 0x01, 0x02, 0x01, 0x01, 0x00, 0x76, 0x01, 0x62, 0x5c,
    0x01, 0x6c, 0x01, 0x01, 0x62, 0x7a, 0x00, 0xbc, 0x1c, 0x00, 0x01, 0x6e, 0x00, 0x01, 0xbc, 0x0a,
    0x00, 0x01, 0x71, 0x00, 0x00, 0x00, 0x5c, 0x00, 0x03, 0x00, 0x6e, 0x01, 0x09, 0x3f, 0x00, 0x01,
    0x02, 0x5c, 0x00, 0x05, 0x00, 0x02, 0x00, 0x02, 0x00, 0x00, 0x00, 0x5c, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x15, 0x00, 0x00, 0x00,
    0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x06, 0x00, 0x00, 0x00,
    0x01, 0x00, 0x00, 0x00, 0x6e, 0x00, 0x00, 0x00, 0x74, 0x00, 0x00, 0x00, 0x75, 0x00, 0x00, 0x00,
    0x75, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x06, 0x00, 0x00, 0x00, 0x76, 0x39, 0x36, 0x2e,
    0x6a, 0x73, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01,
    0x01, 0x07, 0x00, 0x00, 0x00, 0x00, 0x07, 0x00, 0x00, 0x00, 0x00, 0x09, 0x01, 0xe0, 0x00, 0x00,
    0x00, 0x01, 0x7f, 0x01, 0x01, 0x01, 0x04, 0x00, 0x10, 0x00, 0xff, 0xff, 0xff, 0xff, 0x0f, 0x02,
    0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x0f, 0x07, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff,
    0x0f, 0x08, 0x01, 0xc3, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x0f, 0x04, 0x02, 0x01, 0x6f, 0x00,
    0xff, 0xff, 0xff, 0xff, 0x0f, 0x7f, 0x05, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x0f, 0x04,
    0x00, 0x79, 0x00, 0xff, 0xff, 0xff, 0xff, 0x0f, 0x02, 0x01, 0x70, 0x00, 0xff, 0xff, 0xff, 0xff,
    0x0f, 0x7f, 0x08, 0x00, 0x79, 0x00, 0xff, 0xff, 0xff, 0xff, 0x0f, 0x7f, 0x7f, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x67, 0x69, 0x1b, 0x41, 0x60, 0xd7, 0x7d, 0xd6, 0xc6, 0xaf, 0xaa, 0x53, 0x06,
    0xbf, 0x4f, 0x00, 0xc7, 0xc8, 0x08, 0x6b,
];

// Real `exports/hermes-cli/v98/hermesc -emit-binary -g` output for:
// `function f(s) { switch(s) { case "a": return {x: 1, y: undefined}; case "b": return [7, 8]; default: return 0; } }` (510 bytes)
const HERMESC_V98_VECTOR: &[u8] = &[
    0xc6, 0x1f, 0xbc, 0x03, 0xc1, 0x03, 0x19, 0x1f, 0x62, 0x00, 0x00, 0x00, 0x75, 0x82, 0xde, 0xa7,
    0xa0, 0x17, 0x25, 0x9f, 0xb5, 0x36, 0x8e, 0x25, 0x87, 0xab, 0x2e, 0xb0, 0x36, 0x71, 0x18, 0x5b,
    0xfe, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00,
    0x03, 0x00, 0x00, 0x00, 0x06, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x0f, 0x00, 0x00, 0x00, 0x05, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x88, 0x01, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x30, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x20, 0x5c, 0x01, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x20, 0x03, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x80,
    0x07, 0x9e, 0x01, 0x00, 0xf9, 0xe7, 0x01, 0x00, 0xe8, 0xe3, 0x01, 0x00, 0x00, 0x00, 0x00, 0x06,
    0x08, 0x00, 0x00, 0x01, 0x0c, 0x00, 0x00, 0x01, 0x0e, 0x00, 0x00, 0x01, 0x10, 0x00, 0x00, 0x01,
    0x12, 0x00, 0x00, 0x01, 0x67, 0x6c, 0x6f, 0x62, 0x61, 0x6c, 0x62, 0x66, 0x78, 0x79, 0x00, 0x00,
    0x71, 0x01, 0x00, 0x00, 0x00, 0x61, 0x72, 0x07, 0x00, 0x00, 0x00, 0x08, 0x00, 0x00, 0x00, 0x00,
    0x52, 0x04, 0x00, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00,
    0x43, 0x03, 0x00, 0x00, 0x00, 0x3d, 0x02, 0x93, 0x00, 0x84, 0x01, 0x00, 0x01, 0x00, 0x4a, 0x02,
    0x01, 0x00, 0x03, 0x00, 0x76, 0x00, 0x89, 0x02, 0x01, 0x90, 0x01, 0x01, 0x00, 0xd3, 0x1a, 0x01,
    0x02, 0x90, 0x01, 0x02, 0x00, 0xd3, 0x08, 0x01, 0x02, 0x97, 0x00, 0x76, 0x00, 0x06, 0x01, 0x02,
    0x00, 0x02, 0x00, 0x06, 0x00, 0x76, 0x01, 0x01, 0x01, 0x00, 0x00, 0x00, 0x00, 0x76, 0x01, 0x00,
    0xf0, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x16, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00,
    0x00, 0x01, 0x00, 0x00, 0x12, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x06, 0x01, 0x00, 0x00,
    0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x29, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00,
    0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x12, 0x00, 0x00, 0x00, 0x13, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x06, 0x00, 0x00, 0x00,
    0x01, 0x00, 0x00, 0x00, 0x38, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x06, 0x00, 0x00, 0x00,
    0x76, 0x39, 0x38, 0x2e, 0x6a, 0x73, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x01, 0x01, 0x00, 0x00, 0x01, 0x00, 0x09, 0x01, 0x00, 0x05, 0x01, 0x00, 0x06,
    0x03, 0xf1, 0x00, 0x01, 0x7f, 0x01, 0x01, 0x01, 0x00, 0x00, 0x01, 0x00, 0x07, 0x01, 0x10, 0x04,
    0x00, 0x04, 0x01, 0x00, 0x04, 0x00, 0x02, 0x03, 0xd5, 0x00, 0x05, 0x02, 0x03, 0x6f, 0x7f, 0x08,
    0x01, 0x79, 0x02, 0x03, 0x60, 0x7f, 0x06, 0x01, 0x79, 0x7f, 0x2a, 0x71, 0x28, 0xf6, 0xca, 0x3e,
    0xe2, 0xd7, 0x22, 0xc5, 0xa9, 0xe3, 0x4a, 0x34, 0x28, 0xd5, 0xdc, 0x60, 0x63, 0xd6,
];

// Real `exports/hermes-cli/v99/hermesc -emit-binary -g` output for:
// `class C { #p = 42; get(k) { switch(k) { case 0: return this.#p; case 1: return {a: undefined, b: 9}; default: return 99n; } } }` (568 bytes)
const HERMESC_V99_VECTOR: &[u8] = &[
    0xc6, 0x1f, 0xbc, 0x03, 0xc1, 0x03, 0x19, 0x1f, 0x63, 0x00, 0x00, 0x00, 0xd2, 0x25, 0xa2, 0x80,
    0x94, 0x03, 0x4c, 0xf9, 0x6c, 0xcc, 0x7e, 0x5d, 0x04, 0x7f, 0x41, 0x00, 0x43, 0xa4, 0x39, 0xef,
    0x38, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00,
    0x03, 0x00, 0x00, 0x00, 0x06, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0d, 0x00, 0x00, 0x00,
    0x01, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x06, 0x00, 0x00, 0x00, 0x05, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xac, 0x01, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x5c, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x20, 0x2c, 0x01, 0x00, 0x02,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04, 0x84, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x20, 0x03, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x80, 0x70, 0x82, 0x01, 0x00,
    0xe9, 0x70, 0x32, 0x02, 0x43, 0x8e, 0x01, 0x00, 0x00, 0x00, 0x00, 0x01, 0x02, 0x00, 0x00, 0x03,
    0x08, 0x00, 0x00, 0x06, 0x10, 0x00, 0x00, 0x01, 0x14, 0x00, 0x00, 0x02, 0x18, 0x00, 0x00, 0x01,
    0x43, 0x67, 0x65, 0x74, 0x67, 0x6c, 0x6f, 0x62, 0x61, 0x6c, 0x23, 0x70, 0x62, 0x00, 0x00, 0x00,
    0x61, 0x71, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x52, 0x03, 0x00, 0x05, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
    0x63, 0x00, 0x00, 0x00, 0x40, 0x01, 0x01, 0x9f, 0x02, 0x04, 0x00, 0x00, 0x00, 0x37, 0x01, 0x00,
    0x02, 0x80, 0x03, 0x02, 0x01, 0x01, 0x00, 0x10, 0x03, 0x02, 0x90, 0x02, 0x01, 0x00, 0x84, 0x01,
    0x01, 0x02, 0x00, 0x5c, 0x03, 0x01, 0x02, 0x00, 0x93, 0x00, 0x76, 0x00, 0x89, 0x01, 0x01, 0x97,
    0x00, 0xd4, 0x19, 0x00, 0x01, 0x8b, 0x00, 0x01, 0xd4, 0x0a, 0x00, 0x01, 0x8e, 0x01, 0x00, 0x00,
    0x76, 0x01, 0x01, 0x01, 0x00, 0x00, 0x00, 0x00, 0x76, 0x01, 0x89, 0x02, 0x00, 0x34, 0x01, 0x00,
    0x3b, 0x01, 0x01, 0x00, 0x65, 0x01, 0x02, 0x00, 0x01, 0x76, 0x01, 0x00, 0x04, 0x01, 0x00, 0x00,
    0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x28, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x12,
    0x00, 0x00, 0x00, 0x00, 0x2c, 0x01, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x2f, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x15, 0x1f, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
    0x06, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x4e, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x06, 0x00, 0x00, 0x00, 0x76, 0x39, 0x39, 0x2e, 0x6a, 0x73, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x01, 0x00, 0x00, 0x01, 0x00, 0x03, 0x03, 0x00,
    0x01, 0x06, 0x01, 0x00, 0x04, 0x01, 0x00, 0x06, 0x01, 0x00, 0x07, 0x01, 0x00, 0x05, 0x01, 0x00,
    0x07, 0x01, 0xfe, 0x00, 0x7f, 0x02, 0x01, 0x14, 0x00, 0x00, 0x01, 0x00, 0x05, 0x01, 0x09, 0x04,
    0x00, 0x03, 0x01, 0x00, 0x04, 0x00, 0x04, 0x03, 0xd2, 0x00, 0x05, 0x02, 0x03, 0x61, 0x7f, 0x06,
    0x01, 0x79, 0x02, 0x03, 0x4b, 0x7c, 0x03, 0x01, 0x00, 0x03, 0x03, 0x28, 0x03, 0x04, 0x01, 0x00,
    0x05, 0x01, 0x75, 0x7f, 0x54, 0xc4, 0xeb, 0x43, 0x68, 0xb7, 0x96, 0xb6, 0x1b, 0x78, 0x5c, 0x85,
    0xd7, 0x50, 0x45, 0x1d, 0xa3, 0x20, 0x42, 0x5d,
];

#[test]
fn decode_inline_real_hermesc_v84_v89_v96_v98_v99_vectors() {
    // 1. v84 vector: lone surrogate `"hi\uD800"`, `paramCount = 3` (`this + a + b`), v84 DebugInfo
    let f84 = HbcFile::decode(HERMESC_V84_VECTOR).expect("decode real v84 vector");
    assert_eq!(f84.version, HbcVersion::V84);
    assert_eq!(f84.functions.len(), 2);
    assert_eq!(f84.functions[1].param_count_incl_this, 3);
    assert_eq!(f84.functions[1].explicit_param_count(), 2);
    let lone_str = f84.string(StringId(1)).unwrap();
    assert!(lone_str.is_utf16);
    assert!(lone_str.utf8.is_none());
    assert_eq!(lone_str.to_utf16_units(), vec![0x0068, 0x0069, 0xD800]);
    assert_eq!(
        f84.debug_info.as_ref().unwrap().filenames[0].as_str(),
        Some("v84.js")
    );

    // 2. v89 vector: `128n` BigInt (`[0x80, 0x00]`), v89 DebugInfo
    let f89 = HbcFile::decode(HERMESC_V89_VECTOR).expect("decode real v89 vector");
    assert_eq!(f89.version, HbcVersion::V89);
    assert_eq!(f89.bigints.len(), 1);
    assert_eq!(f89.bigint(BigIntId(0)).unwrap().to_decimal_string(), "128");
    assert_eq!(
        f89.debug_info.as_ref().unwrap().filenames[0].as_str(),
        Some("v89.js")
    );

    // 3. v96 vector: `[1, 2]` SLD array, `0n` BigInt, v96 `DebugInfo` with scope descriptors
    let f96 = HbcFile::decode(HERMESC_V96_VECTOR).expect("decode real v96 vector");
    assert_eq!(f96.version, HbcVersion::V96);
    assert_eq!(f96.bigints.len(), 1);
    assert_eq!(f96.bigint(BigIntId(0)).unwrap().to_decimal_string(), "0");
    let arr = f96.decode_array_literal(0, 2).unwrap();
    assert_eq!(arr, vec![SldValue::Integer(1), SldValue::Integer(2)]);
    let dis96 = disassemble_hbc(&f96);
    assert!(dis96.contains("v96.js"));

    // 4. v98 Release vector: `ShapeTableEntry`, `Undefined` SLD value, `NewArrayWithBuffer`, V1 DebugInfo
    let f98 = HbcFile::decode(HERMESC_V98_VECTOR).expect("decode real v98 vector");
    assert_eq!(f98.version, HbcVersion::V98);
    assert_eq!(f98.header.v98_variant, Some(V98Variant::Release));
    assert_eq!(f98.obj_shape_table.len(), 1);
    let obj98 = f98.decode_v1_object_literal(ShapeId(0), 0).unwrap();
    assert_eq!(obj98.len(), 2);
    assert_eq!(obj98[0].1, SldValue::Integer(1));
    assert_eq!(obj98[1].1, SldValue::Undefined);
    assert_eq!(
        f98.debug_info.as_ref().unwrap().filenames[0].as_str(),
        Some("v98.js")
    );
    let dis98 = disassemble_hbc(&f98);
    assert!(dis98.contains("Object Shape Table:"));
    assert!(dis98.contains("Literal Value Buffer:"));

    // 5. v99 vector: ES6 `CreateBaseClass`, `#p` private field ops, `UIntSwitchImm`, `99n` BigInt, V1 DebugInfo
    let f99 = HbcFile::decode(HERMESC_V99_VECTOR).expect("decode real v99 vector");
    assert_eq!(f99.version, HbcVersion::V99);
    assert_eq!(f99.functions.len(), 3);
    assert_eq!(f99.bigints.len(), 1);
    assert_eq!(f99.bigint(BigIntId(0)).unwrap().to_decimal_string(), "99");
    assert_eq!(f99.obj_shape_table.len(), 1);
    let obj99 = f99.decode_v1_object_literal(ShapeId(0), 0).unwrap();
    assert_eq!(obj99[0].1, SldValue::Undefined);
    assert_eq!(obj99[1].1, SldValue::Integer(9));
    assert_eq!(
        f99.debug_info.as_ref().unwrap().filenames[0].as_str(),
        Some("v99.js")
    );
    let dis99 = disassemble_hbc(&f99);
    assert!(dis99.contains("CreateBaseClass"));
    assert!(dis99.contains("CreatePrivateName"));
    assert!(dis99.contains("Constructor<C>1"));
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .to_path_buf()
}

fn hermes_cli_dir() -> PathBuf {
    std::env::var_os("EREK_HERMES_CLI_ROOT")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo_root().join("exports/hermes-cli"))
}

fn hbc_corpus_dir() -> PathBuf {
    std::env::var_os("EREK_HBC_CORPUS_ROOT")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo_root().join("exports/hbc-corpus"))
}

fn extract_json_u32(line: &str, key: &str) -> Option<u32> {
    let pat = format!("\"{key}\": ");
    let start = line.find(&pat)? + pat.len();
    let digits: String = line[start..]
        .chars()
        .take_while(|c| c.is_ascii_digit())
        .collect();
    digits.parse().ok()
}

fn extract_json_str<'a>(line: &'a str, key: &str) -> Option<&'a str> {
    let pat = format!("\"{key}\": \"");
    let start = line.find(&pat)? + pat.len();
    let rest = &line[start..];
    let end = rest.find('"')?;
    Some(&rest[..end])
}

/// Bidirectional differential verification against Meta's official `hermesc`, `hbcdump`, and
/// `hermes` VM across all 5 CLIs (`v84, v89, v96, v98, v99`) PLUS full `7,706`-fixture corpus sweep
/// (`cargo test -p erek-hbc-file --test hermes_cli_oracle --release -- --ignored --nocapture`).
#[test]
#[ignore = "requires local hydrated exports/hermes-cli/{v84,v89,v96,v98,v99} and exports/hbc-corpus"]
fn bidirectional_live_hermes_cli_and_vm_execution_oracle() {
    let root = hermes_cli_dir();
    let scratch = std::env::temp_dir().join(format!("erek_hbc_oracle_{}", std::process::id()));
    let _ = fs::remove_dir_all(&scratch);
    fs::create_dir_all(&scratch).unwrap();

    // -------------------------------------------------------------------------
    // Part 1: Full `exports/hbc-corpus/index.jsonl` sweep (`7,706` fixtures across `v84..v99`)
    // -------------------------------------------------------------------------
    let corpus = hbc_corpus_dir();
    let index_path = corpus.join("index.jsonl");
    assert!(
        index_path.exists(),
        "missing {} (run `./scripts/fetch-corpus.sh hbc-all`)",
        index_path.display()
    );
    let index_text = fs::read_to_string(&index_path).unwrap();
    let mut total_corpus = 0usize;
    let mut v1_corpus = 0usize;
    for (lineno, line) in index_text.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let bc_ver = extract_json_u32(trimmed, "bytecode_version")
            .unwrap_or_else(|| panic!("line {}: missing bytecode_version", lineno + 1));
        let rel_hbc = extract_json_str(trimmed, "hbc")
            .unwrap_or_else(|| panic!("line {}: missing hbc path", lineno + 1));
        let expected_ver = HbcVersion::from_u32(bc_ver)
            .unwrap_or_else(|| panic!("line {}: unsupported version {bc_ver}", lineno + 1));

        let raw = fs::read(corpus.join(rel_hbc))
            .unwrap_or_else(|e| panic!("failed reading {rel_hbc}: {e}"));
        assert!(
            validate_footer_hash(&raw).unwrap_or(false),
            "SHA-1 footer mismatch in corpus fixture {rel_hbc}"
        );
        let decoded = HbcFile::decode(&raw)
            .unwrap_or_else(|e| panic!("Strict decode failed on {rel_hbc} (v{bc_ver}): {e}"));
        assert_eq!(
            decoded.version, expected_ver,
            "version mismatch on {rel_hbc}"
        );
        assert!(decoded.diagnostics.is_empty());

        let hasm = disassemble_hbc(&decoded);
        assert!(
            hasm.starts_with("Bytecode File Information:"),
            "empty/malformed disassembly on {rel_hbc}"
        );

        total_corpus += 1;
        if expected_ver.is_v1() {
            v1_corpus += 1;
        }
    }
    println!(
        "[hermes_cli_oracle] corpus sweep passed: {total_corpus} fixtures ({v1_corpus} V1 v98/v99 fixtures)"
    );
    assert!(
        total_corpus >= 7_706 && v1_corpus >= 3_690,
        "unexpectedly small corpus count: total={total_corpus}, v1={v1_corpus}"
    );

    // -------------------------------------------------------------------------
    // Part 2: Direction A — Compile complex JS with all 5 real `hermesc` CLIs -> `HbcFile::decode`
    // -------------------------------------------------------------------------
    let params_130: String = (0..130)
        .map(|i| format!("p{i}"))
        .collect::<Vec<_>>()
        .join(", ");
    for (dir_name, ver, has_bi) in [
        ("v84", HbcVersion::V84, false),
        ("v89", HbcVersion::V89, true),
        ("v96", HbcVersion::V96, true),
        ("v98", HbcVersion::V98, true),
        ("v99", HbcVersion::V99, true),
    ] {
        let hermesc = root.join(dir_name).join("hermesc");
        assert!(hermesc.exists(), "missing {}", hermesc.display());
        let bi_expr = if has_bi {
            "0x123456789abcdef0123456789abcdef0n"
        } else {
            "999"
        };
        let v1_extras = if ver.is_v1() {
            r#"
class Vault {
  #secret = 42;
  check(tag) {
    switch (tag) {
      case "alpha": return this.#secret;
      case "beta": return {x: undefined, y: 10};
      case "gamma": return {x: 1, y: 2};
      case "delta": return 99;
      default: return 0;
    }
  }
}
function* genFn(n) { yield n + 1; }
async function asyncFn(v) { return v; }
"#
        } else {
            ""
        };
        let long_lit = "L".repeat(280);
        let js_src = format!(
            r#"
"use strict";
{v1_extras}
function big({params_130}) {{
  let localSym = p0 + p129;
  try {{
    switch (p0) {{
      case 0: return [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20];
      case 1: return {{a: 1, b: "中文\uD800", c: "{long_lit}"}};
      case 2: return /^(foo|bar)+[0-9]{{1,3}}$/gi;
      case 3: return 33;
      case 4: return 44;
      case 5: return 55;
      default: return {bi_expr};
    }}
  }} catch (err) {{
    return localSym;
  }}
}}
print(big(3, 7));
"#
        );
        let js_path = scratch.join(format!("src_{dir_name}.js"));
        let hbc_path = scratch.join(format!("src_{dir_name}.hbc"));
        fs::write(&js_path, js_src).unwrap();

        for opt_flag in ["-O0", "-O"] {
            let status = Command::new(&hermesc)
                .args(["-emit-binary", opt_flag, "-g", "-out"])
                .arg(&hbc_path)
                .arg(&js_path)
                .status()
                .unwrap();
            assert!(status.success(), "{dir_name} hermesc {opt_flag} failed");

            let raw = fs::read(&hbc_path).unwrap();
            let file = HbcFile::decode(&raw).expect("Strict decode of real hermesc output");
            assert_eq!(file.version, ver);
            assert!(
                file.functions
                    .iter()
                    .any(|f| f.flags.overflowed && f.param_count_incl_this == 131)
            );
            assert!(file.header.overflow_string_count >= 1);
            assert!(!file.regexps.is_empty());
            assert!(file.debug_info.is_some());
            let hasm = disassemble_hbc(&file);
            assert!(hasm.contains("RegExp Bytecodes:"));
            if ver.is_v1() && opt_flag == "-O" {
                assert!(!file.obj_shape_table.is_empty());
                assert!(hasm.contains("Object Shape Table:"));
            }
        }
    }

    // -------------------------------------------------------------------------
    // Part 3: Direction B (Legacy `v84`, `v89`, `v96`) — `HbcBuilder` -> `hbcdump` + `hermes` VM
    // -------------------------------------------------------------------------
    for (dir_name, ver) in [
        ("v84", HbcVersion::V84),
        ("v89", HbcVersion::V89),
        ("v96", HbcVersion::V96),
    ] {
        let hbcdump = root.join(dir_name).join("hbcdump");
        let hermes_vm = root.join(dir_name).join("hermes");

        let mut b = HbcBuilder::new(ver);
        let s_global = b.add_string("global");
        let s_helper = b.add_string("compute");
        let s_utf16 = b.add_string("ok_中文");
        let id_print = b.add_identifier("print");
        let s_caught = b.add_string("caught_ok");
        let helper_id = FunctionId(1);

        let global_ops = vec![
            HbcOp::GetGlobalObject { dst: Reg(0) },
            HbcOp::TryGetById {
                dst: Reg(1),
                obj: Reg(0),
                cache_idx: 1,
                name_id: id_print,
            },
            HbcOp::LoadConstUndefined { dst: Reg(2) },
            HbcOp::Mov {
                dst: Reg(6),
                src: Reg(2),
            },
            HbcOp::LoadConstInt {
                dst: Reg(5),
                value: 1,
            },
            HbcOp::CallDirect {
                dst: Reg(3),
                argc: 2,
                func_id: helper_id,
            },
            HbcOp::LoadConstString {
                dst: Reg(4),
                str_id: s_utf16,
            },
            HbcOp::Call3 {
                dst: Reg(0),
                callee: Reg(1),
                arg0: Reg(2),
                arg1: Reg(3),
                arg2: Reg(4),
            },
            HbcOp::Ret { value: Reg(0) },
        ];
        let mut g_spec = FunctionSpec::new(s_global, 1, 13, global_ops);
        g_spec.highest_read_cache_index = 1;
        b.add_function(g_spec);

        let helper_ops = vec![
            HbcOp::LoadParam {
                dst: Reg(0),
                param_idx: 1,
            },
            HbcOp::SwitchImm {
                val: Reg(0),
                table_offset: 0,
                default_target: Label(6),
                min: 0,
                max: 1,
                cases: vec![(0, Label(2)), (1, Label(4))],
            },
            HbcOp::LoadConstInt {
                dst: Reg(1),
                value: 100,
            },
            HbcOp::Ret { value: Reg(1) },
            HbcOp::LoadConstString {
                dst: Reg(1),
                str_id: s_caught,
            },
            HbcOp::Throw { value: Reg(1) },
            HbcOp::LoadConstInt {
                dst: Reg(1),
                value: 42,
            },
            HbcOp::Ret { value: Reg(1) },
            HbcOp::Catch { dst: Reg(2) },
            HbcOp::Ret { value: Reg(2) },
        ];
        let mut h_spec = FunctionSpec::new(s_helper, 132, 4, helper_ops);
        h_spec.label_exception_handlers.push(LabelExceptionHandler {
            start: Label(0),
            end: Label(8),
            target: Label(8),
        });
        b.add_function(h_spec);

        let built_bytes = b.build().unwrap();
        let out_hbc = scratch.join(format!("built_{dir_name}.hbc"));
        fs::write(&out_hbc, &built_bytes).unwrap();

        let dump_out = Command::new(&hbcdump)
            .args(["-pretty-disassemble", "-c", "disassemble;quit"])
            .arg(&out_hbc)
            .output()
            .unwrap();
        assert!(
            dump_out.status.success(),
            "{dir_name} hbcdump rejected HbcBuilder output: {}",
            String::from_utf8_lossy(&dump_out.stderr)
        );

        let vm_out = Command::new(&hermes_vm).arg(&out_hbc).output().unwrap();
        if ver != HbcVersion::V84 {
            assert!(
                vm_out.status.success(),
                "{dir_name} hermes VM failed executing HbcBuilder output: {}",
                String::from_utf8_lossy(&vm_out.stderr)
            );
        }
        assert!(
            vm_out.stderr.is_empty(),
            "{dir_name} hermes VM stderr: {}",
            String::from_utf8_lossy(&vm_out.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&vm_out.stdout).trim(),
            "caught_ok ok_中文",
            "{dir_name} hermes VM stdout mismatch"
        );
    }

    // -------------------------------------------------------------------------
    // Part 4: Direction B (Hermes V1 `v98` & canonical `v99`) — `HbcBuilder` -> live `hbcdump` + `hermes -b` VM!
    // Exercises:
    // - Deduplicated `ShapeTable` + `NewObjectWithBufferV98` (including `SldValue::Undefined`)
    // - `NewArrayWithBuffer` (`literalValueBuffer`)
    // - Cached (`cache_idx: 0`) & uncached (`V1_PROPERTY_CACHING_DISABLED = 0xFF`) `GetById`
    // - Lexical environments & closures (`CreateTopLevelEnvironment`, `CreateClosure`, `GetParentEnvironment`, `LoadFromEnvironment`)
    // - `UIntSwitchImm` jump table + multi-function `StringSwitchImm` (`table_id` normalization & `numStringSwitchImms`)
    // - `37B` (`v98`) / `36B` (`v99`) overflow `FunctionHeader` with `Try/Catch` exception table
    // - `BigInt` arithmetic + V1 `DebugInfo` (`16B` header + 4-header SLEB128 `sourceLocations`)
    // -------------------------------------------------------------------------
    for (dir_name, ver) in [("v98", HbcVersion::V98), ("v99", HbcVersion::V99)] {
        let hbcdump = root.join(dir_name).join("hbcdump");
        let hermes_vm = root.join(dir_name).join("hermes");
        assert!(hbcdump.exists(), "missing {}", hbcdump.display());
        assert!(hermes_vm.exists(), "missing {}", hermes_vm.display());

        let mut b = HbcBuilder::new(ver);
        let s_global = b.add_string("global");
        let s_closure = b.add_string("closureSwitch");
        let s_try_fn = b.add_string("uintSwitchAndCatch");
        let s_alpha = b.add_string("alpha");
        let s_beta = b.add_string("beta");
        let s_caught = b.add_string("caught_v1");
        let id_print = b.add_identifier("print");
        let id_val = b.add_identifier("val");
        let id_opt = b.add_identifier("opt");

        // Two V1 object literals sharing deduplicated `ShapeId(0)` (`[val, opt]`):
        let keys = [SldValue::String(id_val), SldValue::String(id_opt)];
        let (sh0, obj_val_off0) = b
            .add_v1_object_literal(&keys, &[SldValue::Integer(77), SldValue::Undefined])
            .unwrap();
        let (sh0_dup, obj_val_off1) = b
            .add_v1_object_literal(&keys, &[SldValue::Integer(88), SldValue::Integer(1)])
            .unwrap();
        assert_eq!(sh0, ShapeId(0));
        assert_eq!(sh0_dup, ShapeId(0));

        let (arr_off, arr_cnt) = b
            .add_array_literal(&[
                SldValue::Integer(10),
                SldValue::Integer(20),
                SldValue::Integer(30),
            ])
            .unwrap();
        let bi_100 = b.add_bigint(100).unwrap();
        let bi_23 = b.add_bigint(23).unwrap();

        // Frame size = 20 for `global`:
        // V1 reserves 7 caller extra regs at frame end (`r13..r19`):
        // - `this` = `call_this_reg_for(ver, 20)` = `r12`
        // - `arg1` = `call_arg_reg_for(ver, 20, 1)` = `r11`
        // - `arg2..arg6` = `r10, r9, r8, r7, r6`!
        let frame_sz = 20u32;
        let r_this = call_this_reg_for(ver, frame_sz).unwrap();
        let r_arg1 = call_arg_reg_for(ver, frame_sz, 1).unwrap();
        let r_arg2 = call_arg_reg_for(ver, frame_sz, 2).unwrap();
        let r_arg3 = call_arg_reg_for(ver, frame_sz, 3).unwrap();
        let r_arg4 = call_arg_reg_for(ver, frame_sz, 4).unwrap();
        let r_arg5 = call_arg_reg_for(ver, frame_sz, 5).unwrap();
        let r_arg6 = call_arg_reg_for(ver, frame_sz, 6).unwrap();

        let global_ops = vec![
            // r0 = globalThis, r1 = print, r2 = undefined
            HbcOp::GetGlobalObject { dst: Reg(0) },
            HbcOp::TryGetById {
                dst: Reg(1),
                obj: Reg(0),
                cache_idx: 0,
                name_id: id_print,
            },
            HbcOp::LoadConstUndefined { dst: Reg(2) },
            // Create top-level env with slot[0] = 500, create closure fn1, call fn1("beta") -> r3 = 520
            HbcOp::CreateTopLevelEnvironment {
                dst: Reg(3),
                size: 1,
            },
            HbcOp::LoadConstInt {
                dst: Reg(4),
                value: 500,
            },
            HbcOp::StoreToEnvironment {
                env: Reg(3),
                slot: 0,
                value: Reg(4),
            },
            HbcOp::CreateClosure {
                dst: Reg(4),
                env: Reg(3),
                func_id: FunctionId(1),
            },
            HbcOp::LoadConstString {
                dst: Reg(5),
                str_id: s_beta,
            },
            HbcOp::Call2 {
                dst: Reg(3),
                callee: Reg(4),
                arg0: Reg(2),
                arg1: Reg(5),
            },
            // Call fn2(1) via `CreateClosure` + `Call` using V1 7-extra-reg StackFrameLayout -> r4 = "caught_v1"
            HbcOp::CreateClosure {
                dst: Reg(4),
                env: Reg(3),
                func_id: FunctionId(2),
            },
            HbcOp::Mov {
                dst: r_this,
                src: Reg(2),
            },
            HbcOp::LoadConstInt {
                dst: r_arg1,
                value: 1,
            },
            HbcOp::Call {
                dst: Reg(4),
                callee: Reg(4),
                argc: 2,
            },
            // Allocate V1 shape object 0 (`{val: 77, opt: undefined}`) & shape object 1 (`{val: 88, opt: 1}`)
            HbcOp::NewObjectWithBufferV98 {
                dst: Reg(5),
                shape_id: sh0_dup,
                val_buf_idx: obj_val_off1,
            },
            HbcOp::NewObjectWithBufferV98 {
                dst: Reg(5),
                shape_id: sh0,
                val_buf_idx: obj_val_off0,
            },
            // Cached read (`cache_idx: 1`) for `.val` (77) + uncached read (`0xFF`) for `.opt` (undefined)
            HbcOp::GetById {
                dst: r_arg3,
                obj: Reg(5),
                cache_idx: 1,
                name_id: id_val,
            },
            HbcOp::GetById {
                dst: r_arg4,
                obj: Reg(5),
                cache_idx: V1_PROPERTY_CACHING_DISABLED,
                name_id: id_opt,
            },
            // Array literal `[10, 20, 30]` -> read index 2 (`30`) into `r_arg5`
            HbcOp::NewArrayWithBuffer {
                dst: Reg(5),
                size_hint: arr_cnt as u16,
                static_elements: arr_cnt as u16,
                array_buf_idx: arr_off,
            },
            HbcOp::GetByIndex {
                dst: r_arg5,
                obj: Reg(5),
                index: 2,
            },
            // BigInt `100n + 23n = 123n` into `r_arg6`
            HbcOp::LoadConstBigInt {
                dst: Reg(5),
                bigint_id: bi_100,
            },
            HbcOp::LoadConstBigInt {
                dst: r_arg6,
                bigint_id: bi_23,
            },
            HbcOp::Add {
                dst: r_arg6,
                lhs: Reg(5),
                rhs: r_arg6,
            },
            // Call `print(r3=520, r4="caught_v1", r_arg3=77, r_arg4=undefined, r_arg5=30, r_arg6=123n)`
            // via `Call { dst: r0, callee: r1, argc: 7 }` (`this` + 6 args in `r12..r6`)!
            HbcOp::Mov {
                dst: r_this,
                src: Reg(2),
            },
            HbcOp::Mov {
                dst: r_arg1,
                src: Reg(3),
            },
            HbcOp::Mov {
                dst: r_arg2,
                src: Reg(4),
            },
            HbcOp::Call {
                dst: Reg(0),
                callee: Reg(1),
                argc: 7,
            },
            HbcOp::Ret { value: Reg(0) },
        ];
        let mut g_spec = FunctionSpec::new(s_global, 1, frame_sz, global_ops);
        g_spec.debug_offsets = Some(FunctionDebugOffsets::source_only(0));
        b.add_function(g_spec);

        // Function 1 (`closureSwitch(tag)`): Small 12B V1 header (no debug/eh),
        // `GetParentEnvironment` + `LoadFromEnvironment` + `StringSwitchImm` #0!
        let closure_ops = vec![
            HbcOp::GetParentEnvironment {
                dst: Reg(0),
                level: 0,
            },
            HbcOp::LoadFromEnvironment {
                dst: Reg(0),
                env: Reg(0),
                slot: 0,
            },
            HbcOp::LoadParam {
                dst: Reg(1),
                param_idx: 1,
            },
            HbcOp::StringSwitchImm {
                val: Reg(1),
                table_id: 0,
                default_target: Label(8),
                cases: vec![(s_alpha, Label(4)), (s_beta, Label(6))],
            },
            HbcOp::LoadConstInt {
                dst: Reg(2),
                value: 10,
            },
            HbcOp::Jmp { target: Label(9) },
            HbcOp::LoadConstInt {
                dst: Reg(2),
                value: 20,
            },
            HbcOp::Jmp { target: Label(9) },
            HbcOp::LoadConstZero { dst: Reg(2) },
            HbcOp::Add {
                dst: Reg(0),
                lhs: Reg(0),
                rhs: Reg(2),
            },
            HbcOp::Ret { value: Reg(0) },
        ];
        b.add_function(FunctionSpec::new(s_closure, 2, 4, closure_ops));

        // Function 2 (`uintSwitchAndCatch(x)`): Overflow `37B`/`36B` V1 header (`40` params + `try/catch` + debug),
        // `UIntSwitchImm` + second `StringSwitchImm` (also initialized with `table_id: 0` to test auto-normalization)!
        let try_ops = vec![
            HbcOp::LoadParam {
                dst: Reg(0),
                param_idx: 1,
            },
            HbcOp::UIntSwitchImm {
                val: Reg(0),
                default_target: Label(6),
                min: 0,
                max: 1,
                cases: vec![(0, Label(2)), (1, Label(4))],
            },
            HbcOp::LoadConstInt {
                dst: Reg(1),
                value: 111,
            },
            HbcOp::Ret { value: Reg(1) },
            HbcOp::LoadConstString {
                dst: Reg(1),
                str_id: s_caught,
            },
            HbcOp::Throw { value: Reg(1) },
            HbcOp::StringSwitchImm {
                val: Reg(0),
                table_id: 0,
                default_target: Label(7),
                cases: vec![(s_alpha, Label(7))],
            },
            HbcOp::LoadConstZero { dst: Reg(1) },
            HbcOp::Ret { value: Reg(1) },
            HbcOp::Catch { dst: Reg(2) },
            HbcOp::Ret { value: Reg(2) },
        ];
        let mut try_spec = FunctionSpec::new(s_try_fn, 40, 4, try_ops);
        try_spec
            .label_exception_handlers
            .push(LabelExceptionHandler {
                start: Label(0),
                end: Label(9),
                target: Label(9),
            });
        try_spec.debug_offsets = Some(FunctionDebugOffsets::source_only(0));
        b.add_function(try_spec);

        b.set_debug_info(HbcDebugInfo {
            filenames: vec![HbcString::from_latin1(b"built_v1.js", false, None)],
            file_regions: vec![DebugFileRegion {
                from_address: 0,
                filename_id: 0,
                source_mapping_url_id: DEBUG_V1_INVALID_SOURCE_MAPPING_URL_ID,
            }],
            function_locations: vec![
                FunctionSourceLocations {
                    offset: 0,
                    function_id: 0,
                    filename_id: 0,
                    start_line: 1,
                    start_column: 1,
                    start_env_idx: 0,
                    locations: vec![DebugSourceLocation {
                        address: 0,
                        filename_id: 0,
                        line: 1,
                        column: 1,
                        statement: 1,
                        scope_address: None,
                        env_reg: None,
                        env_idx: 0,
                    }],
                },
                FunctionSourceLocations {
                    offset: 0,
                    function_id: 2,
                    filename_id: 0,
                    start_line: 20,
                    start_column: 1,
                    start_env_idx: 0,
                    locations: vec![DebugSourceLocation {
                        address: 0,
                        filename_id: 0,
                        line: 21,
                        column: 3,
                        statement: 1,
                        scope_address: None,
                        env_reg: None,
                        env_idx: 0,
                    }],
                },
            ],
            lexical_entries: Vec::new(),
            scope_descriptors: Vec::new(),
            textified_callees: Vec::new(),
        });

        let built_v1 = b.build().expect("HbcBuilder V1 build");
        let self_dec = HbcFile::decode(&built_v1).expect("HbcFile::decode of built V1 container");
        assert_eq!(self_dec.header.num_string_switch_imms, 2);
        assert_eq!(self_dec.obj_shape_table.len(), 1);
        assert!(!self_dec.functions[1].flags.overflowed);
        assert!(self_dec.functions[2].flags.overflowed);
        // `read_cache_size == 2` (`cache_idx: 0` and `cache_idx: 1`; `0xFF` ignored!)
        assert_eq!(self_dec.functions[0].highest_read_cache_index, 2);

        let out_v1_hbc = scratch.join(format!("built_{dir_name}_v1.hbc"));
        fs::write(&out_v1_hbc, &built_v1).unwrap();

        let dump_out = Command::new(&hbcdump)
            .args(["-pretty-disassemble", "-c", "disassemble;quit"])
            .arg(&out_v1_hbc)
            .output()
            .unwrap();
        assert!(
            dump_out.status.success(),
            "{dir_name} hbcdump rejected HbcBuilder V1 output:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&dump_out.stdout),
            String::from_utf8_lossy(&dump_out.stderr)
        );
        let dump_stdout = String::from_utf8_lossy(&dump_out.stdout);
        assert!(dump_stdout.contains("Object Shape Table:"));
        assert!(dump_stdout.contains("StringSwitchImm"));
        assert!(dump_stdout.contains("UIntSwitchImm"));
        assert!(dump_stdout.contains("Debug source table:"));
        assert!(dump_stdout.contains("built_v1.js"));

        let vm_out = Command::new(&hermes_vm)
            .arg("-b")
            .arg(&out_v1_hbc)
            .output()
            .unwrap();
        assert!(
            vm_out.status.success(),
            "{dir_name} hermes -b failed executing HbcBuilder V1 output:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&vm_out.stdout),
            String::from_utf8_lossy(&vm_out.stderr)
        );
        assert!(
            vm_out.stderr.is_empty(),
            "{dir_name} hermes -b unexpected stderr: {}",
            String::from_utf8_lossy(&vm_out.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&vm_out.stdout).trim(),
            "520 caught_v1 77 undefined 30 123",
            "{dir_name} hermes -b stdout mismatch"
        );
        println!(
            "[hermes_cli_oracle] {dir_name} HbcBuilder -> hbcdump + hermes -b VM execution PASSED (`520 caught_v1 77 undefined 30 123`)"
        );
    }

    let _ = fs::remove_dir_all(&scratch);
}
