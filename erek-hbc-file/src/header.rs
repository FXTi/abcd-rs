//! `BytecodeFileHeader` (`128B`), `V98Variant`, `BytecodeOptions`, `BytecodeFileFooter` (`20B`),
//! and lightweight `inspect_summary` helpers (`v84`–`v99`).

use erek_hbc_isa::HbcVersion;

use crate::error::Error;
use crate::sha1::sha1;

/// Execution-form Hermes Bytecode magic (`"Hermes"` in ancient Greek UTF-16BE truncated to 8B).
pub const HBC_MAGIC: u64 = 0x1F19_03C1_03BC_1FC6;

/// Delta-prepped Hermes Bytecode magic (`!HBC_MAGIC`, non-executable binary-diff form).
pub const HBC_DELTA_MAGIC: u64 = !HBC_MAGIC;

/// Fixed byte size of `BytecodeFileHeader` across `v84`–`v99`.
pub const HEADER_SIZE: usize = 128;

/// Fixed byte size of `BytecodeFileFooter` (20-byte SHA-1 digest).
pub const FOOTER_SIZE: usize = 20;

/// Minimum valid `.hbc` container length (`128`-byte header + `20`-byte footer).
pub const MIN_FILE_SIZE: usize = HEADER_SIZE + FOOTER_SIZE;

/// Standard 4-byte (`alignof(uint32_t)`) section alignment inside `.hbc` containers.
pub const BYTECODE_ALIGNMENT: usize = 4;

/// Align `offset` upward to the next 4-byte (`BYTECODE_ALIGNMENT`) boundary.
#[must_use]
#[inline]
pub const fn align4(offset: usize) -> Option<usize> {
    match offset.checked_add(3) {
        Some(v) => Some(v & !3usize),
        None => None,
    }
}

/// Sub-version layout variant of Hermes `v98` (`BytecodeFileHeader` & `DebugInfoHeader`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum V98Variant {
    /// Release `v98` (`hermes-v250829098.0.19+`, includes `numStringSwitchImms` and `16B` `DebugInfoHeader`).
    Release,
    /// Early `v98` (pre-May-2025 `static_h` before `numStringSwitchImms`, with `20B` `DebugInfoHeader`).
    Early,
}

/// 1-byte `BytecodeOptions` bitfield stored in `BytecodeFileHeader`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct BytecodeOptions {
    /// Compiled with `-fstatic-builtins` (bit 0).
    pub static_builtins: bool,
    /// CommonJS modules statically resolved to numeric IDs (bit 1).
    pub cjs_modules_statically_resolved: bool,
    /// Bundle contains at least one `async` function (bit 2 in `v84`–`v96`; removed and `false` in `v98`+).
    pub has_async: bool,
    /// Any additional raw flag bits preserved round-trip.
    pub extra_bits: u8,
}

impl BytecodeOptions {
    /// Decode 1-byte Legacy (`v84`–`v96`) `BytecodeOptions` flags from little-endian bitfield order.
    #[must_use]
    #[inline]
    pub const fn from_u8(raw: u8) -> Self {
        Self {
            static_builtins: (raw & (1 << 0)) != 0,
            cjs_modules_statically_resolved: (raw & (1 << 1)) != 0,
            has_async: (raw & (1 << 2)) != 0,
            extra_bits: raw & !0x07,
        }
    }

    /// Decode 1-byte `BytecodeOptions` flags for `version` (`has_async` was removed in `v98`+).
    #[must_use]
    #[inline]
    pub const fn from_u8_for(version: HbcVersion, raw: u8) -> Self {
        if version.is_v1() {
            Self {
                static_builtins: (raw & (1 << 0)) != 0,
                cjs_modules_statically_resolved: (raw & (1 << 1)) != 0,
                has_async: false,
                extra_bits: raw & !0x03,
            }
        } else {
            Self::from_u8(raw)
        }
    }

    /// Encode Legacy (`v84`–`v96`) `BytecodeOptions` back into its wire byte.
    #[must_use]
    #[inline]
    pub const fn to_u8(self) -> u8 {
        let mut out = self.extra_bits & !0x07;
        if self.static_builtins {
            out |= 1 << 0;
        }
        if self.cjs_modules_statically_resolved {
            out |= 1 << 1;
        }
        if self.has_async {
            out |= 1 << 2;
        }
        out
    }

    /// Encode `BytecodeOptions` into its wire byte for `version`.
    #[must_use]
    #[inline]
    pub const fn to_u8_for(self, version: HbcVersion) -> u8 {
        if version.is_v1() {
            let mut out = self.extra_bits & !0x03;
            if self.static_builtins {
                out |= 1 << 0;
            }
            if self.cjs_modules_statically_resolved {
                out |= 1 << 1;
            }
            out
        } else {
            self.to_u8()
        }
    }
}

/// Parsed 128-byte `BytecodeFileHeader` normalized across `v84`–`v99`.
///
/// - In `v84` and `v85` (`!version.has_bigint_table()`), `bigIntCount` and `bigIntStorageSize`
///   are absent on disk (`padding` is `27` bytes) and normalize to `0`.
/// - In `v89`–`v96`, `padding` is `19` bytes and separate `arrayBuffer` / `objValueBuffer`
///   sizes are stored.
/// - In Hermes V1 (`v98`–`v99`), `literalValueBufferSize` replaces `arrayBufferSize` +
///   `objValueBufferSize` (`array_buffer_size` mirrors `literal_value_buffer_size` and
///   `obj_value_buffer_size` is `0`), accompanied by `objShapeTableCount` and (in Release `v98`
///   and `v99`) `numStringSwitchImms`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BytecodeFileHeader {
    /// Validated bytecode format version (`84, 85, 89, 90, 94, 96, 98, 99`).
    pub version: HbcVersion,
    /// 20-byte SHA-1 hash of the input JS source text (or `[0; 20]`).
    pub source_hash: [u8; 20],
    /// Total container byte length up to the end of `BytecodeFileFooter` (excluding epilogue).
    pub file_length: u32,
    /// Function index of the top-level global entry function (usually `0`).
    pub global_code_index: u32,
    /// Total number of functions in `functionHeaders`.
    pub function_count: u32,
    /// Number of RLE `StringKind::Entry` words in `stringKinds`.
    pub string_kind_count: u32,
    /// Number of `Identifier`-kind strings (and entries in `identifierHashes`).
    pub identifier_count: u32,
    /// Total number of entries in `smallStringTable`.
    pub string_count: u32,
    /// Number of entries in `overflowStringTable`.
    pub overflow_string_count: u32,
    /// Byte length of `stringStorage`.
    pub string_storage_size: u32,
    /// Number of entries in `bigIntTable` (`0` in `v84`/`v85`).
    pub bigint_count: u32,
    /// Byte length of `bigIntStorage` (`0` in `v84`/`v85`).
    pub bigint_storage_size: u32,
    /// Number of entries in `regExpTable`.
    pub regexp_count: u32,
    /// Byte length of `regExpStorage`.
    pub regexp_storage_size: u32,
    /// Byte length of `arrayBuffer` in `v84`–`v96`, or `literalValueBuffer` in `v98`–`v99`.
    pub array_buffer_size: u32,
    /// Byte length of `objKeyBuffer` (SLD object literal keys).
    pub obj_key_buffer_size: u32,
    /// Byte length of `objValueBuffer` in `v84`–`v96` (`0` in `v98`–`v99`).
    pub obj_value_buffer_size: u32,
    /// Byte length of unified `literalValueBuffer` in `v98`–`v99` (`0` in `v84`–`v96`).
    pub literal_value_buffer_size: u32,
    /// Number of 8-byte `ShapeTableEntry` records in `objShapeTable` (`v98`–`v99`; `0` in `v84`–`v96`).
    pub obj_shape_table_count: u32,
    /// Number of `StringSwitchImm` instructions in the module (Release `v98` & `v99`; `0` otherwise).
    pub num_string_switch_imms: u32,
    /// Split-bundle segment ID (`0` for main bundle).
    pub segment_id: u32,
    /// Number of CommonJS module entries in `cjsModuleTable`.
    pub cjs_module_count: u32,
    /// Number of entries in `functionSourceTable`.
    pub function_source_count: u32,
    /// Byte offset of global `DebugInfo` (`0` when absent).
    pub debug_info_offset: u32,
    /// Runtime bytecode options bitfield.
    pub options: BytecodeOptions,
    /// Sniffed `v98` layout sub-variant (`Some(Release | Early)` when `version == V98`, else `None`).
    pub v98_variant: Option<V98Variant>,
}

#[inline]
fn read_u32_le(bytes: &[u8], offset: usize) -> u32 {
    u32::from_le_bytes([
        bytes[offset],
        bytes[offset + 1],
        bytes[offset + 2],
        bytes[offset + 3],
    ])
}

impl BytecodeFileHeader {
    /// Parse the 128-byte `BytecodeFileHeader` at the start of `bytes`.
    pub fn parse(bytes: &[u8]) -> Result<Self, Error> {
        if bytes.len() < HEADER_SIZE {
            return Err(Error::TruncatedHeader {
                actual: bytes.len(),
                expected: HEADER_SIZE,
            });
        }

        let magic = u64::from_le_bytes([
            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
        ]);
        let raw_version = read_u32_le(bytes, 8);

        if magic == HBC_DELTA_MAGIC {
            return Err(Error::DeltaFormUnsupported {
                version: raw_version,
            });
        }
        if magic != HBC_MAGIC {
            return Err(Error::InvalidMagic { actual: magic });
        }

        let version =
            HbcVersion::from_u32(raw_version).ok_or(Error::UnsupportedVersion(raw_version))?;

        let mut source_hash = [0u8; 20];
        source_hash.copy_from_slice(&bytes[12..32]);

        let file_length = read_u32_le(bytes, 32);
        let global_code_index = read_u32_le(bytes, 36);
        let function_count = read_u32_le(bytes, 40);
        let string_kind_count = read_u32_le(bytes, 44);
        let identifier_count = read_u32_le(bytes, 48);
        let string_count = read_u32_le(bytes, 52);
        let overflow_string_count = read_u32_le(bytes, 56);
        let string_storage_size = read_u32_le(bytes, 60);

        if version.is_v1() {
            let bigint_count = read_u32_le(bytes, 64);
            let bigint_storage_size = read_u32_le(bytes, 68);
            let regexp_count = read_u32_le(bytes, 72);
            let regexp_storage_size = read_u32_le(bytes, 76);
            let literal_value_buffer_size = read_u32_le(bytes, 80);
            let obj_key_buffer_size = read_u32_le(bytes, 84);
            let obj_shape_table_count = read_u32_le(bytes, 88);

            let v98_variant = if version == HbcVersion::V98 {
                let u104 = read_u32_le(bytes, 104);
                let u108 = read_u32_le(bytes, 108);
                if u108 < HEADER_SIZE as u32 && u104 >= HEADER_SIZE as u32 {
                    Some(V98Variant::Early)
                } else {
                    Some(V98Variant::Release)
                }
            } else {
                None
            };

            let (
                num_string_switch_imms,
                segment_id,
                cjs_module_count,
                function_source_count,
                debug_info_offset,
                options,
            ) = if v98_variant == Some(V98Variant::Early) {
                (
                    0,
                    read_u32_le(bytes, 92),
                    read_u32_le(bytes, 96),
                    read_u32_le(bytes, 100),
                    read_u32_le(bytes, 104),
                    BytecodeOptions::from_u8_for(version, bytes[108]),
                )
            } else {
                (
                    read_u32_le(bytes, 92),
                    read_u32_le(bytes, 96),
                    read_u32_le(bytes, 100),
                    read_u32_le(bytes, 104),
                    read_u32_le(bytes, 108),
                    BytecodeOptions::from_u8_for(version, bytes[112]),
                )
            };

            return Ok(Self {
                version,
                source_hash,
                file_length,
                global_code_index,
                function_count,
                string_kind_count,
                identifier_count,
                string_count,
                overflow_string_count,
                string_storage_size,
                bigint_count,
                bigint_storage_size,
                regexp_count,
                regexp_storage_size,
                array_buffer_size: literal_value_buffer_size,
                obj_key_buffer_size,
                obj_value_buffer_size: 0,
                literal_value_buffer_size,
                obj_shape_table_count,
                num_string_switch_imms,
                segment_id,
                cjs_module_count,
                function_source_count,
                debug_info_offset,
                options,
                v98_variant,
            });
        }

        let (
            bigint_count,
            bigint_storage_size,
            regexp_count,
            regexp_storage_size,
            array_buffer_size,
            obj_key_buffer_size,
            obj_value_buffer_size,
            segment_id,
            cjs_module_count,
            function_source_count,
            debug_info_offset,
            options,
        ) = if version.has_bigint_table() {
            (
                read_u32_le(bytes, 64),
                read_u32_le(bytes, 68),
                read_u32_le(bytes, 72),
                read_u32_le(bytes, 76),
                read_u32_le(bytes, 80),
                read_u32_le(bytes, 84),
                read_u32_le(bytes, 88),
                read_u32_le(bytes, 92),
                read_u32_le(bytes, 96),
                read_u32_le(bytes, 100),
                read_u32_le(bytes, 104),
                BytecodeOptions::from_u8(bytes[108]),
            )
        } else {
            (
                0,
                0,
                read_u32_le(bytes, 64),
                read_u32_le(bytes, 68),
                read_u32_le(bytes, 72),
                read_u32_le(bytes, 76),
                read_u32_le(bytes, 80),
                read_u32_le(bytes, 84),
                read_u32_le(bytes, 88),
                read_u32_le(bytes, 92),
                read_u32_le(bytes, 96),
                BytecodeOptions::from_u8(bytes[100]),
            )
        };

        Ok(Self {
            version,
            source_hash,
            file_length,
            global_code_index,
            function_count,
            string_kind_count,
            identifier_count,
            string_count,
            overflow_string_count,
            string_storage_size,
            bigint_count,
            bigint_storage_size,
            regexp_count,
            regexp_storage_size,
            array_buffer_size,
            obj_key_buffer_size,
            obj_value_buffer_size,
            literal_value_buffer_size: 0,
            obj_shape_table_count: 0,
            num_string_switch_imms: 0,
            segment_id,
            cjs_module_count,
            function_source_count,
            debug_info_offset,
            options,
            v98_variant: None,
        })
    }

    /// Serialize this header into its exact 128-byte wire representation for `self.version`.
    #[must_use]
    pub fn to_bytes(&self) -> [u8; HEADER_SIZE] {
        let mut out = [0u8; HEADER_SIZE];
        out[0..8].copy_from_slice(&HBC_MAGIC.to_le_bytes());
        out[8..12].copy_from_slice(&self.version.as_u32().to_le_bytes());
        out[12..32].copy_from_slice(&self.source_hash);

        let mut cursor = 32usize;
        let mut push_u32 = |val: u32| {
            out[cursor..cursor + 4].copy_from_slice(&val.to_le_bytes());
            cursor += 4;
        };

        push_u32(self.file_length);
        push_u32(self.global_code_index);
        push_u32(self.function_count);
        push_u32(self.string_kind_count);
        push_u32(self.identifier_count);
        push_u32(self.string_count);
        push_u32(self.overflow_string_count);
        push_u32(self.string_storage_size);

        if self.version.is_v1() {
            let lit_val_sz = if self.literal_value_buffer_size != 0 {
                self.literal_value_buffer_size
            } else {
                self.array_buffer_size
            };
            push_u32(self.bigint_count);
            push_u32(self.bigint_storage_size);
            push_u32(self.regexp_count);
            push_u32(self.regexp_storage_size);
            push_u32(lit_val_sz);
            push_u32(self.obj_key_buffer_size);
            push_u32(self.obj_shape_table_count);
            if !(self.version == HbcVersion::V98 && self.v98_variant == Some(V98Variant::Early)) {
                push_u32(self.num_string_switch_imms);
            }
            push_u32(self.segment_id);
            push_u32(self.cjs_module_count);
            push_u32(self.function_source_count);
            push_u32(self.debug_info_offset);
            out[cursor] = self.options.to_u8_for(self.version);
            return out;
        }

        if self.version.has_bigint_table() {
            push_u32(self.bigint_count);
            push_u32(self.bigint_storage_size);
        }
        push_u32(self.regexp_count);
        push_u32(self.regexp_storage_size);
        push_u32(self.array_buffer_size);
        push_u32(self.obj_key_buffer_size);
        push_u32(self.obj_value_buffer_size);
        push_u32(self.segment_id);
        push_u32(self.cjs_module_count);
        push_u32(self.function_source_count);
        push_u32(self.debug_info_offset);

        out[cursor] = self.options.to_u8();
        out
    }
}

/// Fast `O(1)`-header + SHA-1 summary of a `.hbc` container (symmetric to `erek_abc_file::FileSummary`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HbcSummary {
    /// Parsed 128-byte header.
    pub header: BytecodeFileHeader,
    /// Stored 20-byte `BytecodeFileFooter` SHA-1 digest.
    pub footer_hash: [u8; 20],
    /// Computed 20-byte SHA-1 digest over `bytes[..file_length - 20]`.
    pub computed_hash: [u8; 20],
    /// Whether `footer_hash == computed_hash`.
    pub footer_valid: bool,
    /// Length in bytes of trailing epilogue metadata after `file_length`.
    pub epilogue_len: usize,
}

/// Check whether `bytes` begins with execution-form `HBC_MAGIC`.
#[must_use]
#[inline]
pub fn is_hbc_magic(bytes: &[u8]) -> bool {
    bytes.len() >= 8
        && u64::from_le_bytes([
            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
        ]) == HBC_MAGIC
}

/// Verify whether a `.hbc` container's 20-byte SHA-1 `BytecodeFileFooter` matches its body.
pub fn validate_footer_hash(bytes: &[u8]) -> Result<bool, Error> {
    let summary = inspect_summary(bytes)?;
    Ok(summary.footer_valid)
}

/// Parse the `.hbc` header, verify `file_length`, and check the 20-byte SHA-1 footer
/// without decoding global string or function tables.
pub fn inspect_summary(bytes: &[u8]) -> Result<HbcSummary, Error> {
    let header = BytecodeFileHeader::parse(bytes)?;
    let file_len = header.file_length as usize;
    if file_len < MIN_FILE_SIZE {
        return Err(Error::InvalidFileLength {
            file_length: header.file_length,
            min_length: MIN_FILE_SIZE,
        });
    }
    if bytes.len() < file_len {
        return Err(Error::TruncatedFile {
            declared_file_length: header.file_length,
            actual_len: bytes.len(),
        });
    }

    let body_end = file_len - FOOTER_SIZE;
    let mut footer_hash = [0u8; FOOTER_SIZE];
    footer_hash.copy_from_slice(&bytes[body_end..file_len]);
    let computed_hash = sha1(&bytes[..body_end]);

    Ok(HbcSummary {
        header,
        footer_hash,
        computed_hash,
        footer_valid: footer_hash == computed_hash,
        epilogue_len: bytes.len() - file_len,
    })
}
