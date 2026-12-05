//! Deterministic in-memory PKZIP archive writer (`StoredZipBuilder`) for
//! hermetic container synthesis and adversarial L1 testing.
//!
//! Emits standard PKZIP 2.0 local file headers (`PK\x03\x04`), central
//! directory headers (`PK\x01\x02`), and end-of-central-directory (`PK\x05\x06`)
//! records in strict insertion order (`N20`), with zero timestamps/OS metadata
//! jitter and zero external compression state by default (`METHOD_STORED`).

use crate::Error;
use crate::magic::{ZIP_EMPTY_EOCD_MAGIC, ZIP_LOCAL_MAGIC};
use crate::zip::{METHOD_STORED, crc32_ieee};

const CD_MAGIC: [u8; 4] = *b"PK\x01\x02";
const ZIP_VERSION_20: u16 = 20;
const LOCAL_FIXED_LEN: usize = 30;
const CD_FIXED_LEN: usize = 46;
const EOCD_FIXED_LEN: usize = 22;

#[derive(Clone, Debug, PartialEq, Eq)]
struct RawEntry {
    name: Vec<u8>,
    method: u16,
    crc32: u32,
    uncompressed_size: u32,
    payload: Vec<u8>,
}

/// Convert `len` into a classic 32-bit PKZIP field, rejecting `>= u32::MAX`
/// (`0xFFFF_FFFF` is the ZIP64 sentinel).
#[inline]
fn checked_non_zip64_u32(len: usize) -> Result<u32, Error> {
    match u32::try_from(len) {
        Ok(v) if v < u32::MAX => Ok(v),
        _ => Err(Error::Zip64),
    }
}

/// Convert `count` into a classic 16-bit PKZIP entry count, rejecting
/// `>= u16::MAX` (`0xFFFF` is the ZIP64 EOCD entry-count sentinel).
#[inline]
fn checked_non_zip64_count(count: usize) -> Result<u16, Error> {
    match u16::try_from(count) {
        Ok(v) if v < u16::MAX => Ok(v),
        _ => Err(Error::Zip64),
    }
}

/// Validate that `name` is a safe relative archive entry path within the
/// 16-bit PKZIP name-length limit.
fn validate_entry_path(name: &str) -> Result<(), Error> {
    if name.is_empty() {
        return Err(Error::InvalidEntryPath {
            name: name.to_owned(),
            reason: "entry path must not be empty",
        });
    }
    if name.as_bytes().contains(&0) {
        return Err(Error::InvalidEntryPath {
            name: name.to_owned(),
            reason: "entry path must not contain NUL bytes",
        });
    }
    if name.contains('\\') {
        return Err(Error::InvalidEntryPath {
            name: name.to_owned(),
            reason: "entry path must not contain backslashes",
        });
    }
    if name.starts_with('/') {
        return Err(Error::InvalidEntryPath {
            name: name.to_owned(),
            reason: "entry path must be relative (leading '/' is not allowed)",
        });
    }
    for segment in name.split('/') {
        if segment == "." || segment == ".." {
            return Err(Error::InvalidEntryPath {
                name: name.to_owned(),
                reason: "entry path must not contain '.' or '..' segments",
            });
        }
    }
    if u16::try_from(name.len()).is_err() {
        return Err(Error::EntryTooLarge {
            name: name.to_owned(),
        });
    }
    Ok(())
}

/// Deterministic (`N20`) in-memory PKZIP archive builder.
///
/// Entries added via [`Self::add_file`] validate safe relative paths and
/// 32-bit non-ZIP64 bounds before storing uncompressed bytes ([`METHOD_STORED`])
/// with an IEEE 802.3 CRC-32 computed via [`crc32_ieee`]. Adversarial or
/// DEFLATE-precompressed test fixtures can inject raw name, method, CRC-32,
/// uncompressed-size, and payload headers via [`Self::add_raw_entry`] without
/// duplicating PKZIP wire serialization.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct StoredZipBuilder {
    entries: Vec<RawEntry>,
}

impl StoredZipBuilder {
    /// Create an empty archive builder.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    /// Create an empty archive builder pre-allocated for `entries` records.
    #[must_use]
    pub fn with_capacity(entries: usize) -> Self {
        Self {
            entries: Vec::with_capacity(entries),
        }
    }

    /// Number of entries queued in this builder.
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` when zero entries have been added.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Validate `name` and `data`, then append a `STORED` (`method = 0`) file
    /// entry with an honest IEEE 802.3 CRC-32 checksum computed over `data`.
    ///
    /// # Errors
    ///
    /// - [`Error::InvalidEntryPath`] if `name` is empty, contains `\0` or `\`,
    ///   starts with `/`, or contains a `.` or `..` segment.
    /// - [`Error::EntryTooLarge`] if `name.len() > usize::from(u16::MAX)`.
    /// - [`Error::Zip64`] if `data.len() >= u32::MAX as usize`.
    pub fn add_file(&mut self, name: &str, data: &[u8]) -> Result<&mut Self, Error> {
        validate_entry_path(name)?;
        let uncompressed_size = checked_non_zip64_u32(data.len())?;
        let crc = crc32_ieee(data);
        Ok(self.add_raw_entry(name.as_bytes(), METHOD_STORED, crc, uncompressed_size, data))
    }

    /// Append a raw archive entry with caller-supplied `name` bytes,
    /// compression `method`, `crc32`, declared `uncompressed_size`, and wire
    /// `payload` bytes (`compressed_size = payload.len()`).
    pub fn add_raw_entry(
        &mut self,
        name: &[u8],
        method: u16,
        crc32: u32,
        uncompressed_size: u32,
        payload: &[u8],
    ) -> &mut Self {
        self.entries.push(RawEntry {
            name: name.to_vec(),
            method,
            crc32,
            uncompressed_size,
            payload: payload.to_vec(),
        });
        self
    }

    /// Serialize all queued entries into a deterministic PKZIP byte buffer
    /// (`PK\x03\x04` local records, `PK\x01\x02` central directory, and
    /// `PK\x05\x06` EOCD; an empty builder emits the 22-byte empty EOCD).
    ///
    /// # Errors
    ///
    /// - [`Error::Zip64`] if the entry count reaches `0xFFFF` (`65,535`) or
    ///   any physical payload length, local-header offset, central-directory
    ///   offset, or central-directory size reaches `0xFFFF_FFFF` (`u32::MAX`).
    /// - [`Error::EntryTooLarge`] if any entry name exceeds `u16::MAX` bytes.
    pub fn finish(&self) -> Result<Vec<u8>, Error> {
        let count = checked_non_zip64_count(self.entries.len())?;

        let mut local_cursor = 0usize;
        let mut cd_bytes = 0usize;
        let mut local_offsets = Vec::with_capacity(self.entries.len());

        for entry in &self.entries {
            let Ok(_name_len) = u16::try_from(entry.name.len()) else {
                return Err(Error::EntryTooLarge {
                    name: String::from_utf8_lossy(&entry.name).into_owned(),
                });
            };
            let _compressed_size = checked_non_zip64_u32(entry.payload.len())?;
            let local_offset = checked_non_zip64_u32(local_cursor)?;
            local_offsets.push(local_offset);

            local_cursor = local_cursor
                .checked_add(LOCAL_FIXED_LEN)
                .and_then(|n| n.checked_add(entry.name.len()))
                .and_then(|n| n.checked_add(entry.payload.len()))
                .ok_or(Error::Zip64)?;
            cd_bytes = cd_bytes
                .checked_add(CD_FIXED_LEN)
                .and_then(|n| n.checked_add(entry.name.len()))
                .ok_or(Error::Zip64)?;
        }

        let cd_offset = checked_non_zip64_u32(local_cursor)?;
        let cd_size = checked_non_zip64_u32(cd_bytes)?;
        let total_cap = local_cursor
            .checked_add(cd_bytes)
            .and_then(|n| n.checked_add(EOCD_FIXED_LEN))
            .ok_or(Error::Zip64)?;

        let mut out = Vec::with_capacity(total_cap);

        for entry in &self.entries {
            let name_len = u16::try_from(entry.name.len()).map_err(|_| Error::EntryTooLarge {
                name: String::from_utf8_lossy(&entry.name).into_owned(),
            })?;
            let compressed_size = checked_non_zip64_u32(entry.payload.len())?;

            out.extend_from_slice(&ZIP_LOCAL_MAGIC);
            push_u16(&mut out, ZIP_VERSION_20); // version needed to extract
            push_u16(&mut out, 0); // general purpose bit flag
            push_u16(&mut out, entry.method);
            push_u16(&mut out, 0); // last mod file time (deterministic 0)
            push_u16(&mut out, 0); // last mod file date (deterministic 0)
            push_u32(&mut out, entry.crc32);
            push_u32(&mut out, compressed_size);
            push_u32(&mut out, entry.uncompressed_size);
            push_u16(&mut out, name_len);
            push_u16(&mut out, 0); // extra field length
            out.extend_from_slice(&entry.name);
            out.extend_from_slice(&entry.payload);
        }

        for (entry, &local_offset) in self.entries.iter().zip(&local_offsets) {
            let name_len = u16::try_from(entry.name.len()).map_err(|_| Error::EntryTooLarge {
                name: String::from_utf8_lossy(&entry.name).into_owned(),
            })?;
            let compressed_size = checked_non_zip64_u32(entry.payload.len())?;

            out.extend_from_slice(&CD_MAGIC);
            push_u16(&mut out, ZIP_VERSION_20); // version made by
            push_u16(&mut out, ZIP_VERSION_20); // version needed to extract
            push_u16(&mut out, 0); // general purpose bit flag
            push_u16(&mut out, entry.method);
            push_u16(&mut out, 0); // last mod file time
            push_u16(&mut out, 0); // last mod file date
            push_u32(&mut out, entry.crc32);
            push_u32(&mut out, compressed_size);
            push_u32(&mut out, entry.uncompressed_size);
            push_u16(&mut out, name_len);
            push_u16(&mut out, 0); // extra field length
            push_u16(&mut out, 0); // file comment length
            push_u16(&mut out, 0); // disk number start
            push_u16(&mut out, 0); // internal file attributes
            push_u32(&mut out, 0); // external file attributes
            push_u32(&mut out, local_offset);
            out.extend_from_slice(&entry.name);
        }

        out.extend_from_slice(&ZIP_EMPTY_EOCD_MAGIC);
        push_u16(&mut out, 0); // number of this disk
        push_u16(&mut out, 0); // disk with start of central directory
        push_u16(&mut out, count); // entries on this disk
        push_u16(&mut out, count); // total entries
        push_u32(&mut out, cd_size);
        push_u32(&mut out, cd_offset);
        push_u16(&mut out, 0); // comment length

        Ok(out)
    }

    /// Consume the builder and return the serialized PKZIP archive bytes.
    ///
    /// # Errors
    ///
    /// Returns the same validation errors as [`Self::finish`].
    pub fn into_bytes(self) -> Result<Vec<u8>, Error> {
        self.finish()
    }
}

#[inline]
fn push_u16(out: &mut Vec<u8>, value: u16) {
    out.extend_from_slice(&value.to_le_bytes());
}

#[inline]
fn push_u32(out: &mut Vec<u8>, value: u32) {
    out.extend_from_slice(&value.to_le_bytes());
}

#[cfg(test)]
mod tests {
    use super::{StoredZipBuilder, checked_non_zip64_count, checked_non_zip64_u32};
    use crate::{EntryData, Error, PayloadKind, ZipArchive, classify_payload, crc32_ieee};

    #[test]
    fn empty_builder_emits_minimal_22_byte_eocd() {
        let empty = StoredZipBuilder::default().finish().expect("finish empty");
        assert_eq!(empty.len(), 22);
        assert_eq!(&empty[..4], b"PK\x05\x06");
        assert_eq!(classify_payload(&empty), PayloadKind::Zip);

        let archive = ZipArchive::open(&empty).expect("open empty EOCD");
        assert!(archive.is_empty());
        assert_eq!(archive.len(), 0);
    }

    #[test]
    fn stored_entries_roundtrip_zero_copy_and_raw_entry_supports_adversarial_headers() {
        let mut builder = StoredZipBuilder::with_capacity(3);
        assert!(builder.is_empty());
        builder
            .add_file("module.json", br#"{"module":{"name":"entry"}}"#)
            .expect("add module.json")
            .add_file("ets/modules.abc", b"PANDA\x00\x00\x00\x11\x22\x33\x44")
            .expect("add modules.abc")
            .add_raw_entry(b"bad_crc.bin", 0, 0xDEAD_BEEF, 4, b"data");
        assert_eq!(builder.len(), 3);

        let bytes = builder.finish().expect("finish");
        assert_eq!(bytes, builder.into_bytes().expect("into_bytes"));

        let archive = ZipArchive::open(&bytes).expect("open archive");
        assert_eq!(archive.len(), 3);
        let EntryData::Borrowed(json) = archive.read("module.json").expect("read module.json")
        else {
            panic!("STORED entry must borrow directly from archive slice");
        };
        assert_eq!(json, br#"{"module":{"name":"entry"}}"#);

        assert_eq!(
            archive.read("bad_crc.bin"),
            Err(Error::CrcMismatch {
                name: "bad_crc.bin".to_string(),
                expected: 0xDEAD_BEEF,
                actual: crc32_ieee(b"data"),
            })
        );
    }

    #[test]
    fn path_and_zip64_boundary_helpers_reject_unsafe_and_sentinel_values() {
        let mut b = StoredZipBuilder::new();
        for bad in [
            "",
            "/abs/entry.abc",
            "../evil.abc",
            "ets/../evil.abc",
            ".",
            "./entry.abc",
            "ets/./entry.abc",
            "ets\\modules.abc",
            "ets/\0nul.abc",
        ] {
            assert!(
                matches!(b.add_file(bad, b"x"), Err(Error::InvalidEntryPath { .. })),
                "expected InvalidEntryPath for {bad:?}"
            );
        }
        assert!(b.is_empty());

        let overlong_name = "a".repeat(usize::from(u16::MAX) + 1);
        assert!(matches!(
            b.add_file(&overlong_name, b"x"),
            Err(Error::EntryTooLarge { .. })
        ));

        assert_eq!(
            checked_non_zip64_count(usize::from(u16::MAX) - 1),
            Ok(0xFFFE)
        );
        assert_eq!(
            checked_non_zip64_count(usize::from(u16::MAX)),
            Err(Error::Zip64)
        );
        if let Ok(max_u32_usize) = usize::try_from(u32::MAX) {
            assert_eq!(checked_non_zip64_u32(max_u32_usize - 1), Ok(u32::MAX - 1));
            assert_eq!(checked_non_zip64_u32(max_u32_usize), Err(Error::Zip64));
        }
    }
}
