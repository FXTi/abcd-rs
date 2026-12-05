# erek-pkg

Pure-Rust, in-memory unpacker and magic-byte payload sniffer for multi-platform application archives:

- **OpenHarmony & HarmonyOS** (`.hap`, `.hsp`, `.hqf`, `.app`, including RNOH hybrid bundles carrying both `ets/modules.abc` and `resources/rawfile/*.js`/`.hbc`)
- **Android** (`.apk`, `.aab`)
- **iOS** (`.ipa`)
- **Generic ZIP archives** (`.zip`)

## Purpose & Layering Contract

`erek-pkg` sits at the container ingress edge of the `erek` workspace (`ADR-26` §3), turning raw application package bytes (`&[u8]`) into magic-verified `.abc` / `.hbc` payloads and manifest summaries without touching the filesystem or invoking C/C++ code.

- **Zero-C, zero-`serde`, pure-Rust footprint**: runtime dependencies are strictly [`miniz_oxide`](https://crates.io/crates/miniz_oxide) (raw DEFLATE inflation) and [`thiserror`](https://crates.io/crates/thiserror), with `#![forbid(unsafe_code)]`, `#![deny(missing_docs)]`, and `clippy::unwrap_used` denied in library code.
- **Strict upward-free layering**: `erek-pkg` has zero workspace dependencies across both runtime and test targets (`erek-abc-*`, `erek-hbc-*`, `erek-ir`, and all analysis crates are strictly above it).
- **Magic-byte truth (`ADR-26` §3)**: `detect_bytecode_kind`, `classify_payload`, and `pkg_modules` classify ArkCompiler `.abc` (`PANDA\0\0\0`) and Meta Hermes `.hbc` (`0x1F1903C103BC1FC6` / `~MAGIC` delta) strictly from header magic bytes rather than trusting `.bundle`, `.jsbundle`, `.js`, `.hbc`, or `.abc` suffixes, skipping plain UTF-8 JavaScript source bundles cleanly.
- **Unpack-only in-memory boundary**: callers pass `&[u8]` and receive `PkgModule<'_>` (or OpenHarmony-only `AbcModule<'_>`) payloads with `EntryData::Borrowed(&[u8])` for top-level `STORED` entries and `EntryData::Owned(Arc<[u8]>)` for `DEFLATE` or nested `.app` entries, sharing container-level manifests in `O(1)` across multi-module containers.

## Architecture & Module Map

1. **Magic-byte payload sniffer (`src/magic.rs`)**: exposes `PANDA_MAGIC`, `HBC_MAGIC_U64`, `HBC_DELTA_MAGIC_U64`, `ZIP_LOCAL_MAGIC`, `ZIP_EMPTY_EOCD_MAGIC`, `ZIP_SPANNED_MAGIC`, `BytecodeKind` (`Abc`, `Hbc`, `HbcDelta`), `PayloadKind` (`Bytecode`, `Zip`, `Unknown`), `detect_bytecode_kind`, `classify_payload`, `peek_hbc_version`, and `peek_abc_version`.
2. **Central-directory ZIP reader & IEEE CRC-32 (`src/zip.rs`)**: `ZipArchive::open` scans backwards across at most `64 KiB + 22 B` for `PK\x05\x06`, evaluating at most `64` position-consistent candidates, exposes both ordinal (`len`, `is_empty`, `entry_at`) and name (`entry`, `entries`) access, enforces configurable `Limits` (`512 MiB` entry / `2 GiB` total defaults) plus the RFC 1951 `1032×` DEFLATE ratio pre-check before allocation, and verifies IEEE 802.3 CRC-32 (`crc32_ieee`, `Error::CrcMismatch`) on every read.
3. **Deterministic in-memory ZIP writer (`src/writer.rs`)**: `StoredZipBuilder` (`new`, `with_capacity`, `add_file`, `add_raw_entry`, `finish`, `into_bytes`) serializes hermetic, `N20`-deterministic PKZIP archives (`PK\x03\x04` local headers, `PK\x01\x02` central directory, `PK\x05\x06` EOCD, including 22-byte empty EOCDs) with automatic `crc32_ieee` checksums, safe relative path validation (`Error::InvalidEntryPath`), strict non-ZIP64 size/offset/count bounds (`Error::Zip64`, `Error::EntryTooLarge`), and raw header injection for adversarial L1 tests.
4. **Unified multi-platform extractor (`src/pkg.rs`)**: `ContainerKind::from_archive` classifies `HarmonyModule`, `HarmonyApp`, `AndroidApk`, `AndroidAab`, `IosIpa`, and `GenericZip` (prioritizing explicit single-app/module markers ahead of root-level `.app` nesting). `pkg_modules` / `pkg_modules_with_limits` stream-peek the first `12` uncompressed bytes of every file entry via `ZipArchive::peek_entry_prefix` (`Box<InflateState>`, `O(1)` memory, zero extension or directory allowlists) before full inflation, so multi-hundred-MiB media/native assets never trip `Error::EntryTooLarge` while disguised bytecode entries (e.g. `assets/logo.png`) are still extracted, CRC-verified under `Limits`, unpacked across root `.app` → `.hap`/`.hsp` bundles (`MAX_CONTAINER_DEPTH = 2`), and ordered with each container's canonical primary bundle first (`N20`).
5. **OpenHarmony `.abc` container reader & multi-VM partitioning (`src/container.rs`)**: `Container::sniff`, `AbcModule<'_>`, `abc_modules`, and `abc_modules_with_limits` preserve the OpenHarmony-focused `.abc` extraction contract, while `ModulePartition` (`abc_indices`, `hbc_indices`, `hbc_delta_indices`, `is_hybrid_abc_hbc`), `partition_modules`, and `unpack_and_partition` partition multi-VM containers deterministically by `BytecodeKind`.
6. **Zero-`serde`, iterative manifest summary (`src/manifest.rs`)**: `parse_manifest_summary`, `PkgModule::manifest_summary`, and `AbcModule::manifest_summary` parse `ManifestSummary { module_name, module_type, is_stage_model }` using an explicit `Vec<Frame>` state machine (`O(1)` call stack), handling UTF-8 BOMs, RFC 8259 escapes + UTF-16 surrogate pairs, and FA (`module.distro.{moduleName,moduleType}`, `is_stage_model: false`) vs. Stage (`module.{name,type}`, `is_stage_model: true`) precedence.

## Key Invariants

- **Total on arbitrary `&[u8]` (zero panics, zero recursion)**: every offset, length, slice, and JSON token calculation uses checked arithmetic and explicit heap workstacks (`O(1)` call stack, verified on `256 KiB` stacks). Corrupt, CRC-mismatched, encrypted, multi-disk, or ZIP64 archives return `Err(erek_pkg::Error)`; malformed manifests return `None`.
- **Path-traversal immunity by construction**: archive entry names are treated strictly as in-memory lookup keys (`Cow<'a, str>`) and provenance labels, never resolved against host filesystem paths.
- **Zero-copy & `O(1)` shared manifests**: valid UTF-8 central-directory names borrow from the input (`Cow::Borrowed`), top-level `STORED` entries return `EntryData::Borrowed`, and owned `module.json` / `patch.json` payloads are coerced once into `EntryData::Owned(Arc<[u8]>)` and cloned in `O(1)` across sibling modules in a Harmony container.
- **Specifications & workspace standards**: see [`../design/hap-container.md`](../design/hap-container.md), [`../design/standards.md`](../design/standards.md), and [`../design/decisions.md`](../design/decisions.md).

## Quick Start

```rust,no_run
use erek_pkg::{
    Limits, PayloadKind, StoredZipBuilder, classify_payload, crc32_ieee, detect_bytecode_kind,
    pkg_modules_with_limits, unpack_and_partition,
};

fn inspect_input(bytes: &[u8]) -> Result<(), erek_pkg::Error> {
    match classify_payload(bytes) {
        PayloadKind::Bytecode(kind) => {
            println!(
                "standalone {kind:?} ({} bytes, crc={:#010x})",
                bytes.len(),
                crc32_ieee(bytes),
            );
            assert_eq!(detect_bytecode_kind(bytes), Some(kind));
        }
        PayloadKind::Zip => {
            let (modules, partition) = unpack_and_partition(bytes)?;
            println!("hybrid_abc_hbc={}", partition.is_hybrid_abc_hbc());
            for module in &modules {
                println!(
                    "{} ({:?} in {:?}, via {:?}, {:?}, manifest={:?}): {} bytes",
                    module.entry_name,
                    module.kind,
                    module.container_kind,
                    module.container_path,
                    module.compression,
                    module.manifest_summary(),
                    module.data.as_slice().len(),
                );
            }
            let custom = pkg_modules_with_limits(bytes, Limits::DEFAULT)?;
            assert_eq!(custom.len(), modules.len());
        }
        PayloadKind::Unknown => {
            let mut archive = StoredZipBuilder::new();
            archive.add_file("raw.bin", bytes)?;
            let _zipped = archive.finish()?;
        }
    }
    Ok(())
}
```

## Verification

Run the crate unit, synthetic multi-platform container, magic, manifest, and adversarial fuzz-sweep gates (inside the shared 32 GiB `erek.slice` on Linux dev hosts):

```sh
./scripts/test-local.sh crate erek-pkg
./scripts/run-capped.sh cargo test -p erek-pkg
./scripts/run-capped.sh cargo clippy -p erek-pkg --all-targets -- -D warnings
./scripts/run-capped.sh bash -c 'RUSTDOCFLAGS="-D warnings" cargo doc -p erek-pkg --no-deps'
```

To run the 156-package wild `.hap` corpus gate end-to-end (`erek-pkg` unpack + `erek-abc-file` decode + rewrite in root `tests/hap-file`):

```sh
./scripts/run-capped.sh cargo test -p erek-workspace --test hap-file --release -- --ignored --nocapture
./scripts/test-local.sh corpus
```
