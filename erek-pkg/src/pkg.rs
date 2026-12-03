//! Unified multi-platform application archive unpacking (`PkgModule`,
//! `ContainerKind`, `pkg_modules`, `pkg_modules_with_limits`).
//!
//! Supports OpenHarmony (`.hap`, `.hsp`, `.hqf`, `.app`, including RNOH hybrid
//! packages carrying both `ets/modules.abc` and `resources/rawfile/*.js`/`.hbc`),
//! Android (`.apk`, `.aab`), iOS (`.ipa`), and generic ZIP archives.
//!
//! Discovery is strictly magic-byte driven (`ADR-26` §3): every file entry with
//! `uncompressed_size >= 8` has its leading `12` uncompressed bytes peeked via
//! [`ZipArchive::peek_entry_prefix`] (`O(1)` memory, zero extension or directory
//! allowlists) before calling `read_checked`, so multi-hundred-MiB media/native
//! assets never trigger [`Error::EntryTooLarge`] and disguised bytecode entries
//! (such as `assets/logo.png` or `bundle.dat`) are still extracted and
//! CRC-verified under [`Limits`].

use crate::Error;
use crate::container::{
    CONFIG_JSON, MODULE_ABC, MODULE_JSON, PATCH_JSON, coerce, has_ascii_ext_ignore_case,
    is_nested_module_name, read_checked, read_optional_checked,
};
use crate::magic::{BytecodeKind, detect_bytecode_kind};
use crate::manifest::{ManifestSummary, parse_manifest_summary};
use crate::zip::{Compression, EntryData, EntryMeta, Limits, ZipArchive};

/// Canonical primary React Native bundle path inside an Android `.apk`.
const ANDROID_APK_MAIN_BUNDLE: &str = "assets/index.android.bundle";

/// Canonical primary React Native bundle path inside an Android `.aab`.
const ANDROID_AAB_BASE_BUNDLE: &str = "base/assets/index.android.bundle";

/// Minimum uncompressed byte size required to hold an 8-byte `.abc` or `.hbc`
/// magic header.
const MIN_BYTECODE_MAGIC_LEN: u64 = 8;

/// Uncompressed prefix byte count inspected before full inflation (`8`-byte
/// magic + `4`-byte version/checksum).
const MAGIC_PEEK_BYTES: usize = 12;

/// Application container ecosystem classified from central-directory structure.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ContainerKind {
    /// OpenHarmony / HarmonyOS module package (`.hap`, `.hsp`, `.hqf`):
    /// carries `module.json`, `config.json`, `patch.json`, or `ets/**` entries.
    HarmonyModule,
    /// OpenHarmony / HarmonyOS App Pack bundle (`.app`): carries `pack.info` or
    /// root-level nested `*.hap` / `*.hsp` module archives without single-app
    /// markers.
    HarmonyApp,
    /// Android application package (`.apk`): carries root
    /// `AndroidManifest.xml` or `classes*.dex`.
    AndroidApk,
    /// Android App Bundle (`.aab`): carries `BundleConfig.pb` or
    /// `<module>/manifest/AndroidManifest.xml`.
    AndroidAab,
    /// iOS application archive (`.ipa`): carries `Payload/*.app/**` entries.
    IosIpa,
    /// Any other ZIP archive containing magic-verified `.abc` or `.hbc`
    /// entries.
    GenericZip,
}

impl ContainerKind {
    /// Classify an already-open [`ZipArchive`] from its central-directory entry
    /// names without inspecting outer file extensions.
    ///
    /// Explicit single-app/module markers (`HarmonyModule`, `AndroidAab`,
    /// `AndroidApk`, `IosIpa`) take precedence over `HarmonyApp` (`pack.info`
    /// or root-level `*.hap` / `*.hsp`) so embedded or decoy `.hap` / `.hsp`
    /// files inside an `.apk`, `.aab`, `.ipa`, or `.hap` never hijack container
    /// classification.
    #[must_use]
    pub fn from_archive(archive: &ZipArchive<'_>) -> Self {
        let mut has_harmony_module = false;
        let mut has_aab = false;
        let mut has_apk = false;
        let mut has_ipa = false;
        let mut has_pack_info = false;
        let mut has_root_nested_harmony = false;

        for entry in archive.entries() {
            let name = entry.name.as_ref();
            if name == MODULE_JSON
                || name == CONFIG_JSON
                || name == PATCH_JSON
                || name.starts_with("ets/")
            {
                has_harmony_module = true;
            }
            if name == "BundleConfig.pb" || is_aab_manifest_path(name) {
                has_aab = true;
            }
            if name == "AndroidManifest.xml" || is_root_classes_dex(name) {
                has_apk = true;
            }
            if is_ipa_payload_app_path(name) {
                has_ipa = true;
            }
            if name == "pack.info" {
                has_pack_info = true;
            }
            if is_root_nested_module_name(name) {
                has_root_nested_harmony = true;
            }
        }

        if has_harmony_module {
            Self::HarmonyModule
        } else if has_aab {
            Self::AndroidAab
        } else if has_apk {
            Self::AndroidApk
        } else if has_ipa {
            Self::IosIpa
        } else if has_pack_info || has_root_nested_harmony {
            Self::HarmonyApp
        } else {
            Self::GenericZip
        }
    }
}

/// One magic-verified bytecode payload (`.abc` or `.hbc`) unpacked from an
/// application archive, paired with container provenance.
#[derive(Clone, Debug)]
pub struct PkgModule<'a> {
    /// Magic-verified bytecode format (`Abc`, `Hbc`, or `HbcDelta`).
    pub kind: BytecodeKind,
    /// Application archive ecosystem the payload was unpacked from.
    pub container_kind: ContainerKind,
    /// Uncompressed bytecode payload (`Borrowed` zero-copy slice for top-level
    /// `STORED` entries, `Owned(Arc<[u8]>)` for `DEFLATE` or nested `.app`
    /// entries).
    pub data: EntryData<'a>,
    /// Archive entry name inside the immediate container (for example
    /// `ets/modules.abc`, `resources/rawfile/bundle.harmony.js`,
    /// `assets/index.android.bundle`, or `Payload/DemoApp.app/main.jsbundle`).
    pub entry_name: String,
    /// How the payload was stored in its immediate archive (`Stored` with
    /// alignment-hint `data_offset`, or `Deflated`).
    pub compression: Compression,
    /// Raw OpenHarmony `module.json` (Stage) or `config.json` (FA) bytes when
    /// present in a Harmony module container, shared in `O(1)` across sibling
    /// payloads.
    pub module_json: Option<EntryData<'a>>,
    /// Raw OpenHarmony `patch.json` bytes when present in a `.hqf` container.
    pub patch_json: Option<EntryData<'a>>,
    /// Provenance chain of nested `.hap` / `.hsp` archives inside an `.app`
    /// bundle, from outermost to innermost (empty for flat archives).
    pub container_path: Vec<String>,
}

impl PkgModule<'_> {
    /// Parse [`ManifestSummary`] from this module's `module_json` payload
    /// (`module.json` or `config.json`), returning `None` when absent or
    /// malformed.
    #[must_use]
    pub fn manifest_summary(&self) -> Option<ManifestSummary> {
        let raw = self.module_json.as_ref()?;
        parse_manifest_summary(raw.as_slice())
    }

    /// Lift into an `'static` module by owning all buffers in `O(1)` when
    /// already `Arc`-backed (used for nested `.hap` / `.hsp` containers).
    fn into_static_pkg(self) -> PkgModule<'static> {
        PkgModule {
            kind: self.kind,
            container_kind: self.container_kind,
            data: EntryData::into_static(self.data),
            entry_name: self.entry_name,
            compression: self.compression,
            module_json: self.module_json.map(EntryData::into_static),
            patch_json: self.patch_json.map(EntryData::into_static),
            container_path: self.container_path,
        }
    }
}

/// Root-level nested module entry (`entry.hap`, `shared.hsp`) inside an `.app`
/// archive; subdirectory paths such as `assets/decoy.hsp` or `sub/feature.hsp`
/// are excluded.
fn is_root_nested_module_name(name: &str) -> bool {
    !name.contains('/') && is_nested_module_name(name)
}

fn is_aab_manifest_path(name: &str) -> bool {
    let Some(module_seg) = name.strip_suffix("/manifest/AndroidManifest.xml") else {
        return false;
    };
    !module_seg.is_empty() && !module_seg.contains('/')
}

fn is_root_classes_dex(name: &str) -> bool {
    let Some(mid) = name
        .strip_prefix("classes")
        .and_then(|s| s.strip_suffix(".dex"))
    else {
        return false;
    };
    mid.is_empty() || mid.bytes().all(|b| b.is_ascii_digit())
}

fn is_ipa_payload_app_path(name: &str) -> bool {
    let Some(rest) = name.strip_prefix("Payload/") else {
        return false;
    };
    let app_seg = rest.split('/').next().unwrap_or("");
    app_seg.len() > 4 && has_ascii_ext_ignore_case(app_seg, b".app")
}

fn is_ios_main_jsbundle(name: &str) -> bool {
    let Some(rest) = name.strip_prefix("Payload/") else {
        return false;
    };
    let Some(app_seg) = rest.strip_suffix("/main.jsbundle") else {
        return false;
    };
    !app_seg.contains('/') && app_seg.len() > 4 && has_ascii_ext_ignore_case(app_seg, b".app")
}

fn is_peek_candidate(meta: &EntryMeta<'_>, layout_kind: ContainerKind) -> bool {
    let name = meta.name.as_ref();
    if meta.uncompressed_size < MIN_BYTECODE_MAGIC_LEN || name.is_empty() || name.ends_with('/') {
        return false;
    }
    if matches!(name, MODULE_JSON | CONFIG_JSON | PATCH_JSON | "pack.info") {
        return false;
    }
    // Root-level `*.hap` / `*.hsp` inside a `HarmonyApp` are unpacked as nested
    // module archives in the dedicated depth-2 pass below.
    if layout_kind == ContainerKind::HarmonyApp && is_root_nested_module_name(name) {
        return false;
    }
    true
}

fn is_primary_entry(name: &str, layout_kind: ContainerKind) -> bool {
    match layout_kind {
        ContainerKind::HarmonyModule | ContainerKind::HarmonyApp => name == MODULE_ABC,
        ContainerKind::AndroidApk => name == ANDROID_APK_MAIN_BUNDLE,
        ContainerKind::AndroidAab => name == ANDROID_AAB_BASE_BUNDLE,
        ContainerKind::IosIpa => is_ios_main_jsbundle(name),
        ContainerKind::GenericZip => false,
    }
}

fn extract_flat_pkg_modules<'a>(
    archive: &ZipArchive<'a>,
    reported_kind: ContainerKind,
    layout_kind: ContainerKind,
    container_path: Vec<String>,
    force_owned: bool,
    limits: Limits,
    remaining_total: &mut u64,
) -> Result<Vec<PkgModule<'a>>, Error> {
    let mut candidates: Vec<&EntryMeta<'a>> = archive
        .entries()
        .filter(|e| is_peek_candidate(e, layout_kind))
        .collect();
    if candidates.is_empty() {
        return Ok(Vec::new());
    }
    // Stable sort (`N20`): primary bundle first, all other entries in
    // central-directory order.
    candidates.sort_by_key(|e| usize::from(!is_primary_entry(&e.name, layout_kind)));

    let attach_harmony_manifests = matches!(
        layout_kind,
        ContainerKind::HarmonyModule | ContainerKind::HarmonyApp
    );
    let mut cached_manifests: Option<(Option<EntryData<'a>>, Option<EntryData<'a>>)> = None;
    let mut out = Vec::new();

    for meta in candidates {
        let prefix = archive.peek_entry_prefix(meta, MAGIC_PEEK_BYTES)?;
        let Some(kind) = detect_bytecode_kind(&prefix) else {
            continue;
        };
        let data = read_checked(archive, meta, limits, remaining_total)?;
        let compression = archive.entry_compression(meta)?;
        let (module_json, patch_json) = if attach_harmony_manifests {
            if let Some(pair) = &cached_manifests {
                pair.clone()
            } else {
                let m_json =
                    match read_optional_checked(archive, MODULE_JSON, limits, remaining_total)? {
                        Some(json) => Some(json),
                        None => {
                            read_optional_checked(archive, CONFIG_JSON, limits, remaining_total)?
                        }
                    }
                    .map(|d| coerce(d, force_owned));
                let p_json = read_optional_checked(archive, PATCH_JSON, limits, remaining_total)?
                    .map(|d| coerce(d, force_owned));
                cached_manifests = Some((m_json.clone(), p_json.clone()));
                (m_json, p_json)
            }
        } else {
            (None, None)
        };

        out.push(PkgModule {
            kind,
            container_kind: reported_kind,
            data: coerce(data, force_owned),
            entry_name: meta.name.as_ref().to_owned(),
            compression,
            module_json,
            patch_json,
            container_path: container_path.clone(),
        });
    }

    Ok(out)
}

/// Extract every magic-verified `.abc` and `.hbc` bytecode payload from an
/// in-memory application archive (`.hap`, `.hsp`, `.hqf`, `.app`, `.apk`,
/// `.aab`, `.ipa`, or `.zip`) under [`Limits::DEFAULT`].
///
/// Entries are discovered strictly by 12-byte magic-prefix peeking
/// ([`detect_bytecode_kind`]), never by filename suffix: plain UTF-8 JavaScript
/// source bundles and non-bytecode media/native assets are skipped without full
/// inflation, and [`Error::NoBytecodeEntry`] is returned when the archive
/// yields zero magic-verified bytecode payloads.
pub fn pkg_modules(bytes: &[u8]) -> Result<Vec<PkgModule<'_>>, Error> {
    pkg_modules_with_limits(bytes, Limits::DEFAULT)
}

/// Extract every magic-verified `.abc` and `.hbc` bytecode payload from an
/// in-memory application archive under custom resource [`Limits`].
///
/// Peeks the first 12 uncompressed bytes of each candidate entry before full
/// inflation, then enforces `limits.max_entry_bytes` and cumulative
/// `limits.max_total_bytes` + IEEE 802.3 CRC-32 checks on every magic-verified
/// bytecode payload, Harmony manifest, and root-level nested `.hap` / `.hsp`
/// inside `.app` bundles (`MAX_CONTAINER_DEPTH = 2`, zero recursion, `N20`
/// deterministic ordering).
pub fn pkg_modules_with_limits(bytes: &[u8], limits: Limits) -> Result<Vec<PkgModule<'_>>, Error> {
    let outer = ZipArchive::open(bytes)?;
    let outer_kind = ContainerKind::from_archive(&outer);
    let mut remaining_total = limits.max_total_bytes;
    let mut out = Vec::new();

    match outer_kind {
        ContainerKind::HarmonyApp => {
            // 1. Extract any direct top-level magic-verified bytecode entries
            //    present alongside nested `.hap` / `.hsp` archives.
            out.extend(extract_flat_pkg_modules(
                &outer,
                ContainerKind::HarmonyApp,
                ContainerKind::HarmonyApp,
                Vec::new(),
                false,
                limits,
                &mut remaining_total,
            )?);

            // 2. Unpack root-level nested `*.hap` / `*.hsp` modules directly at
            //    depth 2 (`MAX_CONTAINER_DEPTH = 2`, zero recursion).
            for meta in outer
                .entries()
                .filter(|e| is_root_nested_module_name(&e.name))
            {
                let nested_bytes = read_checked(&outer, meta, limits, &mut remaining_total)?;
                let inner_archive = ZipArchive::open(nested_bytes.as_slice())?;
                for m in extract_flat_pkg_modules(
                    &inner_archive,
                    ContainerKind::HarmonyApp,
                    ContainerKind::HarmonyModule,
                    vec![meta.name.as_ref().to_owned()],
                    true,
                    limits,
                    &mut remaining_total,
                )? {
                    out.push(m.into_static_pkg());
                }
            }
        }
        flat_kind => {
            out.extend(extract_flat_pkg_modules(
                &outer,
                flat_kind,
                flat_kind,
                Vec::new(),
                false,
                limits,
                &mut remaining_total,
            )?);
        }
    }

    if out.is_empty() {
        return Err(Error::NoBytecodeEntry);
    }
    Ok(out)
}
