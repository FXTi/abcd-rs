//! Hybrid React Native for OpenHarmony (`RNOH`) container layout discovery
//! over unpacked [`erek_pkg::PkgModule`] entries (`ADR-26` §3, `#111`).
//!
//! Classifies magic-verified `.abc` (`ets/modules.abc`, `ets/*.abc`) and
//! Hermes `.hbc` (`resources/rawfile/bundle.harmony.js`, `resources/rawfile/*.hbc`)
//! payloads inside `.hap`, `.hsp`, `.app`, and generic ZIP archives without
//! trusting outer file extensions.

use erek_pkg::{BytecodeKind, PkgModule};

/// Error returned by [`erek_pkg`] archive unpacking.
pub type PkgError = erek_pkg::Error;

/// Indexed `.abc` and `.hbc` module layout inside an unpacked RNOH container.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RnohContainerLayout {
    /// Ordered indices into the unpacked [`PkgModule`] slice carrying
    /// [`BytecodeKind::Abc`] payloads (for example `ets/modules.abc`).
    pub abc_indices: Vec<usize>,
    /// Ordered indices into the unpacked [`PkgModule`] slice carrying decodable
    /// [`BytecodeKind::Hbc`] payloads (for example `resources/rawfile/bundle.harmony.js`).
    pub hbc_indices: Vec<usize>,
    /// Ordered indices into the unpacked [`PkgModule`] slice carrying standalone
    /// [`BytecodeKind::HbcDelta`] payloads (excluded from [`Self::is_hybrid_rnoh`]).
    pub hbc_delta_indices: Vec<usize>,
}

impl RnohContainerLayout {
    /// Returns `true` when the container holds at least one `.abc` module and
    /// at least one decodable [`BytecodeKind::Hbc`] bundle (ignoring
    /// [`BytecodeKind::HbcDelta`]).
    #[must_use]
    #[inline]
    pub fn is_hybrid_rnoh(&self) -> bool {
        !self.abc_indices.is_empty() && !self.hbc_indices.is_empty()
    }
}

/// Partition an unpacked [`PkgModule`] slice into deterministic `.abc`,
/// decodable `.hbc`, and `.hbc`-delta index lists by [`BytecodeKind`].
#[must_use]
pub fn discover_rnoh_container(modules: &[PkgModule]) -> RnohContainerLayout {
    let mut abc_indices = Vec::new();
    let mut hbc_indices = Vec::new();
    let mut hbc_delta_indices = Vec::new();
    for (idx, module) in modules.iter().enumerate() {
        match module.kind {
            BytecodeKind::Abc => abc_indices.push(idx),
            BytecodeKind::Hbc => hbc_indices.push(idx),
            BytecodeKind::HbcDelta => hbc_delta_indices.push(idx),
        }
    }
    RnohContainerLayout {
        abc_indices,
        hbc_indices,
        hbc_delta_indices,
    }
}

/// Unpack `bytes` via [`erek_pkg::pkg_modules`] and classify its hybrid RNOH
/// `.abc` / `.hbc` container layout.
///
/// # Errors
///
/// Propagates [`erek_pkg::Error`] if `bytes` is a malformed ZIP/container or
/// violates archive safety limits.
pub fn discover_rnoh_from_hap_bytes(
    bytes: &[u8],
) -> Result<(Vec<PkgModule<'_>>, RnohContainerLayout), PkgError> {
    let modules = erek_pkg::pkg_modules(bytes)?;
    let layout = discover_rnoh_container(&modules);
    Ok((modules, layout))
}
