//! Unified OpenHarmony (`OHMUrl`) + React Native / Metro (`node_modules`)
//! [`SpecifierPolicy`] for hybrid RNOH bundles (`ADR-26` §3, `#111`).

use erek_analysis::module_link::SpecifierPolicy;
use erek_model_ohos::{OHOS_SPECIFIER_POLICY, OhmUrl};
use erek_model_rn::{
    RN_SPECIFIER_POLICY, collapse_rn_package_subpath, extract_rn_package_subpath,
    is_rn_external_sdk, is_rn_package_path, peel_rn_logical_path,
};

/// Strip surrounding `L...;` class-descriptor framing when present.
#[must_use]
pub fn strip_rnoh_descriptor(raw: &str) -> &str {
    OhmUrl::strip_descriptor(raw)
}

/// Return `true` when `raw` names an external OpenHarmony (`@ohos.*`, `@kit.*`,
/// `@hms.*`, `@normalized:Y&...`) or React Native (`native://*`, `turbomodule://*`) SDK.
#[must_use]
pub fn is_rnoh_external_sdk(raw: &str) -> bool {
    let stripped = strip_rnoh_descriptor(raw).trim();
    OhmUrl::is_sdk_specifier(stripped) || is_rn_external_sdk(raw)
}

/// Peel OHM URL (`@bundle:`, `@package:`, `@normalized:`) or Metro (`metro://`, `./`)
/// container prefixes to a logical intra-bundle path.
#[must_use]
pub fn peel_rnoh_logical_path(raw: &str) -> &str {
    let stripped = strip_rnoh_descriptor(raw).trim();
    let ohm_peeled = OhmUrl::peel_import_path(stripped);
    if ohm_peeled != stripped {
        ohm_peeled
    } else {
        peel_rn_logical_path(raw)
    }
}

fn rnoh_normalized_bundle_parts(raw: &str) -> Option<(&str, &str, &str)> {
    (OHOS_SPECIFIER_POLICY.normalized_bundle_parts)(raw)
        .or_else(|| (RN_SPECIFIER_POLICY.normalized_bundle_parts)(raw))
}

fn is_rnoh_package_path(norm: &str) -> bool {
    (OHOS_SPECIFIER_POLICY.is_package_path)(norm) || is_rn_package_path(norm)
}

fn extract_rnoh_package_subpath(norm: &str) -> Option<&str> {
    (OHOS_SPECIFIER_POLICY.extract_package_subpath)(norm)
        .or_else(|| extract_rn_package_subpath(norm))
}

fn collapse_rnoh_package_subpath(subpath: &str) -> Option<String> {
    (OHOS_SPECIFIER_POLICY.collapse_package_subpath)(subpath)
        .or_else(|| collapse_rn_package_subpath(subpath))
}

/// Unified OpenHarmony + React Native / Metro [`SpecifierPolicy`].
pub const RNOH_SPECIFIER_POLICY: SpecifierPolicy = SpecifierPolicy {
    strip_descriptor: strip_rnoh_descriptor,
    is_external_sdk: is_rnoh_external_sdk,
    peel_logical_path: peel_rnoh_logical_path,
    normalized_bundle_parts: rnoh_normalized_bundle_parts,
    is_package_path: is_rnoh_package_path,
    extract_package_subpath: extract_rnoh_package_subpath,
    collapse_package_subpath: collapse_rnoh_package_subpath,
};
