//! React Native & Metro module-specifier framing and package-subpath policy
//! (`ADR-26` §3, `#110`).
//!
//! Supplies [`RN_SPECIFIER_POLICY`] for [`erek_analysis::module_link::ModuleLinkTable`]
//! across Metro CommonJS/ESM bundles, Node/`node_modules`, pnpm virtual stores
//! (`node_modules/.pnpm/<pkg>@<ver>/node_modules/<subpath>`), and Yarn PnP
//! (`.yarn/`) paths.

use erek_analysis::module_link::SpecifierPolicy;

/// Strip surrounding `L...;` class-descriptor framing when present.
#[must_use]
pub fn strip_rn_descriptor(raw: &str) -> &str {
    raw.strip_prefix('L')
        .and_then(|s| s.strip_suffix(';'))
        .unwrap_or(raw)
}

/// Return `true` only for synthetic external/native React Native URI schemes
/// (`native://*`, `turbomodule://*`, `rn-native://*`).
///
/// Intra-bundle file and `node_modules/` paths (including bundled
/// `node_modules/react-native/...` records) MUST return `false` so
/// [`erek_analysis::module_link::ModuleLinkTable`] indexes their class/module
/// descriptors rather than skipping them as external host records. Unbundled
/// bare `"react-native"` ESM imports naturally land in `external_imports` when
/// absent from the bundle and link cleanly when present.
#[must_use]
pub fn is_rn_external_sdk(raw: &str) -> bool {
    let stripped = strip_rn_descriptor(raw).trim();
    stripped.starts_with("native://")
        || stripped.starts_with("turbomodule://")
        || stripped.starts_with("rn-native://")
}

/// Peel leading `./`, `/`, or `metro://` bundle framing to a logical intra-bundle path.
#[must_use]
pub fn peel_rn_logical_path(raw: &str) -> &str {
    let mut s = strip_rn_descriptor(raw).trim();
    if let Some(rest) = s.strip_prefix("metro://") {
        s = rest;
    }
    while let Some(rest) = s.strip_prefix("./") {
        s = rest;
    }
    while let Some(rest) = s.strip_prefix('/') {
        s = rest;
    }
    s
}

fn rn_normalized_bundle_parts(_raw: &str) -> Option<(&str, &str, &str)> {
    None
}

/// Return `true` when `norm` resides inside `node_modules/` or Yarn `.yarn/` caches.
#[must_use]
pub fn is_rn_package_path(norm: &str) -> bool {
    norm.starts_with("node_modules/")
        || norm.contains("/node_modules/")
        || norm.starts_with(".yarn/")
        || norm.contains("/.yarn/")
}

/// Extract `<pkg>/<subpath>` (or `@scope/<pkg>/<subpath>`) from a normalized
/// `node_modules/` or pnpm virtual-store path.
///
/// Uses `rsplit_once("/node_modules/")` first so nested pnpm paths such as
/// `node_modules/.pnpm/@react-native-async-storage+async-storage@1.23.1/node_modules/@react-native-async-storage/async-storage/lib/module/index.js`
/// resolve to `@react-native-async-storage/async-storage/lib/module/index.js`.
#[must_use]
pub fn extract_rn_package_subpath(norm: &str) -> Option<&str> {
    if let Some((_, tail)) = norm.rsplit_once("/node_modules/")
        && !tail.is_empty()
        && !tail.starts_with(".pnpm/")
    {
        return Some(tail);
    }
    if let Some(tail) = norm.strip_prefix("node_modules/")
        && !tail.is_empty()
        && !tail.starts_with(".pnpm/")
    {
        return Some(tail);
    }
    None
}

/// Collapse intra-package build/source root prefixes (`lib/module/`, `lib/commonjs/`,
/// `lib/`, `dist/`, `build/`, `src/`) inside `<pkg>/<prefix>/<tail>` so bare package
/// imports match compiled package entry points in [`erek_analysis::module_link::ModuleLinkTable`].
#[must_use]
pub fn collapse_rn_package_subpath(subpath: &str) -> Option<String> {
    let (pkg_name, rest) = split_npm_package_name(subpath)?;
    const ROOTS: &[&str] = &[
        "lib/module/",
        "lib/commonjs/",
        "lib/typescript/",
        "dist/cjs/",
        "dist/esm/",
        "dist/",
        "lib/",
        "build/",
        "src/",
    ];
    for root in ROOTS {
        if let Some(tail) = rest.strip_prefix(root)
            && !tail.is_empty()
        {
            return Some(format!("{pkg_name}/{tail}"));
        }
    }
    None
}

/// Split `@scope/pkg/rest` or `pkg/rest` into `(pkg_name, rest)`.
#[must_use]
pub(crate) fn split_npm_package_name(subpath: &str) -> Option<(&str, &str)> {
    if subpath.starts_with('@') {
        let (scope, after_scope) = subpath.split_once('/')?;
        if scope.len() <= 1 {
            return None;
        }
        let (name, rest) = after_scope.split_once('/')?;
        if name.is_empty() || rest.is_empty() {
            return None;
        }
        let pkg_len = scope.len() + 1 + name.len();
        Some((&subpath[..pkg_len], rest))
    } else {
        let (name, rest) = subpath.split_once('/')?;
        if name.is_empty() || rest.is_empty() {
            return None;
        }
        Some((name, rest))
    }
}

/// Pluggable React Native / Metro [`SpecifierPolicy`] for [`erek_analysis::module_link::ModuleLinkTable`].
pub const RN_SPECIFIER_POLICY: SpecifierPolicy = SpecifierPolicy {
    strip_descriptor: strip_rn_descriptor,
    is_external_sdk: is_rn_external_sdk,
    peel_logical_path: peel_rn_logical_path,
    normalized_bundle_parts: rn_normalized_bundle_parts,
    is_package_path: is_rn_package_path,
    extract_package_subpath: extract_rn_package_subpath,
    collapse_package_subpath: collapse_rn_package_subpath,
};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn external_sdk_policy_preserves_bundled_rn_paths() {
        assert!(!is_rn_external_sdk(
            "Lnode_modules/react-native/Libraries/Linking/Linking.js;"
        ));
        assert!(!is_rn_external_sdk("react-native"));
        assert!(!is_rn_external_sdk("src/screens/HomeScreen.tsx"));
        assert!(is_rn_external_sdk("native://TurboModule/Clipboard"));
        assert!(is_rn_external_sdk("turbomodule://NativeClipboard"));
        assert!(is_rn_external_sdk("rn-native://IntentAndroid"));
    }

    #[test]
    fn package_path_and_pnpm_extraction() {
        let pnpm = "node_modules/.pnpm/@react-native-async-storage+async-storage@1.23.1/node_modules/@react-native-async-storage/async-storage/lib/module/index.js";
        assert!(is_rn_package_path(pnpm));
        assert!(is_rn_package_path(
            ".yarn/cache/react-native-webview-npm-13.0.zip/node_modules/react-native-webview/index.js"
        ));
        assert!(!is_rn_package_path("src/App.tsx"));

        let sub = extract_rn_package_subpath(pnpm);
        assert_eq!(
            sub,
            Some("@react-native-async-storage/async-storage/lib/module/index.js")
        );
        assert_eq!(
            sub.and_then(collapse_rn_package_subpath).as_deref(),
            Some("@react-native-async-storage/async-storage/index.js")
        );

        let unscoped = "apps/mobile/node_modules/react-native-webview/lib/commonjs/WebView.js";
        let sub2 = extract_rn_package_subpath(unscoped);
        assert_eq!(sub2, Some("react-native-webview/lib/commonjs/WebView.js"));
        assert_eq!(
            sub2.and_then(collapse_rn_package_subpath).as_deref(),
            Some("react-native-webview/WebView.js")
        );
    }
}
