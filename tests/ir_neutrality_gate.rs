//! Mechanical Frontend-Neutrality Conformance Gate for `erek-ir` & `erek-opt`
//! (`#107`, `ADR-26`).
//!
//! Scans all Rust source/test files (`*.rs`) and fenced Rust doctest examples
//! (`README.md`) inside `erek-ir/` and `erek-opt/` using an iterative heap
//! workstack (`O(1)` call stack, zero recursion) and verifies that zero
//! string literals reference Panda/ArkCompiler (`.abc`), OpenHarmony/ArkUI, or
//! Hermes/React-Native/Metro container or framework names.

use std::fs;
use std::path::{Path, PathBuf};

/// Substrings forbidden inside any Rust string literal in `erek-ir` and `erek-opt`.
const FORBIDDEN_FRONTEND_MARKERS: &[&str] = &[
    // Panda / es2abc container & annotation names
    "func_main_0",
    "<cctor>",
    "L_GLOBAL;",
    "_GLOBAL",
    "L_ESCallTypeAnnotation",
    "L_ESSlotNumberAnnotation",
    "L_ESlotNumberAnnotation",
    "L_ESConcurrentModuleRequestsAnnotation",
    "L_ESSendableAnnotation",
    "L_ESModuleRecord",
    "_ESModuleRecord",
    "L_ESScopeNamesRecord",
    "_ESScopeNamesRecord",
    "_ModuleRequestPhaseRecord",
    "typeSummaryOffset",
    "moduleRecordIdx",
    "moduleRequestPhaseIdx",
    "jsonFileContent",
    // OpenHarmony / ArkUI framework names
    "@ohos.",
    "@kit.",
    "@hms.",
    "ViewPU",
    "ViewV2",
    "ObservedProperty",
    "SynchedProperty",
    "AppStorage",
    "LocalStorage",
    "UIAbility",
    // Hermes / React Native / Metro runtime names
    "TurboModuleRegistry",
    "NativeModules",
    "DeviceEventEmitter",
    "HermesInternal",
    "HermesBuiltin",
    "requireFast",
];

fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).to_path_buf()
}

/// Iteratively collect all `.rs` files under `dir` in deterministic path order.
fn collect_rs_files_iterative(dir: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(cur) = stack.pop() {
        let Ok(entries) = fs::read_dir(&cur) else {
            continue;
        };
        let mut children: Vec<PathBuf> =
            entries.filter_map(|e| e.ok().map(|de| de.path())).collect();
        children.sort();
        for child in children.into_iter().rev() {
            let Some(name) = child.file_name().and_then(|n| n.to_str()) else {
                continue;
            };
            if name == "target" || name.starts_with('.') {
                continue;
            }
            if child.is_dir() {
                stack.push(child);
            } else if child.extension().and_then(|e| e.to_str()) == Some("rs") {
                out.push(child);
            }
        }
    }
    out
}

/// Extract `(1_based_line, unescaped_raw_slice)` for every Rust string literal
/// (`"..."`, `b"..."`, `c"..."`, `r#"..."#`, `br#"..."#`, `cr#"..."#`) in `src`,
/// skipping `//` line comments, `/* ... */` nested block comments, and `'...'`
/// character literals / lifetimes.
fn extract_rust_string_literals(src: &str) -> Vec<(usize, String)> {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut out = Vec::new();

    while i < len {
        let b = bytes[i];
        if b == b'\n' {
            line += 1;
            i += 1;
            continue;
        }
        // Line comment `// ...`
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'/' {
            i += 2;
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Nested block comment `/* ... */`
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
            let mut depth = 1usize;
            i += 2;
            while i < len && depth > 0 {
                if bytes[i] == b'\n' {
                    line += 1;
                    i += 1;
                } else if bytes[i] == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
                    depth += 1;
                    i += 2;
                } else if bytes[i] == b'*' && i + 1 < len && bytes[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        // Raw string literal: `r"`, `r#"..."#`, `br#"..."#`, `cr#"..."#`
        let raw_prefix_len = if b == b'r' {
            Some(1usize)
        } else if (b == b'b' || b == b'c') && i + 1 < len && bytes[i + 1] == b'r' {
            Some(2usize)
        } else {
            None
        };
        if let Some(plen) = raw_prefix_len {
            let mut k = i + plen;
            let mut hashes = 0usize;
            while k < len && bytes[k] == b'#' {
                hashes += 1;
                k += 1;
            }
            if k < len && bytes[k] == b'"' {
                let start_line = line;
                k += 1;
                let content_start = k;
                let mut content_end = len;
                while k < len {
                    if bytes[k] == b'\n' {
                        line += 1;
                        k += 1;
                        continue;
                    }
                    if bytes[k] == b'"' {
                        let quote_pos = k;
                        k += 1;
                        let mut matched_hashes = 0usize;
                        while matched_hashes < hashes && k < len && bytes[k] == b'#' {
                            matched_hashes += 1;
                            k += 1;
                        }
                        if matched_hashes == hashes {
                            content_end = quote_pos;
                            break;
                        }
                    } else {
                        k += 1;
                    }
                }
                out.push((start_line, src[content_start..content_end].to_owned()));
                i = k;
                continue;
            }
        }
        // Standard string literal `"..."` (also covers `b"..."` and `c"..."` when `i` reaches `"`)
        if b == b'"' {
            let start_line = line;
            i += 1;
            let content_start = i;
            let mut content_end = len;
            while i < len {
                if bytes[i] == b'\n' {
                    line += 1;
                    i += 1;
                } else if bytes[i] == b'\\' {
                    i += 1;
                    if i < len {
                        if bytes[i] == b'\n' {
                            line += 1;
                        }
                        i += 1;
                    }
                } else if bytes[i] == b'"' {
                    content_end = i;
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            out.push((start_line, src[content_start..content_end].to_owned()));
            continue;
        }
        // Character literal `'x'` / `'\''` (avoid mistaking `'"'` for a string start!)
        if b == b'\'' {
            if i + 2 < len && bytes[i + 1] != b'\\' && bytes[i + 2] == b'\'' {
                if bytes[i + 1] == b'\n' {
                    line += 1;
                }
                i += 3;
                continue;
            }
            if i + 3 < len && bytes[i + 1] == b'\\' {
                let mut k = i + 2;
                while k < len && bytes[k] != b'\'' && bytes[k] != b'\n' && (k - i) <= 12 {
                    k += 1;
                }
                if k < len && bytes[k] == b'\'' {
                    i = k + 1;
                    continue;
                }
            }
        }
        i += 1;
    }
    out
}

/// Extract fenced ```rust / ```no_run / ```ignore code blocks from a Markdown file,
/// preserving 1-based file line numbers.
fn extract_markdown_rust_blocks(md: &str) -> Vec<(usize, String)> {
    let mut blocks = Vec::new();
    let mut in_rust = false;
    let mut start_line = 0usize;
    let mut buf = String::new();
    for (idx, line) in md.lines().enumerate() {
        let line_no = idx + 1;
        let trimmed = line.trim_start();
        if let Some(rest) = trimmed.strip_prefix("```") {
            if !in_rust {
                let tag = rest.trim();
                if tag.is_empty()
                    || tag == "rust"
                    || tag.starts_with("rust,")
                    || tag == "no_run"
                    || tag == "ignore"
                {
                    in_rust = true;
                    start_line = line_no + 1;
                    buf.clear();
                }
            } else {
                blocks.push((start_line, std::mem::take(&mut buf)));
                in_rust = false;
            }
            continue;
        }
        if in_rust {
            buf.push_str(line);
            buf.push('\n');
        }
    }
    blocks
}

#[test]
fn erek_ir_and_erek_opt_contain_zero_frontend_or_framework_string_literals() {
    let root = workspace_root();
    let mut violations = Vec::new();
    let mut scanned_rs_files = 0usize;

    for krate in ["erek-ir", "erek-lift-core", "erek-opt"] {
        let krate_dir = root.join(krate);
        let rs_files = collect_rs_files_iterative(&krate_dir);
        assert!(
            !rs_files.is_empty(),
            "expected .rs files under {}",
            krate_dir.display()
        );
        for file in rs_files {
            scanned_rs_files += 1;
            let src = fs::read_to_string(&file)
                .unwrap_or_else(|e| panic!("read {}: {e}", file.display()));
            let rel = file.strip_prefix(&root).unwrap_or(&file);
            for (line_no, lit) in extract_rust_string_literals(&src) {
                for &marker in FORBIDDEN_FRONTEND_MARKERS {
                    if lit.contains(marker) {
                        violations.push(format!(
                            "{}:{line_no}: forbidden frontend/framework marker `{marker}` in string literal {lit:?}",
                            rel.display()
                        ));
                    }
                }
            }
        }

        let readme = krate_dir.join("README.md");
        if readme.is_file() {
            let md = fs::read_to_string(&readme)
                .unwrap_or_else(|e| panic!("read {}: {e}", readme.display()));
            let rel = readme.strip_prefix(&root).unwrap_or(&readme);
            for (base_line, block) in extract_markdown_rust_blocks(&md) {
                for (off_line, lit) in extract_rust_string_literals(&block) {
                    let line_no = base_line + off_line - 1;
                    for &marker in FORBIDDEN_FRONTEND_MARKERS {
                        if lit.contains(marker) {
                            violations.push(format!(
                                "{}:{line_no}: forbidden frontend/framework marker `{marker}` in README code block literal {lit:?}",
                                rel.display()
                            ));
                        }
                    }
                }
            }
        }
    }

    assert!(scanned_rs_files >= 20);
    assert!(
        violations.is_empty(),
        "Frontend/framework string-literal leaks in `erek-ir` / `erek-opt` ({}):\n  {}",
        violations.len(),
        violations.join("\n  ")
    );
}

/// Framework, bundler, and OS-SDK substrings forbidden (zero allowlist!) in any
/// Rust string literal or `.rs` filename inside `erek-analysis/`, `erek-taint/`,
/// and `erek-decompile/` (`#109`, `ADR-26` §3).
const FORBIDDEN_CORE_ENGINE_FRAMEWORK_MARKERS: &[&str] = &[
    // OpenHarmony / HarmonyOS / ArkUI / OHMUrl / OHPM markers
    "@ohos.",
    "@ohos:",
    "@kit.",
    "@kit:",
    "@hms.",
    "@hms:",
    "@arkts.",
    "@arkts:",
    "@system.",
    "@system:",
    "@native:",
    "@arkoala/",
    "@bundle:",
    "@normalized:",
    "@package:",
    ".ohpm",
    "pkg_modules",
    "/src/main/ets/",
    "/src/main/js/",
    "OhmUrl",
    "ohmurl",
    "ViewPU",
    "ViewV2",
    "ObservedProperty",
    "SynchedProperty",
    "AppStorage",
    "LocalStorage",
    "Environment.EnvProp",
    "PersistentStorage",
    "UIAbility",
    "ExtensionAbility",
    "AbilityStage",
    "WebviewController",
    "registerJavaScriptProxy",
    "__ohos_",
    "__erek_ohos_",
    // Hermes / React Native / Metro runtime markers
    "TurboModuleRegistry",
    "NativeModules",
    "DeviceEventEmitter",
    "HermesInternal",
    "HermesBuiltin",
    "requireFast",
];

#[test]
fn core_analysis_taint_and_decompile_contain_zero_framework_markers() {
    let root = workspace_root();
    let mut violations = Vec::new();
    let mut scanned_rs_files = 0usize;

    for krate in ["erek-analysis", "erek-taint", "erek-decompile"] {
        let krate_dir = root.join(krate);
        let rs_files = collect_rs_files_iterative(&krate_dir);
        assert!(
            !rs_files.is_empty(),
            "expected .rs files under {}",
            krate_dir.display()
        );
        for file in rs_files {
            scanned_rs_files += 1;
            let rel = file.strip_prefix(&root).unwrap_or(&file);
            let rel_lower = rel.to_string_lossy().to_ascii_lowercase();
            for banned_path in ["ohos", "ohmurl", "arkui", "ohpm"] {
                if rel_lower.contains(banned_path) {
                    violations.push(format!(
                        "{}: forbidden platform/framework path token `{banned_path}` in core engine crate `{krate}`",
                        rel.display()
                    ));
                }
            }
            let src = fs::read_to_string(&file)
                .unwrap_or_else(|e| panic!("read {}: {e}", file.display()));
            for (line_no, lit) in extract_rust_string_literals(&src) {
                for &marker in FORBIDDEN_CORE_ENGINE_FRAMEWORK_MARKERS {
                    if lit.contains(marker) {
                        violations.push(format!(
                            "{}:{line_no}: forbidden framework/bundler marker `{marker}` in string literal {lit:?}",
                            rel.display()
                        ));
                    }
                }
            }
        }

        let readme = krate_dir.join("README.md");
        if readme.is_file() {
            let md = fs::read_to_string(&readme)
                .unwrap_or_else(|e| panic!("read {}: {e}", readme.display()));
            let rel = readme.strip_prefix(&root).unwrap_or(&readme);
            for (base_line, block) in extract_markdown_rust_blocks(&md) {
                for (off_line, lit) in extract_rust_string_literals(&block) {
                    let line_no = base_line + off_line - 1;
                    for &marker in FORBIDDEN_CORE_ENGINE_FRAMEWORK_MARKERS {
                        if lit.contains(marker) {
                            violations.push(format!(
                                "{}:{line_no}: forbidden framework/bundler marker `{marker}` in README code block literal {lit:?}",
                                rel.display()
                            ));
                        }
                    }
                }
            }
        }
    }

    assert!(scanned_rs_files >= 80);
    assert!(
        violations.is_empty(),
        "Framework/bundler leaks in `erek-analysis` / `erek-taint` / `erek-decompile` ({}):\n  {}",
        violations.len(),
        violations.join("\n  ")
    );
}

#[test]
fn string_literal_scanner_handles_comments_chars_and_raw_strings() {
    let sample = r##"
        // "func_main_0" in a line comment is ignored
        /* nested /* "L_GLOBAL;" */ block comment is ignored */
        let quote_char = '"';
        let ok = "LWidget;";
        let bad_raw = r#"prefix L_ESCallTypeAnnotation; suffix"#;
    "##;
    let lits = extract_rust_string_literals(sample);
    assert_eq!(lits.len(), 2);
    assert_eq!(lits[0].1, "LWidget;");
    assert!(lits[1].1.contains("L_ESCallTypeAnnotation;"));
}
