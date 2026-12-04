//! Mechanical Zero-C++ Default Workspace Conformance Gate (`#108`, `ADR-25`).
//!
//! Pins the Stage 1A workspace invariants:
//! 1. Root Cargo workspace excludes `oracles/abc-cpp` and contains zero `*-sys`
//!    member packages.
//! 2. `cargo tree -e normal --workspace --no-default-features` and
//!    `cargo tree -e normal,dev,build --workspace --no-default-features` contain
//!    zero `cc` C/C++ compiler crates, zero `erek-*-sys` bridges, and zero
//!    `libmimalloc-sys` C allocator crates across all OS platforms.
//! 3. Foundation crates (`erek`, `erek-pkg`, `erek-abc-isa`, `erek-abc-file`)
//!    enforce `#![forbid(unsafe_code)]`.
//! 4. Zero Ruby `.erb` codegen templates exist outside the read-only upstream
//!    `vendor/arkcompiler_runtime_core/` snapshot.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).to_path_buf()
}

fn cargo_bin() -> String {
    std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_owned())
}

#[test]
fn root_workspace_excludes_cpp_oracles_and_has_zero_cc_or_ffi_crates_without_default_features() {
    let root = workspace_root();
    let root_toml = fs::read_to_string(root.join("Cargo.toml")).expect("read root Cargo.toml");
    assert!(
        root_toml.contains("\"oracles/abc-cpp\""),
        "root Cargo.toml must exclude \"oracles/abc-cpp\""
    );

    let meta_out = Command::new(cargo_bin())
        .current_dir(&root)
        .args(["metadata", "--no-deps", "--format-version", "1"])
        .output()
        .expect("run cargo metadata --no-deps");
    assert!(
        meta_out.status.success(),
        "cargo metadata failed:\n{}",
        String::from_utf8_lossy(&meta_out.stderr)
    );
    let meta: serde_json::Value =
        serde_json::from_slice(&meta_out.stdout).expect("parse cargo metadata JSON");
    let packages = meta["packages"]
        .as_array()
        .expect("metadata.packages array");
    for pkg in packages {
        let name = pkg["name"].as_str().expect("package name");
        assert!(
            !name.ends_with("-sys"),
            "root workspace must not contain C/C++ FFI member crate `{name}`"
        );
    }

    for args in [
        &[
            "tree",
            "-e",
            "normal",
            "--workspace",
            "--no-default-features",
            "--target",
            "all",
            "--locked",
            "--prefix",
            "none",
        ][..],
        &[
            "tree",
            "-e",
            "normal,dev,build",
            "--workspace",
            "--no-default-features",
            "--target",
            "all",
            "--locked",
            "--prefix",
            "none",
        ][..],
    ] {
        let tree_out = Command::new(cargo_bin())
            .current_dir(&root)
            .args(args)
            .output()
            .expect("run cargo tree");
        assert!(
            tree_out.status.success(),
            "cargo {:?} failed:\n{}",
            args,
            String::from_utf8_lossy(&tree_out.stderr)
        );
        let stdout = String::from_utf8(tree_out.stdout).expect("utf-8 cargo tree output");
        for line in stdout.lines() {
            let crate_name = line.split_whitespace().next().unwrap_or("");
            let is_forbidden = crate_name == "cc"
                || crate_name == "cmake"
                || crate_name == "bindgen"
                || crate_name == "erek-abc-isa-sys"
                || crate_name == "erek-abc-file-sys"
                || crate_name == "libmimalloc-sys"
                || (crate_name.starts_with("erek-") && crate_name.ends_with("-sys"));
            assert!(
                !is_forbidden,
                "forbidden C/C++ build/FFI crate `{crate_name}` found in `cargo {}`:\n{line}",
                args.join(" ")
            );
        }
    }
}

#[test]
fn pure_rust_foundation_crates_forbid_unsafe_and_have_zero_erb_templates() {
    let root = workspace_root();
    for krate in [
        "erek",
        "erek-pkg",
        "erek-abc-isa",
        "erek-abc-file",
        "erek-hbc-isa",
        "erek-hbc-file",
        "erek-lift-core",
        "erek-hbc-lift",
        "erek-hbc-lower",
        "erek-model-ohos",
        "erek-model-rn",
        "erek-model-rnoh",
    ] {
        let lib_rs = fs::read_to_string(root.join(krate).join("src/lib.rs"))
            .unwrap_or_else(|e| panic!("read {krate}/src/lib.rs: {e}"));
        assert!(
            lib_rs.contains("#![forbid(unsafe_code)]"),
            "{krate}/src/lib.rs must declare `#![forbid(unsafe_code)]`"
        );
    }

    for stale_dir in [
        root.join("erek-abc-isa/templates"),
        root.join("oracles/abc-cpp/erek-abc-isa-sys/templates"),
    ] {
        assert!(
            !stale_dir.exists(),
            "obsolete Ruby .erb template dir must not exist: {}",
            stale_dir.display()
        );
    }
}
