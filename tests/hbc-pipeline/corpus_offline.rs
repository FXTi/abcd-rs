//! Offline L2 corpus gate (`hbc_corpus_offline_gate`) over `exports/hbc-corpus/`.
//!
//! Sweeps all `7,706` compiled `.hbc` fixtures (`v84`, `v89`, `v96`, `v98`, `v99`) and the `3`
//! React Native Metro `.apk`/`.ipa` containers through `HbcFile::decode` → `disassemble_hbc` →
//! `lift_hbc` → `verify_module` → `decompile_module` (determinism check) →
//! `erek_opt::optimize_module` → `verify_module`, asserting zero panics and zero verification errors.

use std::fs;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::Path;

use erek_decompile::{EmitOptions, SplitPathPolicy, decompile_module, decompile_module_split};
use erek_hbc_file::{HbcFile, disassemble_hbc, validate_footer_hash};
use erek_hbc_lift::{LiftOptions, lift_hbc, lift_hbc_with_options};
use erek_ir::{modules_structurally_eq, verify_module};
use erek_model_rn::{
    is_rn_external_sdk, peel_rn_logical_path, recover_metro_modules, strip_rn_descriptor,
};
use erek_opt::optimize_module;
use erek_pkg::{BytecodeKind, ContainerKind, pkg_modules};
use rayon::prelude::*;
use serde::Deserialize;

use crate::{hbc_corpus_root, require_fixtures_strict};

#[derive(Deserialize)]
struct CorpusRow {
    hbc: String,
    bytecode_version: u32,
}

#[derive(Deserialize)]
struct ContainerManifest {
    containers: Vec<ContainerRow>,
}

#[derive(Deserialize)]
struct ContainerRow {
    container: String,
    kind: String,
    bytecode_version: u32,
}

fn load_corpus_rows(root: &Path) -> Vec<CorpusRow> {
    let content = fs::read_to_string(root.join("index.jsonl")).expect("read hbc index.jsonl");
    content
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str::<CorpusRow>(l).expect("parse CorpusRow"))
        .collect()
}

fn no_extra_keys(_record_name: &str, _out: &mut Vec<String>) {}

fn rn_lookup_keys(raw_spec: &str) -> Option<Vec<String>> {
    if is_rn_external_sdk(raw_spec) {
        return None;
    }
    let peeled = peel_rn_logical_path(raw_spec);
    if peeled.is_empty() {
        return None;
    }
    let stripped = erek_decompile::sugar::strip_known_ext(peeled);
    let mut out = vec![peeled.to_owned()];
    if stripped != peeled {
        out.push(stripped.to_owned());
    }
    out.push(format!("{stripped}/index"));
    Some(out)
}

const OFFLINE_RN_SPLIT_POLICY: SplitPathPolicy = SplitPathPolicy {
    strip_descriptor: strip_rn_descriptor,
    is_external_sdk: is_rn_external_sdk,
    peel_logical_path: peel_rn_logical_path,
    extra_record_keys: no_extra_keys,
    internal_bundle_lookup_keys: rn_lookup_keys,
};

#[test]
#[ignore = "requires hydrated exports/hbc-corpus (./scripts/fetch-corpus.sh hbc)"]
fn hbc_corpus_offline_gate() {
    let root = hbc_corpus_root();
    if !root.join("index.jsonl").is_file() {
        assert!(
            !require_fixtures_strict(),
            "missing {} while EREK_REQUIRE_FIXTURES=1",
            root.display()
        );
        eprintln!(
            "skipping hbc_corpus_offline_gate: {} absent",
            root.display()
        );
        return;
    }

    let rows = load_corpus_rows(&root);
    assert!(
        rows.len() >= 7700,
        "expected >= 7,700 .hbc fixtures in {}, found {}",
        root.display(),
        rows.len()
    );
    for expected_ver in [84u32, 89, 96, 98, 99] {
        assert!(
            rows.iter().any(|r| r.bytecode_version == expected_ver),
            "missing bytecode_version {expected_ver} in {}",
            root.display()
        );
    }
    let v1_count = rows.iter().filter(|r| r.bytecode_version >= 98).count();
    assert!(
        v1_count >= 3690,
        "expected >= 3,690 Hermes V1 (v98/v99) fixtures, found {v1_count}"
    );

    let check_determinism = std::env::var_os("CARGO_LLVM_COV").is_none()
        && std::env::var_os("EREK_SKIP_DOUBLE_DECOMPILE").is_none();

    let failures: Vec<String> = rows
        .par_iter()
        .enumerate()
        .filter_map(|(idx, row)| {
            let p = root.join(&row.hbc);
            let res = catch_unwind(AssertUnwindSafe(|| -> Result<(), String> {
                let raw = fs::read(&p).map_err(|e| format!("read: {e}"))?;
                if !validate_footer_hash(&raw).unwrap_or(false) {
                    return Err("SHA-1 footer mismatch".to_owned());
                }
                let file = HbcFile::decode(&raw).map_err(|e| format!("decode: {e}"))?;
                if !file.diagnostics.is_empty() {
                    return Err(format!(
                        "strict decode emitted diagnostics: {:?}",
                        file.diagnostics
                    ));
                }
                if file.header.version.as_u32() != row.bytecode_version {
                    return Err(format!(
                        "version mismatch: got {}, expected {}",
                        file.header.version.as_u32(),
                        row.bytecode_version
                    ));
                }
                let hasm = disassemble_hbc(&file);
                if !hasm.starts_with("Bytecode File Information:") {
                    return Err("empty or malformed .hasm disassembly".to_owned());
                }

                let module = lift_hbc_with_options(
                    &file,
                    LiftOptions {
                        retain_tail_capacity: false,
                        parallel: false,
                        ..LiftOptions::default()
                    },
                )
                .map_err(|e| format!("lift: {e}"))?;
                let vr = verify_module(&module);
                if !vr.is_ok() {
                    return Err(format!("post-lift verify failed: {:?}", vr.errors));
                }
                if idx.is_multiple_of(50) {
                    let mod_par = lift_hbc_with_options(
                        &file,
                        LiftOptions {
                            retain_tail_capacity: false,
                            parallel: true,
                            ..LiftOptions::default()
                        },
                    )
                    .map_err(|e| format!("parallel lift: {e}"))?;
                    if let Err(diff) = modules_structurally_eq(&mod_par, &module) {
                        return Err(format!("N20 parallel vs sequential lift mismatch: {diff}"));
                    }
                }

                let opts = EmitOptions {
                    call_entry: true,
                    ..EmitOptions::default()
                };
                let d1 = decompile_module(&module, &opts);
                if d1.text.is_empty() {
                    return Err("empty decompiled JS".to_owned());
                }
                if check_determinism {
                    let d2 = decompile_module(&module, &opts);
                    if d1.text != d2.text {
                        return Err("non-deterministic decompile output".to_owned());
                    }
                }

                let mut opt_mod = module;
                let _ = optimize_module(&mut opt_mod);
                let opt_vr = verify_module(&opt_mod);
                if !opt_vr.is_ok() {
                    return Err(format!("post-opt verify failed: {:?}", opt_vr.errors));
                }
                Ok(())
            }));

            match res {
                Ok(Ok(())) => None,
                Ok(Err(msg)) => Some(format!("{}: {msg}", row.hbc)),
                Err(payload) => {
                    let msg = payload
                        .downcast::<String>()
                        .map(|s| *s)
                        .or_else(|e| e.downcast::<&str>().map(|s| (*s).to_owned()))
                        .unwrap_or_else(|_| "non-string panic".to_owned());
                    Some(format!("{}: PANIC: {msg}", row.hbc))
                }
            }
        })
        .collect();

    assert!(
        failures.is_empty(),
        "hbc_corpus_offline_gate had {} failures (of {} fixtures):\n  {}",
        failures.len(),
        rows.len(),
        failures
            .iter()
            .take(25)
            .cloned()
            .collect::<Vec<_>>()
            .join("\n  ")
    );

    // Verify React Native Metro `.apk` and `.ipa` container fixtures (`v96` + `v99`) end-to-end.
    let cman_raw = fs::read_to_string(root.join("containers/manifest.json"))
        .expect("read containers/manifest.json");
    let cman: ContainerManifest =
        serde_json::from_str(&cman_raw).expect("parse containers/manifest.json");
    assert_eq!(cman.containers.len(), 3);

    for crow in &cman.containers {
        let zip_bytes = fs::read(root.join(&crow.container)).expect("read container archive");
        let mods = pkg_modules(&zip_bytes).expect("unpack RN container");
        assert_eq!(
            mods.len(),
            1,
            "expected 1 HBC payload in {}",
            crow.container
        );
        assert_eq!(mods[0].kind, BytecodeKind::Hbc);
        match crow.kind.as_str() {
            "AndroidApk" => assert_eq!(mods[0].container_kind, ContainerKind::AndroidApk),
            "IosIpa" => assert_eq!(mods[0].container_kind, ContainerKind::IosIpa),
            other => panic!("unexpected container kind {other}"),
        }

        let hbc = HbcFile::decode(mods[0].data.as_slice()).expect("decode container HBC");
        assert_eq!(hbc.header.version.as_u32(), crow.bytecode_version);
        let mut ir = lift_hbc(&hbc).expect("lift container HBC");
        assert!(verify_module(&ir).is_ok());

        let mstats = recover_metro_modules(&mut ir);
        assert_eq!(mstats.modules_recovered, 2, "{}", crow.container);
        assert!(verify_module(&ir).is_ok());

        let split_opts = EmitOptions {
            split_policy: Some(OFFLINE_RN_SPLIT_POLICY),
            ..EmitOptions::default()
        };
        let split = decompile_module_split(&ir, &split_opts);
        let idx_js = split
            .files
            .iter()
            .find(|f| f.rel_path == "index.js")
            .expect("split index.js");
        assert!(
            idx_js.text.contains("require(\"./lib/util.js\")"),
            "expected relative require in {}:\n{}",
            crow.container,
            idx_js.text
        );
    }

    eprintln!(
        "HBC-CORPUS-OFFLINE passed={}/{} containers={}",
        rows.len(),
        rows.len(),
        cman.containers.len()
    );
}
