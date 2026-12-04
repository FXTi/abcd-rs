//! Shared helpers for the root package's cross-crate integration suites
//! (`tests/<flow>/`), adapted from the crate-local `tests/common/mod.rs`
//! files of erek-analysis / erek-taint / erek-decompile (the erek-abc-lower
//! and erek-opt commons serve only in-crate L1 tests and stay put).
//!
//! - Corpus harness (`corpus_root` / `manifest_paths` /
//!   `runtime_passed_paths` / `lift_fixture`): the exported GHCR corpus +
//!   python3 manifest pattern, deduplicated — the crate-local copies were
//!   identical modulo the runtime-passed filter. Because the root
//!   package's `CARGO_MANIFEST_DIR` IS the repo root, the crate-local
//!   `../exports/corpus` fallback resolves here as `exports/corpus`.
//! - The dominator-agreement reference (`verify_reference_dom_sets` /
//!   `check_function`): a VERBATIM port of `erek-ir/src/verify.rs`'s
//!   private iterative dominator computation (`verify_dominance`, the N45
//!   check), from erek-analysis's common. `erek-ir` cannot depend on
//!   `erek-analysis` (one-way layering), so the pin between the two
//!   implementations lives here.
//! - Hand-built IR module scaffolding: the erek-taint and erek-decompile
//!   commons each carry a scaffolding set that LOOKS similar but diverges
//!   semantically (`add_param`'s arity; `add`'s operand order — the
//!   decompile one encodes the N36 acc/vreg swap), so they are kept as
//!   two verbatim submodules rather than falsely deduplicated:
//!   [`taint_scaffold`] (used by `tests/lift-taint/probes.rs`) and
//!   [`decompile_scaffold`] (used by `tests/lift-decompile/async_node.rs`).

#![allow(
    dead_code,
    reason = "shared integration-test helper module; each test binary exercises a different subset"
)]

pub mod decompile_scaffold;
pub mod taint_scaffold;

use std::collections::{HashMap, HashSet};
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};

use erek_analysis::control::Dominators;
use erek_ir::{BlockId, EdgeKind, FuncId, Module};

/// Minimal manifest row deserialized directly in Rust (`zero python3 subprocess`).
#[derive(serde::Deserialize)]
pub struct ManifestRow {
    pub abc: String,
    #[serde(default)]
    pub pandasm: String,
    #[serde(default)]
    pub case: String,
    #[serde(default)]
    pub version: String,
    #[serde(default)]
    pub profile: String,
    pub origin: ManifestOrigin,
    pub runtime: ManifestRuntime,
}

#[derive(serde::Deserialize)]
pub struct ManifestOrigin {
    pub kind: String,
}

#[derive(serde::Deserialize)]
pub struct ManifestRuntime {
    pub status: String,
}

/// Stream and parse `exports/corpus/index.jsonl` directly in Rust.
pub fn read_manifest_rows(root: &Path) -> Vec<ManifestRow> {
    let index_path = root.join("index.jsonl");
    let file = std::fs::File::open(&index_path)
        .unwrap_or_else(|e| panic!("missing corpus manifest {}: {e}", index_path.display()));
    let reader = BufReader::new(file);
    let mut rows = Vec::new();
    for (lineno, line_res) in reader.lines().enumerate() {
        let line = line_res.expect("UTF-8 line in index.jsonl");
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let row: ManifestRow = serde_json::from_str(trimmed)
            .unwrap_or_else(|e| panic!("invalid JSON at index.jsonl:{}: {e}", lineno + 1));
        assert!(
            !row.abc.contains('\n') && !row.abc.contains('\t'),
            "unexpected control char in abc path: {:?}",
            row.abc
        );
        rows.push(row);
    }
    rows
}

/// The corpus root: `$EREK_CORPUS_ROOT` or `exports/corpus` (the root
/// package's manifest dir is the repo root).
pub fn corpus_root() -> PathBuf {
    std::env::var_os("EREK_CORPUS_ROOT")
        .map(PathBuf::from)
        .unwrap_or_else(|| std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("exports/corpus"))
}

/// Every fixture path in the manifest (`7,435` rows, sorted for determinism).
pub fn manifest_paths(root: &Path) -> Vec<String> {
    let mut paths: Vec<String> = read_manifest_rows(root)
        .into_iter()
        .map(|r| r.abc)
        .collect();
    paths.sort();
    paths
}

/// The non-test262 fixture paths (`3,902` rows: project + upstream + local/gen-opcode,
/// sorted for determinism).
///
/// The Stage-A/Stage-B decompile corpus gates are scoped to this set
/// (`dream_gate_t262` covers the `3,533` compiled test262 rows separately).
pub fn project_manifest_paths(root: &Path) -> Vec<String> {
    let mut paths: Vec<String> = read_manifest_rows(root)
        .into_iter()
        .filter(|r| r.origin.kind != "test262")
        .map(|r| r.abc)
        .collect();
    paths.sort();
    paths
}

/// Runtime-passed fixture paths (sorted for determinism).
pub fn runtime_passed_paths(root: &Path) -> Vec<String> {
    let mut paths: Vec<String> = read_manifest_rows(root)
        .into_iter()
        .filter(|r| r.runtime.status == "passed")
        .map(|r| r.abc)
        .collect();
    paths.sort();
    paths
}

/// Decode + lift one corpus fixture to a module.
pub fn lift_fixture(root: &Path, relative: &str) -> Module {
    let data = std::fs::read(root.join(relative)).expect("read fixture");
    let file = erek_abc_file::decode(&data).expect("decode fixture");
    erek_abc_lift::lift_file(&file).expect("lift fixture")
}

/// Verbatim port of erek-ir/src/verify.rs's iterative dominator sets over
/// the Normal-edge CFG (stored predecessors). Returns, per
/// `func.blocks` index, that block's dominator set as block indices.
pub fn verify_reference_dom_sets(module: &Module, func_id: FuncId) -> Vec<HashSet<usize>> {
    let func = module.func(func_id).expect("function");
    let index: HashMap<BlockId, usize> = func
        .blocks
        .iter()
        .enumerate()
        .map(|(i, &b)| (b, i))
        .collect();
    let n = func.blocks.len();
    let entry_i = 0usize;

    // Normal-edge predecessors per block (in-function only).
    let mut npreds: Vec<Vec<usize>> = vec![Vec::new(); n];
    for &bb in &func.blocks {
        let Some(block) = module.block(bb) else {
            continue;
        };
        let i = index[&bb];
        for edge in &block.preds {
            if edge.kind == EdgeKind::Normal
                && let Some(&p) = index.get(&edge.from)
            {
                npreds[i].push(p);
            }
        }
    }

    // Iterative dominator sets over the Normal-edge CFG.
    let all: HashSet<usize> = (0..n).collect();
    let mut dom: Vec<HashSet<usize>> = vec![all; n];
    dom[entry_i] = HashSet::from([entry_i]);
    loop {
        let mut changed = false;
        for i in 0..n {
            if i == entry_i {
                continue;
            }
            let mut new: HashSet<usize> = if npreds[i].is_empty() {
                HashSet::new()
            } else {
                let mut acc = dom[npreds[i][0]].clone();
                for &p in &npreds[i][1..] {
                    acc = acc.intersection(&dom[p]).copied().collect();
                }
                acc
            };
            new.insert(i);
            if new != dom[i] {
                dom[i] = new;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    dom
}

/// Check one function: the dominance agreement contract (also documented
/// in `erek_analysis::control`'s module docs) — over all blocks BOTH
/// implementations consider Normal-reachable (reachable from the entry in
/// `Dominators`' tree AND containing the entry in the verifier's
/// `dom[b]`), the two compute the same dominator SETS.
///
/// Two documented divergence classes are excluded (both dead-code shapes
/// the verifier's N45 check exempts anyway):
///
/// 1. Unreachable Normal-edge cycles keep the verifier's initial
///    "everything" set (so they look entry-dominated) while the tree
///    reports them unreachable.
/// 2. A reachable block with an unreachable Normal predecessor is
///    *polluted* by the verifier's all-set initialization: the
///    intersection with the dead predecessor's degenerate set empties it,
///    so the verifier treats the block as unreachable; the CHK tree
///    computes dominators on the reachable subgraph (the graph-theoretic
///    answer). The divergence always weakens the verifier's check, never
///    strengthens it, and `erek-ir` is frozen for this task — so the
///    contract is the intersection domain.
///
/// Returns `(blocks compared, blocks skipped by divergence, blocks total)`.
pub fn check_function(module: &Module, func_id: FuncId, ctx: &str) -> (usize, usize, usize) {
    let func = module.func(func_id).expect("function");
    if func.blocks.is_empty() {
        return (0, 0, 0);
    }
    let index_of = |b: BlockId| {
        func.blocks
            .iter()
            .position(|&x| x == b)
            .expect("in-function")
    };

    // The shared relation: Normal-edge successors = inverse of the stored
    // Normal predecessors (in-function only). Both implementations see
    // exactly this graph.
    let mut succs: HashMap<BlockId, Vec<BlockId>> = HashMap::new();
    for &bb in &func.blocks {
        let Some(block) = module.block(bb) else {
            continue;
        };
        for edge in &block.preds {
            if edge.kind == EdgeKind::Normal && func.blocks.contains(&edge.from) {
                succs.entry(edge.from).or_default().push(bb);
            }
        }
    }
    let succ_of = |b: BlockId| succs.get(&b).cloned().unwrap_or_default();

    let dom = Dominators::over(module, func_id, &succ_of);
    let reference = verify_reference_dom_sets(module, func_id);
    let entry = func.blocks[0];

    // The agreement domain: blocks reachable from the entry over the
    // Normal relation (BFS). For these, the verifier's `dom[i]` contains
    // the entry and equals the tree-derived dominator set.
    let reachable = erek_analysis::control::reachable_blocks(module, func_id, &succ_of);

    let mut compared = 0usize;
    let mut skipped = 0usize;
    let entry_i = 0usize;
    for &b in &reachable {
        let i = index_of(b);
        // Divergence classes (see the contract above): skip blocks the
        // verifier's sets treat as unreachable despite the tree reaching
        // them.
        if !reference[i].contains(&entry_i) {
            skipped += 1;
            continue;
        }
        let reference_set: std::collections::BTreeSet<BlockId> =
            reference[i].iter().map(|&j| func.blocks[j]).collect();
        let mine: std::collections::BTreeSet<BlockId> =
            dom.dominator_chain(b).into_iter().collect();
        assert_eq!(
            mine, reference_set,
            "dominator-set disagreement in {ctx} {func_id:?} block {b:?} (entry {entry:?})"
        );
        compared += 1;
    }
    (compared, skipped, func.blocks.len())
}
