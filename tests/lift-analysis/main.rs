//! Fused `file → lift → verify → analysis` corpus gate (`#37`, `#122`).
//!
//! Reads, decodes, lifts, and verifies (`erek_ir::verify_module`) each of the
//! `7,435` corpus fixtures ONCE in a single parallel pass (`rayon`), driving:
//! 0. `verify_module` (`0` verifier errors + `81,609` function count pin,
//!    retiring the duplicate `file-lift` binary);
//! 1. `corpus_dom_agreement`: `Dominators` agreement with `erek_ir::verify`;
//! 2. `corpus_regions`: pattern-independent region structuring totality,
//!    determinism, and `TryRegion` containment;
//! 3. `corpus_callgraph_smoke`: base `CallGraph` + Rung-2 `pta::analyze`
//!    completeness and N20 byte-identical determinism.

#[path = "../common/mod.rs"]
mod common;

mod corpus_callgraph_smoke;
mod corpus_dom_agreement;
mod corpus_regions;

use erek_abc_lift::lift_file;
use rayon::prelude::*;

#[test]
#[ignore = "requires exported GHCR corpus"]
fn corpus_analysis_gates() {
    let root = common::corpus_root();
    let mut rows = common::read_manifest_rows(&root);
    rows.sort_by(|a, b| a.abc.cmp(&b.abc));
    assert_eq!(rows.len(), 7435, "expected the full 7435-fixture corpus");
    let test262_count = rows.iter().filter(|r| r.origin.kind == "test262").count();
    assert_eq!(test262_count, 3533, "test262 split (origin.kind)");
    assert_eq!(
        rows.len() - test262_count,
        3902,
        "non-test262 split (origin.kind)"
    );

    let per_fixture: Vec<(
        usize,
        corpus_dom_agreement::DomCounts,
        corpus_regions::RegionStats,
        corpus_callgraph_smoke::FixtureStats,
    )> = rows
        .par_iter()
        .map(|row| {
            let relative = row.abc.as_str();
            let data = std::fs::read(root.join(relative)).expect("read fixture");
            let file = erek_abc_file::decode(&data).expect("decode fixture");
            let module = lift_file(&file).unwrap_or_else(|e| panic!("lift {relative}: {e}"));
            let report = erek_ir::verify_module(&module);
            assert!(
                report.errors.is_empty(),
                "verify_module failed on {relative}: {:?}",
                &report.errors[..report.errors.len().min(5)]
            );

            let dom = corpus_dom_agreement::check_fixture(&module, relative);
            let reg = corpus_regions::check_fixture(&module, relative);
            let cg = corpus_callgraph_smoke::check_fixture(&module, relative);
            (module.functions.len(), dom, reg, cg)
        })
        .collect();

    let mut total_functions = 0usize;
    let mut dom_total = corpus_dom_agreement::DomCounts::default();
    let mut reg_total = corpus_regions::RegionStats::default();
    let mut cg_total = corpus_callgraph_smoke::FixtureStats::default();
    for (fn_cnt, d, r, c) in per_fixture {
        total_functions += fn_cnt;
        dom_total.merge(d);
        reg_total.merge(r);
        cg_total.merge(c);
    }

    assert_eq!(
        total_functions, 81609,
        "lifted+verified function count pin across 7,435 corpus-abc-v2 fixtures"
    );
    corpus_dom_agreement::report_and_assert(rows.len(), dom_total);
    corpus_regions::report_and_assert(rows.len(), reg_total);
    corpus_callgraph_smoke::report_and_assert(rows.len(), cg_total);
}
