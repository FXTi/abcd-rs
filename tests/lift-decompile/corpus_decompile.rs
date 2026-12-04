//! Opt-in corpus gate for Stage B + emission (`design/decompile.md`):
//! decompile every function of every NON-test262 corpus fixture (3902 rows;
//! `dream_gate_t262` gates the 3533 test262 rows separately) to JS
//! text.
//!
//! Assertions:
//!
//! - **Per-function set coverage**: every `FuncId` of every fixture is
//!   either reachable via live (`!value_dead`) sites from a top-level
//!   root and emitted (`function_bodies >= live_emitted.len()`), or has
//!   only dead defining ops (`Mov`/`AllocClosure`-only with zero users).
//!   Zero panics — a panic anywhere fails the gate.
//! - **Determinism**: two independent `decompile_module` runs over the
//!   same module are byte-identical.
//! - **Fallback-comment histogram**: per-op fallback/elided comment
//!   counts, printed verbatim (the honesty volume).
//! - **Fold firing counts**: the desugar folds' firing counters plus
//!   the structurer's escape-hatch counters, printed verbatim.
//! - **Irreducible / multi-entry escape-hatch pin**: `corpus_regions`
//!   proves `irreducible_cores == 0` across all 81,609 functions; here we
//!   pin the exact 4 `moduletest` fixtures that exercise the §4.2.4 local
//!   acyclic `multi_entry` dispatch escape hatch (`0` everywhere else).
//! - **node --check bonus sanity**: when `node` exists, a sample of
//!   outputs is syntax-checked (reported, non-fatal — d-P4 owns the
//!   full recompile gate).
//!
//! Run:
//!
//! ```text
//! cargo test -p erek-workspace --test lift-decompile --release -- --ignored --nocapture corpus_decompile
//! ```
//!
//! Migrated from `erek-decompile/tests/corpus_decompile.rs` to the root
//! package's `tests/lift-decompile/` target; the shared helpers moved to
//! the root package's `tests/common/`.

use crate::common;

use std::collections::BTreeMap;

use erek_analysis::dataflow::UseDefChains;
use erek_decompile::emit::{DecompileStats, EmitOptions, consumed_functions, decompile_module};
use erek_ir::{FuncId, Op};
use rayon::prelude::*;

/// Partition `0..module.functions.len()` into `(live_emitted, dead_dropped)`:
/// - Starting from top-level roots (`!consumed.contains(&fid)`), walks
///   inline child functions referenced by live (`!value_dead`)
///   `DefineFunc` / `DefineClass` / `DefineSendableClass` / `AllocObject`
///   instructions across **all** blocks in `f.blocks` (including catch and
///   finally handlers).
/// - `value_dead` peels **only** pure SSA passthroughs (`Op::Mov` and
///   `Op::AllocClosure`, never `Op::LoadProp` which may invoke getters/proxies),
///   requiring zero non-passthrough instruction users and zero `Phi` users.
/// - Every remaining `FuncId` must have at least one dead defining site and
///   zero live defining sites reachable from `live_emitted` (nothing is
///   silently dropped).
fn partition_emitted_and_dead_functions(
    module: &erek_ir::Module,
    consumed: &std::collections::BTreeSet<FuncId>,
) -> (
    std::collections::BTreeSet<FuncId>,
    std::collections::BTreeSet<FuncId>,
) {
    fn collect_const_method_refs(
        module: &erek_ir::Module,
        root: erek_ir::ConstId,
        out: &mut std::collections::BTreeSet<FuncId>,
    ) {
        let mut stack = vec![root];
        let mut visited = std::collections::BTreeSet::new();
        while let Some(cid) = stack.pop() {
            if !visited.insert(cid) {
                continue;
            }
            let Some(c) = module.consts.get(cid) else {
                continue;
            };
            match c {
                erek_ir::Const::MethodRef { func, .. } => {
                    out.insert(*func);
                }
                erek_ir::Const::ArrayLiteral(items)
                | erek_ir::Const::TypedArrayLiteral { items, .. } => {
                    stack.extend(items.iter().copied());
                }
                erek_ir::Const::ObjectLiteral { values, .. } => {
                    stack.extend(values.iter().copied());
                }
                erek_ir::Const::LiteralBufferRef(inner) => stack.push(*inner),
                _ => {}
            }
        }
    }

    let n = module.functions.len();
    let mut live_children: Vec<std::collections::BTreeSet<FuncId>> =
        vec![std::collections::BTreeSet::new(); n];
    let mut dead_children: Vec<std::collections::BTreeSet<FuncId>> =
        vec![std::collections::BTreeSet::new(); n];

    for fi in 0..n {
        let func = FuncId::new(fi as u32);
        let chains = UseDefChains::build(module, func);
        let Some(f) = module.func(func) else {
            continue;
        };

        let value_dead = |v: erek_ir::ValueId| -> bool {
            let mut stack = vec![v];
            let mut seen = std::collections::BTreeSet::new();
            while let Some(x) = stack.pop() {
                if !seen.insert(x) {
                    continue;
                }
                for user in chains.users_of(x) {
                    let Some(inst) = module.inst(*user) else {
                        return false;
                    };
                    match &inst.op {
                        Op::Mov { .. } | Op::AllocClosure { .. } => {
                            if let Some(r) = inst.result {
                                stack.push(r);
                            }
                        }
                        _ => return false,
                    }
                }
                if !chains.phi_users(x).is_empty() {
                    return false;
                }
            }
            true
        };

        for &b in &f.blocks {
            let Some(block) = module.block(b) else {
                continue;
            };
            for &iid in &block.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                let is_dead_op = inst.result.is_some_and(&value_dead);
                let bucket = if is_dead_op {
                    &mut dead_children[fi]
                } else {
                    &mut live_children[fi]
                };
                match &inst.op {
                    Op::DefineFunc { body, .. } => {
                        bucket.insert(*body);
                    }
                    Op::DefineClass(cls) | Op::DefineSendableClass(cls) => {
                        bucket.insert(cls.ctor);
                        collect_const_method_refs(module, cls.members, bucket);
                    }
                    Op::AllocObject { shape } => {
                        collect_const_method_refs(module, *shape, bucket);
                    }
                    _ => {}
                }
            }
        }
    }

    let mut live_emitted = std::collections::BTreeSet::new();
    let mut work: Vec<FuncId> = Vec::new();
    for fi in 0..n {
        let fid = FuncId::new(fi as u32);
        if !consumed.contains(&fid) && live_emitted.insert(fid) {
            work.push(fid);
        }
    }
    while let Some(cur) = work.pop() {
        if let Some(children) = live_children.get(cur.index()) {
            for &c in children {
                if c.index() < n && live_emitted.insert(c) {
                    work.push(c);
                }
            }
        }
    }

    // Seed dead_dropped from dead ops in live_emitted functions, then close
    // transitively over both live_children and dead_children of dead functions
    // (excluding anything already in live_emitted).
    let mut dead_dropped = std::collections::BTreeSet::new();
    let mut dead_work: Vec<FuncId> = Vec::new();
    for &lf in &live_emitted {
        if let Some(dc) = dead_children.get(lf.index()) {
            for &c in dc {
                if c.index() < n && !live_emitted.contains(&c) && dead_dropped.insert(c) {
                    dead_work.push(c);
                }
            }
        }
    }
    while let Some(cur) = dead_work.pop() {
        for children in [
            live_children.get(cur.index()),
            dead_children.get(cur.index()),
        ]
        .into_iter()
        .flatten()
        {
            for &c in children {
                if c.index() < n && !live_emitted.contains(&c) && dead_dropped.insert(c) {
                    dead_work.push(c);
                }
            }
        }
    }

    (live_emitted, dead_dropped)
}
use erek_abc_lift::lift_file;

/// The node --check sample size (first N fixtures, manifest order).
const NODE_SAMPLE: usize = 40;

fn merge_stats(a: &mut DecompileStats, b: &DecompileStats) {
    a.functions += b.functions;
    a.functions_with_fallbacks += b.functions_with_fallbacks;
    for (op, n) in &b.fallback_comments {
        *a.fallback_comments.entry(op).or_insert(0) += n;
    }
    for (op, n) in &b.elided_comments {
        *a.elided_comments.entry(op).or_insert(0) += n;
    }
    a.classes += b.classes;
    a.class_methods += b.class_methods;
    a.closures += b.closures;
    a.structure.ifs += b.structure.ifs;
    a.structure.loops_while += b.structure.loops_while;
    a.structure.loops_do_while += b.structure.loops_do_while;
    a.structure.loops_while_true += b.structure.loops_while_true;
    a.structure.labeled_exits += b.structure.labeled_exits;
    a.structure.alternates += b.structure.alternates;
    a.structure.irreducible_fallbacks += b.structure.irreducible_fallbacks;
    a.structure.state_machine_blocks += b.structure.state_machine_blocks;
    a.structure.try_catches += b.structure.try_catches;
    a.structure.try_cuts += b.structure.try_cuts;
    a.structure.try_splits += b.structure.try_splits;
    a.structure.multi_catch += b.structure.multi_catch;
    a.structure.handler_shims += b.structure.handler_shims;
    a.structure.try_join_hoists += b.structure.try_join_hoists;
    a.structure.exit_phi_after_loop += b.structure.exit_phi_after_loop;
    a.structure.cross_arm_notes += b.structure.cross_arm_notes;
    a.structure.cross_arm_folds += b.structure.cross_arm_folds;
    a.structure.cross_arm_dup_blocks += b.structure.cross_arm_dup_blocks;
    a.structure.break_target_notes += b.structure.break_target_notes;
    a.structure.handler_tail_dups += b.structure.handler_tail_dups;
    a.structure.handler_tail_dup_blocks += b.structure.handler_tail_dup_blocks;
    a.structure.tower_deabsorbs += b.structure.tower_deabsorbs;
    a.structure.deabsorb_bails += b.structure.deabsorb_bails;
    a.structure.deabsorb_join_blocks += b.structure.deabsorb_join_blocks;
    a.structure.loop_cut_rewrites += b.structure.loop_cut_rewrites;
    a.structure.loop_cut_bails += b.structure.loop_cut_bails;
    a.folds.for_of += b.folds.for_of;
    a.folds.for_await_of += b.folds.for_await_of;
    a.folds.for_in += b.folds.for_in;
    a.folds.object_lit += b.folds.object_lit;
    a.folds.array_lit += b.folds.array_lit;
    a.folds.rest += b.folds.rest;
    a.folds.switch += b.folds.switch;
    a.folds.finally_fold += b.folds.finally_fold;
    a.folds.scope_fold += b.folds.scope_fold;
    a.folds.gen_driver_sites += b.folds.gen_driver_sites;
    a.folds.gen_driver_entry += b.folds.gen_driver_entry;
    a.folds.gen_driver_bound += b.folds.gen_driver_bound;
    a.folds.async_driver += b.folds.async_driver;
    a.folds.async_machine_sites += b.folds.async_machine_sites;
    a.folds.async_machine_bound += b.folds.async_machine_bound;
    a.folds.agen_entry += b.folds.agen_entry;
    a.folds.agen_yields += b.folds.agen_yields;
    a.folds.agen_bound += b.folds.agen_bound;
    a.folds.agen_awaits += b.folds.agen_awaits;
    a.folds.agen_await_bound += b.folds.agen_await_bound;
    a.folds.agen_returns += b.folds.agen_returns;
    a.folds.yield_star_sites += b.folds.yield_star_sites;
    a.folds.yield_star_bound += b.folds.yield_star_bound;
    a.folds.dead_exit_throw += b.folds.dead_exit_throw;
    a.function_bodies += b.function_bodies;
}

#[test]
#[ignore = "requires exported GHCR corpus and python3"]
fn corpus_decompile_gate() {
    let root = common::corpus_root();
    // Scoped to the 3902 non-test262 corpus rows (`dream_gate_t262` covers test262).
    let paths = common::project_manifest_paths(&root);
    assert_eq!(
        paths.len(),
        3902,
        "expected the 3902-fixture non-test262 corpus"
    );

    // The TS sample set: the first NODE_SAMPLE ≤11-format fixtures in
    // manifest order (the serial loop's `ts_outputs.len() < NODE_SAMPLE`
    // rule, resolved up front so the parallel map knows which fixtures
    // need the extra `--ts` emission).
    let ts_sample: std::collections::HashSet<usize> = {
        let mut set = std::collections::HashSet::new();
        for (i, relative) in paths.iter().enumerate() {
            if set.len() >= NODE_SAMPLE {
                break;
            }
            if relative.starts_with("9.0.0.0/") || relative.starts_with("11.0.2.0/") {
                set.insert(i);
            }
        }
        set
    };

    /// One fixture's outcome. The JS/TS texts are kept only for the
    /// node-check samples (first NODE_SAMPLE fixtures / `ts_sample`,
    /// manifest order — same membership as the serial loop).
    struct FixtureOut {
        functions: usize,
        bytes: usize,
        dead: usize,
        stats: DecompileStats,
        js_sample: Option<String>,
        ts_sample: Option<String>,
    }

    // Parallel decode → lift → decompile per fixture (rayon); the
    // indexed collect keeps manifest order and the serial fold below
    // replays the sample collection and stat merges exactly as the
    // serial loop did.
    let check_determinism = std::env::var_os("CARGO_LLVM_COV").is_none()
        && std::env::var_os("EREK_SKIP_DOUBLE_DECOMPILE").is_none();
    let per_fixture: Vec<FixtureOut> = paths
        .par_iter()
        .enumerate()
        .map(|(i, relative)| {
            let data = std::fs::read(root.join(relative)).expect("read fixture");
            let file = erek_abc_file::decode(&data).expect("decode fixture");
            let module = lift_file(&file).expect("lift fixture");

            // Determinism: two independent runs on a 142-fixture stride across
            // all versions/profiles must be byte-identical (skipped under llvm-cov).
            let d1 = decompile_module(&module, &EmitOptions::default());
            if check_determinism && i.is_multiple_of(20) {
                let d2 = decompile_module(&module, &EmitOptions::default());
                assert_eq!(d1.text, d2.text, "non-deterministic output in {relative}");
            }
            let js_sample = (i < NODE_SAMPLE).then(|| d1.text.clone());
            // The d-P8 `--ts` flag: signatures survive only on ≤11-format
            // files (fact #A7) — collect a TS sample from those.
            let ts_sample = ts_sample.contains(&i).then(|| {
                decompile_module(
                    &module,
                    &EmitOptions {
                        ts: true,
                        ..Default::default()
                    },
                )
                .text
            });
            // Per-function set coverage: every `FuncId` in `0..module.functions.len()`
            // is individually proven either reachable via live non-dead sites from a
            // top-level `!consumed` root (`live_emitted`), or dead-dropped on all its
            // defining ops (`dead_dropped`), and `function_bodies >= live_emitted.len()`.
            let consumed = consumed_functions(&module);
            let (live_emitted, dead_dropped) =
                partition_emitted_and_dead_functions(&module, &consumed);
            let dead = dead_dropped.len();
            assert_eq!(
                live_emitted.len() + dead,
                module.functions.len(),
                "unaccounted FuncIds (live={} + dead={dead} != total={}) in {relative}",
                live_emitted.len(),
                module.functions.len(),
            );
            assert!(
                d1.stats.function_bodies >= live_emitted.len(),
                "function bodies emitted ({}) < live-reachable functions ({}) in {relative}",
                d1.stats.function_bodies,
                live_emitted.len(),
            );
            FixtureOut {
                functions: module.functions.len(),
                bytes: d1.text.len(),
                dead,
                stats: d1.stats,
                js_sample,
                ts_sample,
            }
        })
        .collect();

    let mut stats = DecompileStats::default();
    let mut fixtures = 0usize;
    let mut functions_total = 0usize;
    let mut bytes = 0usize;
    let mut dead_total = 0usize;
    let mut node_outputs: Vec<(String, String)> = Vec::new();
    let mut ts_outputs: Vec<(String, String)> = Vec::new();
    let mut irreducible_fixtures: Vec<(String, usize)> = Vec::new();

    for (relative, out) in paths.iter().zip(per_fixture) {
        fixtures += 1;
        functions_total += out.functions;
        bytes += out.bytes;
        dead_total += out.dead;
        if out.stats.structure.irreducible_fallbacks > 0 {
            irreducible_fixtures
                .push((relative.clone(), out.stats.structure.irreducible_fallbacks));
        }
        if let Some(text) = out.js_sample {
            node_outputs.push((relative.clone(), text));
        }
        if let Some(text) = out.ts_sample {
            ts_outputs.push((relative.clone(), text));
        }
        merge_stats(&mut stats, &out.stats);
    }

    eprintln!("DECOMPILE-GATE fixtures={fixtures} functions_total={functions_total}");
    eprintln!(
        "DECOMPILE-GATE function_bodies={} (top={} closures={} class_methods={}) classes={}",
        stats.function_bodies, stats.functions, stats.closures, stats.class_methods, stats.classes
    );
    eprintln!("DECOMPILE-GATE output_bytes={bytes} dead_dropped_functions={dead_total}");
    eprintln!(
        "DECOMPILE-GATE functions_with_fallbacks={}",
        stats.functions_with_fallbacks
    );

    eprintln!(
        "FOLDS for_of={} for_await_of={} for_in={} object_lit={} array_lit={} rest={} switch={} finally_fold={} scope_fold={} gen_driver_sites={} gen_driver_entry={} gen_driver_bound={} async_driver={} async_machine_sites={} async_machine_bound={} agen_entry={} agen_yields={} agen_bound={} agen_awaits={} agen_await_bound={} agen_returns={} yield_star_sites={} yield_star_bound={} dead_exit_throw={}",
        stats.folds.for_of,
        stats.folds.for_await_of,
        stats.folds.for_in,
        stats.folds.object_lit,
        stats.folds.array_lit,
        stats.folds.rest,
        stats.folds.switch,
        stats.folds.finally_fold,
        stats.folds.scope_fold,
        stats.folds.gen_driver_sites,
        stats.folds.gen_driver_entry,
        stats.folds.gen_driver_bound,
        stats.folds.async_driver,
        stats.folds.async_machine_sites,
        stats.folds.async_machine_bound,
        stats.folds.agen_entry,
        stats.folds.agen_yields,
        stats.folds.agen_bound,
        stats.folds.agen_awaits,
        stats.folds.agen_await_bound,
        stats.folds.agen_returns,
        stats.folds.yield_star_sites,
        stats.folds.yield_star_bound,
        stats.folds.dead_exit_throw
    );
    eprintln!(
        "STRUCT ifs={} while={} do_while={} while_true={} labeled_exits={} alternates={}",
        stats.structure.ifs,
        stats.structure.loops_while,
        stats.structure.loops_do_while,
        stats.structure.loops_while_true,
        stats.structure.labeled_exits,
        stats.structure.alternates
    );
    eprintln!(
        "STRUCT try_catches={} try_cuts={} try_splits={} multi_catch={} handler_shims={} try_join_hoists={} exit_phi_after_loop={}",
        stats.structure.try_catches,
        stats.structure.try_cuts,
        stats.structure.try_splits,
        stats.structure.multi_catch,
        stats.structure.handler_shims,
        stats.structure.try_join_hoists,
        stats.structure.exit_phi_after_loop
    );
    eprintln!(
        "STRUCT irreducible_fallbacks={} state_machine_blocks={} cross_arm_notes={} cross_arm_folds={} cross_arm_dup_blocks={} break_target_notes={} handler_tail_dups={} handler_tail_dup_blocks={} tower_deabsorbs={} deabsorb_bails={} deabsorb_join_blocks={} loop_cut_rewrites={} loop_cut_bails={}",
        stats.structure.irreducible_fallbacks,
        stats.structure.state_machine_blocks,
        stats.structure.cross_arm_notes,
        stats.structure.cross_arm_folds,
        stats.structure.cross_arm_dup_blocks,
        stats.structure.break_target_notes,
        stats.structure.handler_tail_dups,
        stats.structure.handler_tail_dup_blocks,
        stats.structure.tower_deabsorbs,
        stats.structure.deabsorb_bails,
        stats.structure.deabsorb_join_blocks,
        stats.structure.loop_cut_rewrites,
        stats.structure.loop_cut_bails
    );

    eprintln!("FALLBACK-COMMENT histogram (op=count):");
    for (op, n) in &stats.fallback_comments {
        eprintln!("FALLBACK {op} = {n}");
    }
    eprintln!("ELIDED-COMMENT histogram (op=count):");
    for (op, n) in &stats.elided_comments {
        eprintln!("ELIDED {op} = {n}");
    }

    // `corpus_regions` proves `irreducible_cores == 0` across all 81,609
    // functions. On `corpus-abc-v2` (3,902 non-test262 fixtures), 3,898 emit
    // with `irreducible_fallbacks == 0`, while exactly 4 large `moduletest`
    // scripts exercise the §4.2.4 local acyclic `multi_entry` SESE dispatch
    // escape hatch (`RegionNode::Irreducible`, all 4 passing `es2abc` +
    // `ark_js_vm` Dream Gate). Pin the exact `(fixture, count)` table so any
    // unexpected state-machine fallback anywhere on the corpus fails CI.
    let actual_irreducible: Vec<(&str, usize)> = irreducible_fixtures
        .iter()
        .map(|(p, n)| (p.as_str(), *n))
        .collect();
    let expected_irreducible: &[(&str, usize)] = &[
        (
            "24.0.0.0/upstream/ets_runtime/test/moduletest/arrayValuesCase/arrayValuesCase/optimized/input.abc",
            1,
        ),
        (
            "24.0.0.0/upstream/ets_runtime/test/moduletest/arrayfrom/arrayfrom/baseline/input.abc",
            1,
        ),
        (
            "24.0.0.0/upstream/ets_runtime/test/moduletest/forof_set/forof_set/baseline/input.abc",
            1,
        ),
        (
            "24.0.0.0/upstream/ets_runtime/test/moduletest/typedarray2/typedarray2/baseline/input.abc",
            1,
        ),
    ];
    assert_eq!(
        actual_irreducible.as_slice(),
        expected_irreducible,
        "unexpected state-machine / multi_entry escape hatch set on non-test262 corpus"
    );

    // W9 (q-P2): probe node by SPAWNING it, not `which` — `which` is a
    // Git-Bash idiom that prints MSYS paths Command cannot use on Windows
    // (the N68-followup ruling; same pattern as async_node.rs). JS sample
    // check failures are now FATAL: invalid JS syntax in decompiled output
    // is a decompiler bug, not noise. Node ABSENCE stays a reported skip
    // (bare dev machines); the dream gate owns the full recompile oracle.
    let node_ok = std::process::Command::new("node")
        .arg("--version")
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false);
    if !node_ok {
        eprintln!(
            "NODE-CHECK node not found on this host — skipped (d-P4 owns the recompile gate)"
        );
    } else {
        {
            let node_path = "node";
            eprintln!("NODE-CHECK using single-process batched `node`");
            let dir =
                std::env::temp_dir().join(format!("erek-dp3-nodecheck-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).expect("tempdir");

            let payload = serde_json::json!({
                "js": node_outputs,
                "ts": ts_outputs,
            });
            let payload_path = dir.join("batch.json");
            std::fs::write(
                &payload_path,
                serde_json::to_vec(&payload).expect("serialize batch.json"),
            )
            .expect("write batch.json");

            let batch_script = dir.join("batch-check.mjs");
            std::fs::write(
                &batch_script,
                r#"import { readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { spawnSync } from 'node:child_process';
import * as nodeModule from 'node:module';
import { Script } from 'node:vm';

const batchPath = process.argv[2];
const scratchDir = process.argv[3];
const data = JSON.parse(readFileSync(batchPath, 'utf8'));
const stripTs = typeof nodeModule.stripTypeScriptTypes === 'function'
  ? nodeModule.stripTypeScriptTypes
  : null;

function checkSyntax(src, esmFilename) {
  try {
    // Match `node --check foo.js` (`Module.wrap`) CommonJS wrapper semantics so
    // directive prologues (`'use strict'`), top-level `return`, and `new.target`
    // behave identically across all Node versions.
    new Script('(function (exports, require, module, __filename, __dirname) { ' + src + '\n});');
    return null;
  } catch (e) {
    const msg = String(e?.message || e);
    if (msg.includes('import') || msg.includes('export')) {
      const tmp = join(scratchDir, esmFilename);
      writeFileSync(tmp, src);
      const r = spawnSync(process.execPath, ['--check', tmp], { encoding: 'utf8' });
      if (r.status === 0) {
        return null;
      }
      return (r.stderr || '').split('\n')[1] || (r.stderr || '').split('\n')[0] || '?';
    }
    return msg.split('\n')[0];
  }
}

const jsBad = [];
let jsOk = 0;
for (const [rel, src] of data.js) {
  const err = checkSyntax(src, 'esm-sample.mjs');
  if (err === null) {
    jsOk++;
  } else {
    jsBad.push(`${rel}: ${err}`);
  }
}

const tsBad = [];
let tsOk = 0;
const tsSupported = stripTs !== null;
if (tsSupported) {
  for (const [rel, src] of data.ts) {
    try {
      const stripped = stripTs(src, { mode: 'strip' });
      const err = checkSyntax(stripped, 'esm-ts-sample.mjs');
      if (err === null) {
        tsOk++;
      } else {
        tsBad.push(`${rel}: ${err}`);
      }
    } catch (e) {
      tsBad.push(`${rel}: ${String(e?.message || e).split('\n')[0]}`);
    }
  }
}

console.log(JSON.stringify({ jsOk, jsBad, tsOk, tsBad, tsSupported }));
"#,
            )
            .expect("write batch-check.mjs");

            let check = std::process::Command::new(node_path)
                .arg(&batch_script)
                .arg(&payload_path)
                .arg(&dir)
                .output()
                .expect("run batched node syntax check");
            let _ = std::fs::remove_dir_all(&dir);
            assert!(
                check.status.success(),
                "batched node syntax runner crashed: {}",
                String::from_utf8_lossy(&check.stderr)
            );
            let res: serde_json::Value =
                serde_json::from_slice(&check.stdout).expect("parse batch-check JSON");
            let js_ok = res["jsOk"].as_u64().unwrap_or(0) as usize;
            let js_bad: Vec<String> = res["jsBad"]
                .as_array()
                .unwrap()
                .iter()
                .map(|v| v.as_str().unwrap_or("?").to_owned())
                .collect();
            eprintln!(
                "NODE-CHECK ok={js_ok} bad={} of {}",
                js_bad.len(),
                node_outputs.len()
            );
            for b in &js_bad {
                eprintln!("NODE-CHECK-FAIL {b}");
            }
            assert!(
                js_bad.is_empty(),
                "node --check failed on decompiled JS: {js_bad:?}"
            );

            if !ts_outputs.is_empty() {
                if res["tsSupported"].as_bool() == Some(false) {
                    eprintln!(
                        "TS-CHECK node lacks stripTypeScriptTypes (< v22.13) — report-only probe skipped"
                    );
                } else {
                    let ts_ok = res["tsOk"].as_u64().unwrap_or(0) as usize;
                    let ts_bad: Vec<String> = res["tsBad"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .map(|v| v.as_str().unwrap_or("?").to_owned())
                        .collect();
                    eprintln!(
                        "TS-CHECK ok={ts_ok} bad={} of {}",
                        ts_bad.len(),
                        ts_outputs.len()
                    );
                    for b in &ts_bad {
                        eprintln!("TS-CHECK-FAIL {b}");
                    }
                }
            }
        }
    }
    let _ = BTreeMap::<&str, usize>::new();
}

/// Corpus structural & linear-emission pins for `S12.14_A7_T2` (`tower_deabsorbs >= 1`,
/// output `<= 32 KiB` vs pre-fix `~12 MB` blowup, outer-catch guards intact) and
/// `S12.14_A9_T5` (`loop_cut_rewrites >= 1`).
#[test]
#[ignore = "requires exported GHCR corpus"]
fn test262_try_tower_linear_size_and_loop_cut_pins() {
    use erek_decompile::recover::recover_func;
    use erek_decompile::structure::structure_func;
    use erek_ir::FuncId;

    let root = common::corpus_root();

    // 1. S12.14_A7_T2: try-tower continuation de-absorption + 32 KiB linear size bound.
    let a7_rel = "24.0.0.0/test262/language/statements/try/S12.14_A7_T2/baseline/input.abc";
    let a7_mod = common::lift_fixture(&root, a7_rel);
    let mut deabsorbs = 0usize;
    let mut a7_mains = 0usize;
    for (i, fd) in a7_mod.functions.iter().enumerate() {
        if a7_mod
            .sym
            .resolve(fd.name)
            .unwrap_or("?")
            .contains("func_main")
        {
            a7_mains += 1;
            let rf = recover_func(&a7_mod, FuncId::new(i as u32));
            let st = structure_func(&a7_mod, &rf);
            deabsorbs += st.stats.tower_deabsorbs;
        }
    }
    assert!(
        a7_mains >= 1 && deabsorbs >= 1,
        "expected tower_deabsorbs >= 1 on A7_T2"
    );

    let opts = EmitOptions {
        call_entry: true,
        ..EmitOptions::default()
    };
    let d1 = decompile_module(&a7_mod, &opts);
    let d2 = decompile_module(&a7_mod, &opts);
    assert_eq!(d1.text, d2.text, "N20 determinism on {a7_rel}");
    assert!(
        d1.text.len() <= 32 * 1024,
        "A7_T2 emission must stay <= 32 KiB ({} bytes; pre-fix ~12 MB)",
        d1.text.len()
    );
    for check in ["#2.3", "#3.2", "#4.2", "#5.1", "#6.1", "#7.1"] {
        assert!(d1.text.contains(check), "missing outer-catch check {check}");
    }
    assert!(d1.text.contains("if (e$30 !== \"ex3\") {"));
    assert!(!d1.text.contains("conditional at B116 dropped"));

    // 2. S12.14_A9_T5: do-while loop-cut rewrite across protected try headers.
    let a9_rel = "24.0.0.0/test262/language/statements/try/S12.14_A9_T5/baseline/input.abc";
    let a9_mod = common::lift_fixture(&root, a9_rel);
    let mut loop_rewrites = 0usize;
    let mut a9_mains = 0usize;
    for (i, fd) in a9_mod.functions.iter().enumerate() {
        if a9_mod
            .sym
            .resolve(fd.name)
            .unwrap_or("?")
            .contains("func_main")
        {
            a9_mains += 1;
            let rf = recover_func(&a9_mod, FuncId::new(i as u32));
            let st = structure_func(&a9_mod, &rf);
            loop_rewrites += st.stats.loop_cut_rewrites;
        }
    }
    assert!(
        a9_mains >= 1 && loop_rewrites >= 1,
        "expected loop_cut_rewrites >= 1 on A9_T5"
    );
}
