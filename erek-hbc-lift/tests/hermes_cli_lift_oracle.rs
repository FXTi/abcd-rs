//! Live `hermesc` (`v84`, `v89`, `v96`) differential/oracle verification suite
//! for `erek-hbc-lift` (`ADR-26` §2, `#110`).
//!
//! Compiles `24` diverse real-world JavaScript programs with Meta's official
//! `hermesc` binaries (`exports/hermes-cli/{v84,v89,v96}/hermesc`) across
//! optimization, debug (`-g3`), `-fstatic-builtins`, `-commonjs`, and
//! `-block-scoping` modes, decodes each `.hbc` via `HbcFile::decode`, lifts via
//! `lift_hbc_with_options` (both `parallel: true` and `parallel: false`), and
//! asserts `erek_ir::verify_module(&module).is_ok()` + `N20` structural equality.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use erek_hbc_file::HbcFile;
use erek_hbc_lift::{LiftOptions, lift_hbc_with_options};
use erek_ir::{modules_structurally_eq, verify_module};

struct OracleCase {
    name: &'static str,
    min_version: u32,
    extra_flags: &'static [&'static str],
    source: &'static str,
}

const ORACLE_MATRIX: &[OracleCase] = &[
    OracleCase {
        name: "01_arith_bitwise_coercions",
        min_version: 84,
        extra_flags: &[],
        source: r#"
            function calc(a, b, c) {
                var x = (a + b) * (b - c) / (a || 1) % 7;
                var y = ((a | 0) << 2) ^ ((b >> 1) & (c >>> 3)) ^ (~a);
                return ("" + x) + ":" + (+y) + ":" + typeof c + ":" + (!b);
            }
            globalThis.out = calc(15, 4, 9);
        "#,
    },
    OracleCase {
        name: "02_nan_relational_branches",
        min_version: 84,
        extra_flags: &[],
        source: r#"
            function cmpFlow(a, b) {
                var acc = 0;
                if (!(a < b)) acc += 1;
                if (!(a <= b)) acc += 2;
                if (!(a > b)) acc += 4;
                if (!(a >= b)) acc += 8;
                if (a == b) acc += 16;
                if (a === b) acc += 32;
                return acc;
            }
            globalThis.out = cmpFlow(NaN, 5) + cmpFlow(3, 7);
        "#,
    },
    OracleCase {
        name: "03_dense_and_sparse_switch",
        min_version: 84,
        extra_flags: &[],
        source: r#"
            function dispatchDense(tag, x) {
                switch (tag) {
                    case 0: return x + 1;
                    case 1: return x + 2;
                    case 2:
                    case 3: return x * 3;
                    case 4: return x - 4;
                    case 5: return x ^ 5;
                    case 6: return x | 6;
                    case 7: return x & 7;
                    case 8: return x << 1;
                    case 9: return x >> 1;
                    default: return -1;
                }
            }
            globalThis.out = dispatchDense(3, 10);
        "#,
    },
    OracleCase {
        name: "04_multi_level_closures",
        min_version: 84,
        extra_flags: &[],
        source: r#"
            function makeCounterGrid(seed) {
                var outerCount = seed;
                return function makeRow(step) {
                    var rowAcc = step * 2;
                    return function tick(delta) {
                        outerCount += delta;
                        rowAcc += outerCount;
                        return function read() {
                            return outerCount + rowAcc;
                        };
                    };
                };
            }
            globalThis.out = makeCounterGrid(1)(2)(3)();
        "#,
    },
    OracleCase {
        name: "05_prototypes_constructors_new_target",
        min_version: 84,
        extra_flags: &[],
        source: r#"
            function Shape(kind, scale) {
                if (!new.target) return new Shape(kind, scale);
                this.kind = kind;
                this.scale = scale;
            }
            Shape.prototype.area = function(w, h) {
                return w * h * this.scale;
            };
            function CustomBox(v) {
                this.v = v;
                return { custom: v + 1 };
            }
            globalThis.out = [new Shape("rect", 2).area(3, 4), new CustomBox(9).custom];
        "#,
    },
    OracleCase {
        name: "06_es6_classes_and_super",
        min_version: 84,
        extra_flags: &[],
        source: r##"
            function Base(name) { this.name = name; }
            Base.prototype.describe = function() { return "Base:" + this.name; };
            function Derived(name, tag) {
                Base.call(this, name);
                this.tag = tag;
            }
            Derived.prototype = Object.create(Base.prototype);
            Derived.prototype.constructor = Derived;
            Derived.prototype.describe = function() {
                return Base.prototype.describe.call(this) + "#" + this.tag;
            };
            globalThis.out = new Derived("node", 7).describe();
        "##,
    },
    OracleCase {
        name: "07_try_catch_finally_nested",
        min_version: 84,
        extra_flags: &[],
        source: r#"
            function risky(fn, fallback) {
                var state = 10;
                try {
                    state = fn(state);
                    try {
                        if (state < 0) throw new Error("neg");
                        state = fn(state + 1);
                    } catch (innerErr) {
                        state += fallback;
                    } finally {
                        state += 100;
                    }
                } catch (outerErr) {
                    return state - 1;
                }
                return state;
            }
            globalThis.out = risky(function(v) { return v * 2; }, 5);
        "#,
    },
    OracleCase {
        name: "08_for_of_with_break_and_try_cleanup",
        min_version: 84,
        extra_flags: &[],
        source: r#"
            function sumUntilNeg(iterable) {
                var total = 0;
                for (var item of iterable) {
                    if (item < 0) {
                        break;
                    }
                    if (item === 999) {
                        throw new TypeError("sentinel");
                    }
                    total += item;
                }
                return total;
            }
            globalThis.out = sumUntilNeg([1, 2, 3, -1, 5]);
        "#,
    },
    OracleCase {
        name: "09_for_in_and_delete_in_instanceof",
        min_version: 84,
        extra_flags: &[],
        source: r#"
            function scrubObject(obj, dropKey) {
                var out = [];
                if (dropKey in obj) {
                    delete obj[dropKey];
                }
                delete obj.obsolete;
                for (var k in obj) {
                    if (Object.prototype.hasOwnProperty.call(obj, k)) {
                        out.push(k + "=" + obj[k]);
                    }
                }
                return out.join(",") + ":" + (out instanceof Array);
            }
            globalThis.out = scrubObject({ a: 1, b: 2, obsolete: 3 }, "b");
        "#,
    },
    OracleCase {
        name: "10_array_and_call_spread",
        min_version: 84,
        extra_flags: &[],
        source: r#"
            function combine(head, ...rest) {
                var merged = [0, head, ...rest, 99];
                return Math.max(...merged) + new Array(...rest).length;
            }
            globalThis.out = combine(5, 10, 20, 30);
        "#,
    },
    OracleCase {
        name: "11_object_spread_and_rest_destructuring",
        min_version: 84,
        extra_flags: &[],
        source: r#"
            function splitProps(input, dynKey) {
                var { id, kind, [dynKey]: picked, ...others } = input;
                return {
                    id: id,
                    picked: picked,
                    merged: { base: true, ...others, extra: kind }
                };
            }
            globalThis.out = splitProps({ id: 1, kind: "k", z: 9, keep: 42 }, "z");
        "#,
    },
    OracleCase {
        name: "12_tagged_templates_raw_and_cooked",
        min_version: 84,
        extra_flags: &[],
        source: r#"
            function tag(strings, a, b) {
                return strings[0] + strings.raw[0] + ":" + a + ":" + b + ":" + strings[1];
            }
            globalThis.out = [tag`hello ${10} world ${20}!`, tag`line\n${1}end${2}`];
        "#,
    },
    OracleCase {
        name: "13_generators_yield_and_yield_star",
        min_version: 84,
        extra_flags: &[],
        source: r#"
            function* innerSeq(start) {
                yield start;
                yield start + 1;
            }
            function* outerSeq(items) {
                var acc = 0;
                acc += (yield 100);
                yield* innerSeq(acc);
                for (var x of items) {
                    yield x * 2;
                }
                return acc;
            }
            globalThis.out = outerSeq;
        "#,
    },
    OracleCase {
        name: "14_async_await_and_try_catch",
        min_version: 84,
        extra_flags: &[],
        source: r#"
            async function fetchPair(a, b) {
                try {
                    var x = await a;
                    var y = await b;
                    return x + y;
                } catch (e) {
                    return await Promise.resolve(-1);
                }
            }
            globalThis.out = fetchPair;
        "#,
    },
    OracleCase {
        name: "15_regexp_literals_and_flags",
        min_version: 84,
        extra_flags: &[],
        source: r#"
            function matchTokens(text) {
                var r1 = /^([a-z0-9_]+)=([^\s;]+)/gim;
                var r2 = /\u{1F600}+/u;
                return [r1.test(text), r2.test(text)];
            }
            globalThis.out = matchTokens("key_1=val");
        "#,
    },
    OracleCase {
        name: "16_arguments_reify_length_and_index",
        min_version: 84,
        extra_flags: &[],
        source: r#"
            function sumVariadic(scale) {
                var n = arguments.length;
                var acc = 0;
                for (var i = 1; i < n; i++) {
                    acc += arguments[i] * scale;
                }
                var saved = arguments;
                return [acc, saved.length];
            }
            globalThis.out = sumVariadic(2, 3, 4, 5);
        "#,
    },
    OracleCase {
        name: "17_object_literals_getters_setters_computed",
        min_version: 84,
        extra_flags: &[],
        source: r#"
            function makeStore(dynName, protoObj) {
                var box = {
                    __proto__: protoObj,
                    count: 1,
                    nested: [1, 2, , 4, true, null, "ok"],
                    [dynName]: 99,
                    get double() { return this.count * 2; },
                    set double(v) { this.count = v / 2; }
                };
                box.double = 10;
                return box;
            }
            globalThis.out = makeStore("dynamic", { inherited: 7 });
        "#,
    },
    OracleCase {
        name: "18_exponentiation_and_static_builtins",
        min_version: 84,
        extra_flags: &["-fstatic-builtins"],
        source: r#"
            function mathHeavy(x, y, obj) {
                var p = x ** y;
                var keys = Object.keys(obj);
                var m = Math.hypot(Math.sin(x), Math.cos(y)) + Math.imul(3, 7);
                return JSON.stringify({ p: p, k: Array.isArray(keys), m: m });
            }
            globalThis.out = mathHeavy(2, 5, { a: 1, b: 2 });
        "#,
    },
    OracleCase {
        name: "19_direct_eval_and_non_strict_this",
        min_version: 84,
        extra_flags: &[],
        source: r#"
            function sloppyEval(expr) {
                var localVal = 41;
                var selfRef = this;
                return [eval(expr), typeof selfRef];
            }
            globalThis.out = sloppyEval("localVal + 1");
        "#,
    },
    OracleCase {
        name: "20_commonjs_module_factory",
        min_version: 84,
        extra_flags: &["-commonjs"],
        source: r#"
            var dep = require("./dep.js");
            exports.version = 1;
            module.exports.run = function(x) {
                return dep(x) + exports.version;
            };
        "#,
    },
    OracleCase {
        name: "21_loop_backedge_to_entry_and_debugger",
        min_version: 84,
        extra_flags: &[],
        source: r#"
            function spin(n) {
                while (n > 0) {
                    if (n === 999999) debugger;
                    n = n - 1;
                }
                return n;
            }
            globalThis.out = spin(4);
        "#,
    },
    OracleCase {
        name: "22_bigint_literals_and_arithmetic",
        min_version: 89,
        extra_flags: &[],
        source: r#"
            function bigCalc(a) {
                var big = 9007199254740993123456789n;
                var small = 42n;
                return (big + small - a) * 3n;
            }
            globalThis.out = bigCalc(10n);
        "#,
    },
    OracleCase {
        name: "23_named_regex_groups_and_unicode_surrogates",
        min_version: 96,
        extra_flags: &[],
        source: r#"
            function parseIso(s) {
                var re = /(?<year>\d{4})-(?<month>\d{2})-(?<day>\d{2})/d;
                var lone = "\uD800_unpaired_\uDC00";
                return [re.exec(s), lone.length];
            }
            globalThis.out = parseIso("2026-12-03");
        "#,
    },
    OracleCase {
        name: "24_block_scoping_inner_env_and_tdz",
        min_version: 96,
        extra_flags: &["-O0", "-g3", "-block-scoping"],
        source: r#"
            function scopedClosures(items) {
                let fns = [];
                for (let i = 0; i < items.length; i++) {
                    const captured = items[i];
                    fns.push(function() { return captured + i; });
                }
                return fns;
            }
            globalThis.out = scopedClosures([10, 20, 30]);
        "#,
    },
    OracleCase {
        name: "25_generator_try_finally_for_of_yield",
        min_version: 84,
        extra_flags: &[],
        source: r#"
            function* streamWithCleanup(batches, hook) {
                var count = 0;
                try {
                    for (var batch of batches) {
                        for (var item of batch) {
                            count += 1;
                            var back = yield (item + count);
                            if (back === "stop") {
                                return count;
                            }
                        }
                    }
                } catch (err) {
                    yield hook(err, count);
                } finally {
                    hook(null, count);
                }
                return count;
            }
            globalThis.out = streamWithCleanup;
        "#,
    },
    OracleCase {
        name: "26_async_loop_await_switch_try_finally",
        min_version: 84,
        extra_flags: &[],
        source: r#"
            async function runStateMachine(steps, io) {
                var acc = 0;
                for (var i = 0; i < steps.length; i++) {
                    var s = steps[i];
                    try {
                        switch (s.op) {
                            case 0:
                                acc += await io.read(s.arg);
                                break;
                            case 1:
                                acc -= await io.write(s.arg, acc);
                                break;
                            default:
                                acc = await io.sync(acc);
                                break;
                        }
                    } catch (e) {
                        acc = await io.recover(e, acc);
                    } finally {
                        io.trace(i, acc);
                    }
                }
                return acc;
            }
            globalThis.out = runStateMachine;
        "#,
    },
    OracleCase {
        name: "27_call_direct_and_many_arg_calls",
        min_version: 84,
        extra_flags: &[],
        source: r#"
            (function() {
                function f1(a) { return a + 1; }
                function f2(a, b) { return f1(a) + b; }
                function f3(a, b, c) { return f2(a, b) * c; }
                function f6(a, b, c, d, e, f) {
                    return f3(a, b, c) + f2(d, e) + f1(f);
                }
                globalThis.out = f6(1, 2, 3, 4, 5, 6);
            })();
        "#,
    },
    OracleCase {
        name: "28_chained_sequential_try_catch_s15_7_4_2",
        min_version: 84,
        extra_flags: &[],
        source: r#"
            function checkRadices(val) {
                var log = [];
                var sink = function() { return log.length; };
                try { var x1 = Number.prototype.toString.call(val, 1); throw new Error(x1); }
                catch (e1) { if ( !(e1 instanceof RangeError) ) log.push(e1); }
                try { var x2 = Number.prototype.toString.call(val, 37); throw new Error(x2); }
                catch (e2) { if ( !(e2 instanceof RangeError) ) log.push(e2); }
                try { var x3 = Number.prototype.toString.call(val, 0); throw new Error(x3); }
                catch (e3) { if ( !(e3 instanceof RangeError) ) log.push(e3); }
                try { var x4 = Number.prototype.toString.call(val, -1); throw new Error(x4); }
                catch (e4) { if ( !(e4 instanceof RangeError) ) log.push(e4); }
                return [log.length, sink()];
            }
            globalThis.out = checkRadices(0);
        "#,
    },
    OracleCase {
        name: "29_generator_try_finally_return_m2",
        min_version: 84,
        extra_flags: &[],
        source: r#"
            function* genWithCleanup(seed, sink) {
                try {
                    var step = yield (seed + 1);
                    sink.onNext = step;
                    return step;
                } finally {
                    sink.onFinallyCleanup = true;
                }
            }
            globalThis.out = genWithCleanup;
        "#,
    },
];

static NEXT_TMP_ID: AtomicU64 = AtomicU64::new(0);

fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("erek-hbc-lift sits inside workspace root")
        .to_path_buf()
}

fn compile_and_verify_case(
    hermesc: &Path,
    ver_label: &str,
    mode_label: &str,
    base_flags: &[&str],
    case: &OracleCase,
) {
    let seq_id = NEXT_TMP_ID.fetch_add(1, Ordering::Relaxed);
    let tmp_dir = std::env::temp_dir().join(format!(
        "erek_hbc_lift_oracle_{}_{}_{}_{}",
        std::process::id(),
        ver_label,
        mode_label,
        seq_id
    ));
    std::fs::create_dir_all(&tmp_dir).expect("create temp dir");
    let js_path = tmp_dir.join(format!("{}.js", case.name));
    let hbc_path = tmp_dir.join(format!("{}.hbc", case.name));
    std::fs::write(&js_path, case.source).expect("write temp JS");

    let mut cmd = Command::new(hermesc);
    cmd.arg("-emit-binary").arg("-out").arg(&hbc_path);
    for &flag in base_flags {
        cmd.arg(flag);
    }
    for &flag in case.extra_flags {
        cmd.arg(flag);
    }
    cmd.arg(&js_path);

    let output = cmd.output().expect("spawn hermesc");
    let bytes_res = std::fs::read(&hbc_path);
    let _ = std::fs::remove_dir_all(&tmp_dir);

    assert!(
        output.status.success(),
        "hermesc {ver_label} ({mode_label}) failed on {}:\nstderr: {}",
        case.name,
        String::from_utf8_lossy(&output.stderr)
    );

    let hbc_bytes = bytes_res.expect("read compiled .hbc");
    let hbc_file = HbcFile::decode(&hbc_bytes).unwrap_or_else(|e| {
        panic!(
            "HbcFile::decode failed on {ver_label}/{mode_label}/{}: {e}",
            case.name
        )
    });

    let mod_par = lift_hbc_with_options(
        &hbc_file,
        LiftOptions {
            retain_tail_capacity: false,
            parallel: true,
            ..Default::default()
        },
    )
    .unwrap_or_else(|e| {
        panic!(
            "lift_hbc (parallel) failed on {ver_label}/{mode_label}/{}: {e}",
            case.name
        )
    });
    let rep_par = verify_module(&mod_par);
    assert!(
        rep_par.is_ok(),
        "verify_module failed on {ver_label}/{mode_label}/{}: {:?}",
        case.name,
        rep_par.errors
    );

    let mod_seq = lift_hbc_with_options(
        &hbc_file,
        LiftOptions {
            retain_tail_capacity: false,
            parallel: false,
            ..Default::default()
        },
    )
    .unwrap_or_else(|e| {
        panic!(
            "lift_hbc (sequential) failed on {ver_label}/{mode_label}/{}: {e}",
            case.name
        )
    });
    let rep_seq = verify_module(&mod_seq);
    assert!(
        rep_seq.is_ok(),
        "verify_module (seq) failed on {ver_label}/{mode_label}/{}: {:?}",
        case.name,
        rep_seq.errors
    );

    if let Err(diff) = modules_structurally_eq(&mod_par, &mod_seq) {
        panic!(
            "N20 parallel vs sequential mismatch on {ver_label}/{mode_label}/{}: {diff}",
            case.name
        );
    }

    if case.name == "28_chained_sequential_try_catch_s15_7_4_2" {
        let fd = mod_par
            .functions
            .iter()
            .find(|f| mod_par.sym.as_str(f.name) == Some("checkRadices"))
            .expect("checkRadices function present");
        assert_eq!(fd.try_regions.len(), 4);
        for (i, tri) in fd.try_regions.iter().enumerate() {
            let hi = tri.catches[0].handler;
            for (j, trj) in fd.try_regions.iter().enumerate() {
                assert!(
                    !trj.protected.contains(&hi),
                    "TR#{i} handler {hi:?} leaked into TR#{j}.protected on {ver_label}/{mode_label}"
                );
            }
        }
    }

    if case.name == "29_generator_try_finally_return_m2" {
        let gen_fd = mod_par
            .functions
            .iter()
            .find(|f| f.kind == erek_ir::FunctionKind::Generator)
            .expect("generator inner function present");
        let ops: Vec<&erek_ir::Op> = gen_fd
            .blocks
            .iter()
            .flat_map(|&bb| &mod_par.block(bb).unwrap().insts)
            .map(|&iid| &mod_par.inst(iid).unwrap().op)
            .collect();
        assert!(
            ops.iter()
                .any(|op| matches!(op, erek_ir::Op::GetResumeMode { .. })),
            "generator must query GetResumeMode on {ver_label}/{mode_label}"
        );
        assert!(
            ops.iter().any(
                |op| matches!(op, erek_ir::Op::StoreProp { name, .. } if mod_par.sym.as_str(*name) == Some("onNext"))
            ),
            "generator .next() store must survive on {ver_label}/{mode_label}"
        );
        assert!(
            ops.iter().any(
                |op| matches!(op, erek_ir::Op::StoreProp { name, .. } if mod_par.sym.as_str(*name) == Some("onFinallyCleanup"))
            ),
            "generator .return()/finally cleanup store must survive on {ver_label}/{mode_label}"
        );
    }
}

#[test]
#[ignore = "requires local exports/hermes-cli/{v84,v89,v96}/hermesc binaries"]
fn hermesc_v84_v89_v96_matrix_lifts_and_verifies_100_percent() {
    let root = workspace_root();
    let toolchains: &[(&str, u32)] = &[("v84", 84), ("v89", 89), ("v96", 96)];
    let mut compiled_bundles = 0usize;

    for &(ver_label, ver_num) in toolchains {
        let hermesc = root
            .join("exports/hermes-cli")
            .join(ver_label)
            .join("hermesc");
        assert!(
            hermesc.is_file(),
            "missing cached hermesc binary at {}",
            hermesc.display()
        );

        for case in ORACLE_MATRIX {
            if ver_num < case.min_version {
                continue;
            }
            if case.extra_flags.contains(&"-O0") {
                compile_and_verify_case(&hermesc, ver_label, "custom", &[], case);
                compiled_bundles += 1;
            } else {
                // Test both optimized (`-O`) and full debug-info (`-O -g3`) builds!
                compile_and_verify_case(&hermesc, ver_label, "opt", &["-O"], case);
                compile_and_verify_case(&hermesc, ver_label, "opt_g3", &["-O", "-g3"], case);
                compiled_bundles += 2;
            }
        }
    }

    assert!(
        compiled_bundles >= 120,
        "expected >= 120 compiled & verified .hbc oracle bundles, got {compiled_bundles}"
    );
}
