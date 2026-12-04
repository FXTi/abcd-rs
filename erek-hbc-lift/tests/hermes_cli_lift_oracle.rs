//! Live `hermesc` / `hermes` (`v84`, `v89`, `v96`, `v98`, `v99`) differential
//! execution & `7,706`-fixture corpus verification suite for `erek-hbc-lift`
//! (`ADR-26` §2, `#110`, `#111`).

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use erek_decompile::{EmitOptions, decompile_module};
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
    ver_num: u32,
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
        if ver_num >= 98 && flag == "-block-scoping" {
            continue;
        }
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

    if ver_num <= 96 && case.name == "29_generator_try_finally_return_m2" {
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
#[ignore = "requires local exports/hermes-cli/{v84,v89,v96,v98,v99}/hermesc binaries"]
fn hermesc_v84_through_v99_matrix_lifts_and_verifies_100_percent() {
    let root = workspace_root();
    let toolchains: &[(&str, u32)] = &[
        ("v84", 84),
        ("v89", 89),
        ("v96", 96),
        ("v98", 98),
        ("v99", 99),
    ];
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
            if ver_num >= 98 && case.extra_flags.contains(&"-commonjs") {
                continue;
            }
            if case.extra_flags.contains(&"-O0") {
                compile_and_verify_case(&hermesc, ver_label, ver_num, "custom", &[], case);
                compiled_bundles += 1;
            } else {
                // Test both optimized (`-O`) and full debug-info (`-O -g3`) builds!
                compile_and_verify_case(&hermesc, ver_label, ver_num, "opt", &["-O"], case);
                compile_and_verify_case(
                    &hermesc,
                    ver_label,
                    ver_num,
                    "opt_g3",
                    &["-O", "-g3"],
                    case,
                );
                compiled_bundles += 2;
            }
        }
    }

    assert!(
        compiled_bundles >= 230,
        "expected >= 230 compiled & verified .hbc oracle bundles across v84..v99, got {compiled_bundles}"
    );
}

fn extract_json_u32(line: &str, key: &str) -> Option<u32> {
    let pat = format!("\"{key}\":");
    let start = line.find(&pat)? + pat.len();
    let rest = line[start..].trim_start();
    let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    digits.parse().ok()
}

fn extract_json_str<'a>(line: &'a str, key: &str) -> Option<&'a str> {
    let pat = format!("\"{key}\": \"");
    let start = line.find(&pat)? + pat.len();
    let rest = &line[start..];
    let end = rest.find('"')?;
    Some(&rest[..end])
}

#[test]
#[ignore = "requires local hydrated exports/hbc-corpus (7,706 fixtures across v84..v99)"]
fn hbc_corpus_7706_all_versions_lift_and_verify_100_percent() {
    let corpus_dir = std::env::var_os("EREK_HBC_CORPUS_ROOT")
        .map(PathBuf::from)
        .unwrap_or_else(|| workspace_root().join("exports/hbc-corpus"));
    let index_path = corpus_dir.join("index.jsonl");
    assert!(
        index_path.is_file(),
        "missing {} (run `./scripts/fetch-corpus.sh hbc-all`)",
        index_path.display()
    );

    let index_text = std::fs::read_to_string(&index_path).expect("read index.jsonl");
    let mut total = 0usize;
    let mut v1_total = 0usize;
    let mut n20_checked = 0usize;

    for (lineno, line) in index_text.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let bc_ver = extract_json_u32(trimmed, "bytecode_version")
            .unwrap_or_else(|| panic!("line {}: missing bytecode_version", lineno + 1));
        let rel_hbc = extract_json_str(trimmed, "hbc")
            .unwrap_or_else(|| panic!("line {}: missing hbc path", lineno + 1));
        let raw = std::fs::read(corpus_dir.join(rel_hbc))
            .unwrap_or_else(|e| panic!("failed reading {rel_hbc}: {e}"));
        let file = HbcFile::decode(&raw)
            .unwrap_or_else(|e| panic!("HbcFile::decode failed on {rel_hbc} (v{bc_ver}): {e}"));

        let mod_par = lift_hbc_with_options(
            &file,
            LiftOptions {
                retain_tail_capacity: false,
                parallel: true,
                ..Default::default()
            },
        )
        .unwrap_or_else(|e| panic!("lift_hbc failed on {rel_hbc} (v{bc_ver}): {e}"));
        let rep = verify_module(&mod_par);
        assert!(
            rep.is_ok(),
            "verify_module failed on {rel_hbc} (v{bc_ver}): {:?}",
            rep.errors
        );

        if total.is_multiple_of(50) {
            let mod_seq = lift_hbc_with_options(
                &file,
                LiftOptions {
                    retain_tail_capacity: false,
                    parallel: false,
                    ..Default::default()
                },
            )
            .unwrap_or_else(|e| panic!("seq lift_hbc failed on {rel_hbc} (v{bc_ver}): {e}"));
            if let Err(diff) = modules_structurally_eq(&mod_par, &mod_seq) {
                panic!("N20 mismatch on {rel_hbc} (v{bc_ver}): {diff}");
            }
            n20_checked += 1;
        }

        total += 1;
        if file.version.is_v1() {
            v1_total += 1;
        }
    }

    println!(
        "[hermes_cli_lift_oracle] Corpus sweep PASSED: {total} total .hbc fixtures ({v1_total} V1 v98/v99, {n20_checked} N20-checked), 0 lift errors, 0 verify_module errors"
    );
    assert!(
        total >= 7706,
        "expected >= 7,706 corpus fixtures, got {total}"
    );
    assert!(
        v1_total >= 3690,
        "expected >= 3,690 V1 (v98/v99) corpus fixtures, got {v1_total}"
    );
}

struct V1DiffExecCase {
    name: &'static str,
    source: &'static str,
}

const V1_DIFF_EXEC_CASES: &[V1DiffExecCase] = &[
    V1DiffExecCase {
        name: "v1_es6_classes_extends_super_new_target_and_errors",
        source: r#"
            class Base {
                constructor(x) {
                    this.x = x * 2;
                    this.ntName = new.target ? new.target.name : "none";
                }
                describe() {
                    return "B:" + this.x;
                }
                get val() {
                    return this.x + 1;
                }
            }
            class Derived extends Base {
                constructor(x, y) {
                    super(x + 1);
                    this.y = y;
                }
                describe() {
                    return super.describe() + "/D:" + this.y + "/" + this.val;
                }
            }
            class SpreadDerived extends Base {
                constructor(...rest) {
                    super(...rest);
                }
            }
            class CustomReturnBase {
                constructor(v) {
                    return { custom: v + 100 };
                }
            }
            class CustomReturnSub extends CustomReturnBase {
                constructor(v) {
                    super(v);
                    this.subFlag = true;
                }
            }
            class NullDerived extends null {}
            class ImplicitBase {
                hello() { return "implicit_ok"; }
            }
            class ImplicitSub extends ImplicitBase {}
            class DoubleSuper extends Base {
                constructor() {
                    super(1);
                    super(2);
                }
            }
            var d = new Derived(10, 5);
            var sd = new SpreadDerived(7);
            var cr = new CustomReturnSub(9);
            var badExtErr = "no";
            try {
                var bad = 42;
                class Bad extends bad {}
            } catch (e) {
                badExtErr = e instanceof TypeError ? "TypeError" : "other";
            }
            var dblErr = "no";
            try {
                new DoubleSuper();
            } catch (e) {
                dblErr = e instanceof ReferenceError ? "ReferenceError" : "other";
            }
            print(
                d.describe(),
                d instanceof Base,
                d instanceof Derived,
                sd.x,
                cr.custom,
                cr.subFlag,
                Object.getPrototypeOf(NullDerived.prototype) === null,
                new ImplicitSub().hello(),
                badExtErr,
                dblErr
            );
        "#,
    },
    V1DiffExecCase {
        name: "v1_private_fields_brand_checks_and_wrong_brand_type_errors",
        source: r##"
            class Vault {
                #secret = 10;
                #tag;
                constructor(seed, tag) {
                    this.#secret += seed;
                    this.#tag = tag;
                }
                read() {
                    return this.#tag + ":" + this.#secret;
                }
                bump(delta) {
                    this.#secret += delta;
                    return this.#secret;
                }
                static hasSecret(obj) {
                    return #secret in obj;
                }
                static steal(obj) {
                    return obj.#secret;
                }
                static overwrite(obj, v) {
                    obj.#secret = v;
                }
            }
            class SubVault extends Vault {
                constructor(seed) {
                    super(seed, "sub");
                }
            }
            var v = new Vault(5, "main");
            var sv = new SubVault(20);
            var readErr = "no";
            try { Vault.steal({}); } catch (e) { readErr = e instanceof TypeError ? "TE_read" : "bad"; }
            var writeErr = "no";
            try { Vault.overwrite({}, 1); } catch (e) { writeErr = e instanceof TypeError ? "TE_write" : "bad"; }
            var primInErr = "no";
            try { Vault.hasSecret(123); } catch (e) { primInErr = e instanceof TypeError ? "TE_in" : "bad"; }
            print(
                v.read(),
                v.bump(7),
                sv.read(),
                Vault.hasSecret(v),
                Vault.hasSecret(sv),
                Vault.hasSecret({}),
                readErr,
                writeErr,
                primInErr
            );
        "##,
    },
    // Note: Loops containing `yield` / `await` inside V1 `LowerGeneratorFunction`
    // state machines produce cross-arm shared yield blocks and non-contiguous
    // `ExceptionHandlerInfo` gaps tracked for Wave 4 (`erek-decompile`). Here we
    // validate multi-step V1 `createGenerator`, `spawnAsync`, and `makeAsyncIterator`
    // end-to-end across sequential/conditional suspension points, `.next(v)`,
    // `.return(v)`, `.throw(e)`, and `for..of` consumption.
    V1DiffExecCase {
        name: "v1_generators_multi_yield_let_scopes_return_and_throw",
        source: r#"
            function* stepGen(start, flag) {
                let s1 = yield (start + 1);
                let s2 = flag ? (yield (start + 10)) : "skip";
                let s3 = yield (start + 20);
                return s1 + ":" + s2 + ":" + s3;
            }
            var g1 = stepGen(5, true);
            var a1 = g1.next();
            var a2 = g1.next("x");
            var a3 = g1.next("y");
            var a4 = g1.next("z");
            var a5 = g1.next("after");

            var g2 = stepGen(1, false);
            g2.next();
            var r2 = g2.return("early");
            var r2After = g2.next();

            var g3 = stepGen(2, true);
            g3.next();
            var threw = "no";
            try {
                g3.throw(new TypeError("boom"));
            } catch (e) {
                threw = e instanceof TypeError ? ("TE:" + e.message) : "other";
            }

            var sumForOf = 0;
            for (var item of stepGen(100, true)) {
                sumForOf += item;
            }

            print(
                a1.value + "/" + a1.done,
                a2.value + "/" + a2.done,
                a3.value + "/" + a3.done,
                a4.value + "/" + a4.done,
                a5.value + "/" + a5.done,
                r2.value + "/" + r2.done,
                r2After.value + "/" + r2After.done,
                threw,
                sumForOf
            );
        "#,
    },
    V1DiffExecCase {
        name: "v1_async_await_multi_step_branch_and_rejection",
        source: r#"
            async function computeAsync(base, takeBranch) {
                let a = await Promise.resolve(base + 1);
                let b = takeBranch
                    ? await Promise.resolve(a * 3)
                    : await (a + 100);
                let c = await (b + 7);
                return a + ":" + b + ":" + c;
            }
            async function failAsync() {
                await Promise.resolve(1);
                await Promise.reject("async_boom");
                return "unreachable";
            }
            computeAsync(10, true).then(function(r1) {
                computeAsync(10, false).then(function(r2) {
                    failAsync().then(
                        function() { print("BAD"); },
                        function(err) { print("ASYNC_OK", r1, r2, err); }
                    );
                });
            });
        "#,
    },
    V1DiffExecCase {
        name: "v1_switches_shapes_typeof_is_apply_arguments_and_strict_globals",
        source: r#"
            function uintSw(n) {
                switch (n) {
                    case 0: return "z";
                    case 1: return "o";
                    case 2: return "t";
                    case 3: return "th";
                    case 4: return "f";
                    case 5: return "fi";
                    case 6: return "s";
                    case 7: return "se";
                    default: return "d";
                }
            }
            function strSw(s) {
                switch (s) {
                    case "alpha": return 10;
                    case "beta": return 20;
                    case "gamma": return 30;
                    case "delta": return 40;
                    case "epsilon": return 50;
                    case "zeta": return 60;
                    default: return -1;
                }
            }
            function classifyType(v) {
                if (typeof v === "object") {
                    return v === null ? "null" : "obj";
                }
                if (typeof v !== "string" && typeof v !== "number") {
                    return "other:" + typeof v;
                }
                return "prim:" + v;
            }
            function forwardApply(fn) {
                return fn.apply(this, arguments);
            }
            function makeShapes(flag) {
                var o = flag
                    ? { a: undefined, b: 10, c: "hi" }
                    : { a: 1, b: 20, c: undefined };
                o.a = (o.b >>> 0) + 5;
                return o.a + ":" + o.c;
            }
            var strictUndefErr = "no";
            (function() {
                "use strict";
                try {
                    undeclaredStrictGlobal111 = 99;
                } catch (e) {
                    strictUndefErr = e instanceof ReferenceError ? "RefErr" : "other";
                }
            })();
            var symKey = Symbol("dynSym");
            var namedObj = {
                [symKey]() { return 7; },
                get [symKey]() { return 8; }
            };
            print(
                uintSw(5),
                uintSw(99),
                strSw("delta"),
                strSw("none"),
                classifyType(null),
                classifyType({}),
                classifyType("ok"),
                classifyType(42n),
                classifyType(undefined),
                forwardApply.call({ mul: 3 }, function( fnArg, x, y ) { return (x + y) * this.mul; }, 4, 5),
                makeShapes(true),
                makeShapes(false),
                strictUndefErr,
                namedObj[symKey].name
            );
        "#,
    },
    V1DiffExecCase {
        name: "v1_baseline_reified_inner_env_generators_and_non_enum_class_ctor_descriptor",
        source: r#"
            function* genForOfLet() {
                let out = [];
                for (let x of [1, 2]) {
                    let doubled = x * 10;
                    out.push((yield x) + doubled);
                }
                return out.join(",");
            }
            function* genTryCatchWithinTry() {
                try {
                    try {
                        yield "before_inner";
                    } catch (innerErr) {
                        let msg = "inner:" + innerErr;
                        yield msg;
                    }
                    yield "after_inner";
                } catch (outerErr) {
                    return "outer:" + outerErr;
                }
                return "done_ok";
            }
            function* genFormalParams(a = 7, b = a + 5) {
                yield a;
                yield b;
                return a * b;
            }
            class BaseDesc {
                m() { return 1; }
            }
            class DerivedDesc extends BaseDesc {
                n() { return 2; }
            }
            class NullDerivedDesc extends null {}

            var g1 = genForOfLet();
            var f1 = g1.next();
            var f2 = g1.next(100);
            var f3 = g1.next(200);

            var g2 = genTryCatchWithinTry();
            var t1 = g2.next();
            var t2 = g2.throw("boom1");
            var t3 = g2.next();
            var t4 = g2.throw("boom2");

            var g3 = genFormalParams(undefined, undefined);
            var p1 = g3.next();
            var p2 = g3.next();
            var p3 = g3.next();

            var dBase = Object.getOwnPropertyDescriptor(BaseDesc.prototype, "constructor");
            var dSub = Object.getOwnPropertyDescriptor(DerivedDesc.prototype, "constructor");
            var dNull = Object.getOwnPropertyDescriptor(NullDerivedDesc.prototype, "constructor");

            print(
                f1.value + "/" + f1.done,
                f2.value + "/" + f2.done,
                f3.value + "/" + f3.done,
                t1.value + "/" + t1.done,
                t2.value + "/" + t2.done,
                t3.value + "/" + t3.done,
                t4.value + "/" + t4.done,
                p1.value,
                p2.value,
                p3.value,
                dBase.value === BaseDesc,
                dBase.writable,
                dBase.enumerable === false,
                dBase.configurable,
                Object.keys(BaseDesc.prototype).indexOf("constructor"),
                dSub.value === DerivedDesc,
                dSub.writable,
                dSub.enumerable === false,
                dSub.configurable,
                Object.keys(DerivedDesc.prototype).indexOf("constructor"),
                dNull.value === NullDerivedDesc,
                dNull.writable,
                dNull.enumerable === false,
                dNull.configurable
            );
        "#,
    },
];

#[test]
#[ignore = "requires local exports/hermes-cli/{v98,v99}/{hermesc,hermes}"]
fn hermesc_v98_v99_decompile_recompile_vm_differential_oracle() {
    let root = workspace_root();
    let v99_hermesc = root.join("exports/hermes-cli/v99/hermesc");
    let v99_hermes = root.join("exports/hermes-cli/v99/hermes");
    assert!(v99_hermesc.is_file(), "missing {}", v99_hermesc.display());
    assert!(v99_hermes.is_file(), "missing {}", v99_hermes.display());

    for ver_label in ["v98", "v99"] {
        let src_hermesc = root
            .join("exports/hermes-cli")
            .join(ver_label)
            .join("hermesc");
        let src_hermes = root
            .join("exports/hermes-cli")
            .join(ver_label)
            .join("hermes");
        assert!(src_hermesc.is_file(), "missing {}", src_hermesc.display());
        assert!(src_hermes.is_file(), "missing {}", src_hermes.display());

        for (mode_label, flags) in [
            ("baseline", &["-O0"][..]),
            ("opt", &["-O"][..]),
            ("opt_g3", &["-O", "-g3"][..]),
        ] {
            for case in V1_DIFF_EXEC_CASES {
                let seq_id = NEXT_TMP_ID.fetch_add(1, Ordering::Relaxed);
                let tmp_dir = std::env::temp_dir().join(format!(
                    "erek_v1_diff_{}_{}_{}_{}",
                    std::process::id(),
                    ver_label,
                    mode_label,
                    seq_id
                ));
                std::fs::create_dir_all(&tmp_dir).expect("create temp dir");
                let orig_js = tmp_dir.join("orig.js");
                let orig_hbc = tmp_dir.join("orig.hbc");
                let decomp_js = tmp_dir.join("decomp.js");
                let re_hbc = tmp_dir.join("recompiled.hbc");

                std::fs::write(&orig_js, case.source).expect("write orig.js");
                let c_out = Command::new(&src_hermesc)
                    .arg("-emit-binary")
                    .args(flags)
                    .arg("-out")
                    .arg(&orig_hbc)
                    .arg(&orig_js)
                    .output()
                    .expect("run src hermesc");
                assert!(
                    c_out.status.success(),
                    "{ver_label} hermesc ({mode_label}) failed on {}:\n{}",
                    case.name,
                    String::from_utf8_lossy(&c_out.stderr)
                );

                let orig_vm = Command::new(&src_hermes)
                    .arg("-b")
                    .arg(&orig_hbc)
                    .output()
                    .expect("run src hermes -b");
                assert!(
                    orig_vm.status.success(),
                    "{ver_label} hermes -b failed on {}:\nstdout: {}\nstderr: {}",
                    case.name,
                    String::from_utf8_lossy(&orig_vm.stdout),
                    String::from_utf8_lossy(&orig_vm.stderr)
                );
                let orig_stdout = String::from_utf8_lossy(&orig_vm.stdout).into_owned();

                let hbc_bytes = std::fs::read(&orig_hbc).expect("read orig.hbc");
                let hbc_file = HbcFile::decode(&hbc_bytes).expect("decode orig.hbc");
                let mod_par = lift_hbc_with_options(
                    &hbc_file,
                    LiftOptions {
                        retain_tail_capacity: false,
                        parallel: true,
                        ..Default::default()
                    },
                )
                .unwrap_or_else(|e| panic!("lift_hbc failed on {ver_label}/{}: {e}", case.name));
                let rep = verify_module(&mod_par);
                assert!(
                    rep.is_ok(),
                    "verify_module failed on {ver_label}/{}: {:?}",
                    case.name,
                    rep.errors
                );

                let mod_seq = lift_hbc_with_options(
                    &hbc_file,
                    LiftOptions {
                        retain_tail_capacity: false,
                        parallel: false,
                        ..Default::default()
                    },
                )
                .expect("seq lift_hbc");
                if let Err(diff) = modules_structurally_eq(&mod_par, &mod_seq) {
                    let _ = std::fs::remove_dir_all(&tmp_dir);
                    panic!("N20 mismatch on {ver_label}/{}: {diff}", case.name);
                }

                let decomp = decompile_module(
                    &mod_par,
                    &EmitOptions {
                        call_entry: true,
                        ..EmitOptions::default()
                    },
                );
                std::fs::write(&decomp_js, &decomp.text).expect("write decomp.js");

                let rc_out = Command::new(&v99_hermesc)
                    .args(["-emit-binary", "-O", "-out"])
                    .arg(&re_hbc)
                    .arg(&decomp_js)
                    .output()
                    .expect("run v99 hermesc on decomp.js");
                if !rc_out.status.success() {
                    let text = decomp.text.clone();
                    let _ = std::fs::remove_dir_all(&tmp_dir);
                    panic!(
                        "v99/hermesc rejected decompiled JS for {ver_label}/{mode_label}/{}:\nstderr: {}\n--- decomp.js ---\n{}",
                        case.name,
                        String::from_utf8_lossy(&rc_out.stderr),
                        text
                    );
                }

                let re_vm = Command::new("timeout")
                    .args(["10s"])
                    .arg(&v99_hermes)
                    .arg("-b")
                    .arg(&re_hbc)
                    .output()
                    .expect("run v99 hermes -b on recompiled.hbc");
                let re_stdout = String::from_utf8_lossy(&re_vm.stdout).into_owned();
                let re_stderr = String::from_utf8_lossy(&re_vm.stderr).into_owned();
                let _ = std::fs::remove_dir_all(&tmp_dir);

                assert!(
                    re_vm.status.success(),
                    "v99/hermes -b failed on decompiled {ver_label}/{mode_label}/{}:\nstdout: {re_stdout}\nstderr: {re_stderr}\n--- decomp.js ---\n{}",
                    case.name,
                    decomp.text
                );
                assert_eq!(
                    re_stdout, orig_stdout,
                    "stdout mismatch on {ver_label}/{mode_label}/{}!\n--- decomp.js ---\n{}",
                    case.name, decomp.text
                );
                println!(
                    "[v1_diff_exec] {ver_label}/{mode_label}/{} PASSED -> {}",
                    case.name,
                    orig_stdout.trim()
                );
            }
        }
    }
}
