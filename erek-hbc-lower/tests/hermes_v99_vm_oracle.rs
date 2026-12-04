//! Host-native live Meta Hermes `v99` VM + `hbcdump` + `7,706`-fixture corpus oracle (`#111`).
//!
//! Run via:
//! `./scripts/run-capped.sh cargo test -p erek-hbc-lower --test hermes_v99_vm_oracle --release -- --ignored --nocapture`

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use erek_hbc_file::{HbcFile, HbcVersion};
use erek_hbc_lift::lift_hbc;
use erek_hbc_lower::{LowerError, lower_to_hbc_v99};
use erek_ir::verify::verify_module;
use erek_opt::optimize_module;

static NEXT_TMP_ID: AtomicU64 = AtomicU64::new(1);

fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("workspace root")
        .to_path_buf()
}

fn make_temp_path(tag: &str, ext: &str) -> PathBuf {
    let id = NEXT_TMP_ID.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    std::env::temp_dir().join(format!("erek_hbc_lower_{pid}_{tag}_{id}.{ext}"))
}

struct CmdOut {
    exit_code: i32,
    stdout: String,
    stderr: String,
    timed_out: bool,
}

fn run_with_timeout(mut cmd: Command, timeout: Duration) -> CmdOut {
    use std::io::Read;

    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = match cmd.spawn() {
        Ok(c) => c,
        Err(e) => {
            return CmdOut {
                exit_code: -1,
                stdout: String::new(),
                stderr: format!("spawn error: {e}"),
                timed_out: false,
            };
        }
    };
    let mut out_pipe = child.stdout.take().expect("stdout pipe");
    let mut err_pipe = child.stderr.take().expect("stderr pipe");

    std::thread::scope(|s| {
        let out_h = s.spawn(move || {
            let mut buf = Vec::new();
            let _ = out_pipe.read_to_end(&mut buf);
            String::from_utf8_lossy(&buf).into_owned()
        });
        let err_h = s.spawn(move || {
            let mut buf = Vec::new();
            let _ = err_pipe.read_to_end(&mut buf);
            String::from_utf8_lossy(&buf).into_owned()
        });

        let deadline = Instant::now() + timeout;
        let (exit_code, timed_out) = loop {
            match child.try_wait() {
                Ok(Some(st)) => break (st.code().unwrap_or(-1), false),
                Ok(None) => {
                    if Instant::now() >= deadline {
                        let _ = child.kill();
                        let _ = child.wait();
                        break (-1, true);
                    }
                    std::thread::sleep(Duration::from_millis(2));
                }
                Err(_) => {
                    let _ = child.kill();
                    let _ = child.wait();
                    break (-1, false);
                }
            }
        };

        let stdout = out_h.join().unwrap_or_default();
        let stderr = if timed_out {
            "timeout".to_owned()
        } else {
            err_h.join().unwrap_or_default()
        };
        CmdOut {
            exit_code,
            stdout,
            stderr,
            timed_out,
        }
    })
}

fn rewrite_hbc_bytes_to_v99(input_bytes: &[u8], run_opt: bool) -> Result<Vec<u8>, String> {
    let decoded = HbcFile::decode(input_bytes).map_err(|e| format!("decode input: {e}"))?;
    let mut module = lift_hbc(&decoded).map_err(|e| format!("lift_hbc: {e}"))?;
    let rep1 = verify_module(&module);
    if !rep1.is_ok() {
        return Err(format!("verify lifted: {:?}", rep1.errors));
    }
    if run_opt {
        let _ = optimize_module(&mut module);
        let rep2 = verify_module(&module);
        if !rep2.is_ok() {
            return Err(format!("verify optimized: {:?}", rep2.errors));
        }
    }
    let out_bytes = match lower_to_hbc_v99(&module) {
        Ok(b) => b,
        Err(LowerError::UnsupportedInstruction { func, message }) => {
            return Err(format!("unsupported({func:?}): {message}"));
        }
        Err(e) => return Err(format!("lower_to_hbc_v99: {e}")),
    };
    let redecoded = HbcFile::decode(&out_bytes).map_err(|e| format!("redecode v99: {e}"))?;
    if redecoded.version != HbcVersion::V99 {
        return Err(format!("expected V99, got {:?}", redecoded.version));
    }
    Ok(out_bytes)
}

fn assert_hbcdump_v99_clean(root: &Path, hbc_path: &Path, context: &str) {
    let hbcdump = root.join("exports/hermes-cli/v99/hbcdump");
    let mut cmd = Command::new(&hbcdump);
    cmd.arg("-c").arg("disassemble;quit").arg(hbc_path);
    let out = run_with_timeout(cmd, Duration::from_secs(10));
    assert!(
        !out.timed_out && out.exit_code == 0,
        "v99 hbcdump failed on {context}: exit={} stderr={}",
        out.exit_code,
        out.stderr
    );
}
fn build_high_reg_and_call_long_js() -> String {
    let mut s = String::from("function sumMany() {\n  var acc = 0;\n");
    s.push_str("  for (var i = 0; i < arguments.length; i++) { acc += arguments[i]; }\n");
    s.push_str("  return acc;\n}\nfunction stressFrame(seed) {\n");
    for i in 0..310 {
        s.push_str(&format!("  var v{i} = seed + {i};\n"));
    }
    s.push_str("  var argsSum = sumMany(");
    for i in 0..265 {
        if i > 0 {
            s.push_str(", ");
        }
        s.push_str(&format!("v{}", i % 310));
    }
    s.push_str(");\n  var liveTail = ");
    for i in (290..310).step_by(2) {
        if i > 290 {
            s.push_str(" + ");
        }
        s.push_str(&format!("v{i}"));
    }
    s.push_str(";\n  return argsSum + liveTail;\n}\nprint(stressFrame(3));\n");
    s
}

#[test]
#[ignore = "requires hydrated exports/hermes-cli and exports/hbc-corpus (./scripts/fetch-corpus.sh hbc-all)"]
fn hermesc_multi_version_rewrite_to_v99_vm_and_hbcdump_parity() {
    let root = workspace_root();
    let hermes_v99 = root.join("exports/hermes-cli/v99/hermes");
    assert!(
        hermes_v99.exists(),
        "missing {}; run ./scripts/fetch-corpus.sh hbc-all",
        hermes_v99.display()
    );

    let high_reg_js = build_high_reg_and_call_long_js();
    let cases: Vec<(&str, &str, bool)> = vec![
        (
            "arith_cmp_exp",
            r#"
            function calc(a, b) {
              var x = (a + b) * (a - b) + (2 ** 10);
              var y = (~a ^ (b << 2)) + (a >>> 1) - (b >> 1);
              return [x, y, typeof a, !0, void a === undefined, -0 === 0, NaN !== NaN].join(",");
            }
            print(calc(17, 5));
            "#,
            false,
        ),
        (
            "closures_scopes",
            r#"
            function makeCounter(init) {
              var n = init;
              return {
                inc: function(d) { n += d; return n; },
                nested: function() {
                  var k = 100;
                  return (function() { return n + k; })();
                }
              };
            }
            var c = makeCounter(10);
            print(c.inc(5), c.inc(7), c.nested());
            "#,
            false,
        ),
        (
            "objects_arrays_spread_proto",
            r#"
            var base = { p: 99 };
            var o = { __proto__: base, a: 1, get g() { return this.a + this.p; }, set s(v) { this.a = v * 2; } };
            o.s = 6;
            var arr = [10, , 30, ...[40, 50]];
            var copy = { ...o, extra: arr.length + (1 in arr ? 100 : 0) };
            print(o.g, copy.a, copy.extra, arr[0], arr[1], arr[3]);
            "#,
            false,
        ),
        (
            "for_in_delete_and_null",
            r#"
            var obj = { a: 1, b: 2, c: 3, d: 4 };
            var seen = [];
            for (var k in obj) {
              seen.push(k);
              if (k === "a") delete obj.c;
            }
            for (var z in null) { seen.push(z); }
            for (var u in undefined) { seen.push(u); }
            print(seen.join(","));
            "#,
            false,
        ),
        (
            "for_of_iterator_close",
            r#"
            var closed = 0;
            var iterable = {};
            iterable[Symbol.iterator] = function() {
              var i = 0;
              return {
                next: function() { i++; return { value: i * 10, done: i > 4 }; },
                return: function() { closed++; return { value: undefined, done: true }; }
              };
            };
            var sum = 0;
            for (var v of iterable) {
              sum += v;
              if (v === 20) break;
            }
            print(sum, closed);
            "#,
            false,
        ),
        (
            "switches_uint_string_sparse",
            r#"
            function ui(x) {
              switch (x) {
                case 0: return "z";
                case 1: return "o";
                case 2: return "t";
                case 3: return "th";
                case 5: return "fv";
                default: return "d";
              }
            }
            function ss(s) {
              switch (s) {
                case "aa": return 1;
                case "bb": return 2;
                case "cc": return 3;
                case "dd": return 4;
                case "ee": return 5;
                case "ff": return 6;
                case "gg": return 7;
                case "hh": return 8;
                case "ii": return 9;
                case "jj": return 10;
                default: return -1;
              }
            }
            print(ui(0), ui(3), ui(4), ui(5), ss("aa"), ss("gg"), ss("zz"));
            "#,
            false,
        ),
        (
            "try_catch_finally_phi",
            r#"
            function run(flag) {
              var state = 1;
              var log = [];
              try {
                state = 2;
                if (flag === 1) throw new Error("boom");
                state = 3;
              } catch (e) {
                log.push(e.message + ":" + state);
                state = 4;
              } finally {
                log.push("fin:" + state);
              }
              return log.join("|");
            }
            print(run(0), run(1));
            "#,
            false,
        ),
        (
            "regexp_and_templates",
            r#"
            function tag(strings, a, b) {
              return strings[0] + "[" + a + "]" + strings.raw[1] + "[" + b + "]";
            }
            var m = /^(\d+)-([a-z]+)$/i.exec("42-AbC");
            print(m[1], m[2], /foo/gi.flags, tag`x=${1}\ny=${2}`);
            "#,
            false,
        ),
        (
            "generators_yield_star_return_throw",
            r#"
            function* inner() {
              yield 10;
              yield 20;
              return 30;
            }
            function* outer(x) {
              var r = yield (x + 1);
              var s = yield* inner();
              try {
                yield (r + s);
              } finally {
                yield 999;
              }
            }
            var g = outer(4);
            var out = [
              g.next().value,
              g.next(100).value,
              g.next().value,
              g.next().value,
              g.return(777).value,
              g.next().value,
              Object.prototype.toString.call(outer)
            ];
            print(out.join(","));
            "#,
            false,
        ),
        (
            "async_await_promise",
            r#"
            async function step(v) {
              return await Promise.resolve(v * 3);
            }
            async function main() {
              var a = await step(4);
              var caught = "none";
              try {
                await Promise.reject("bad");
              } catch (e) {
                caught = e;
              }
              print(a, caught, Object.prototype.toString.call(main));
            }
            main();
            "#,
            false,
        ),
        ("high_regs_and_265_args", &high_reg_js, false),
        (
            "v1_es6_classes_private_super",
            r#"
            class Base {
              #secret = 10;
              constructor(v) { this.#secret = v; }
              read() { return #secret in this ? this.#secret : -1; }
              bump(d) { this.#secret += d; return this.#secret; }
              static has(o) { return #secret in o; }
              static tag() { return "B"; }
            }
            class Sub extends Base {
              constructor(v) { super(v * 2); }
              read() { return super.read() + 1; }
            }
            var s = new Sub(7);
            print(s.read(), s.bump(5), Sub.tag(), Base.has(s), Base.has({}));
            "#,
            true,
        ),
    ];

    let versions = ["v84", "v89", "v96", "v98", "v99"];
    let mut total_checked = 0usize;

    for (name, js_src, v1_only) in &cases {
        let js_path = make_temp_path(name, "js");
        fs::write(&js_path, js_src).expect("write js");

        let mut base_cmd = Command::new(&hermes_v99);
        base_cmd.arg(&js_path);
        let expected = run_with_timeout(base_cmd, Duration::from_secs(10));
        assert!(
            !expected.timed_out && expected.exit_code == 0,
            "baseline v99 hermes failed on {name}: {}",
            expected.stderr
        );

        for ver in versions {
            if *v1_only && ver != "v98" && ver != "v99" {
                continue;
            }
            let hermesc = root.join(format!("exports/hermes-cli/{ver}/hermesc"));
            if !hermesc.exists() {
                continue;
            }
            for opt_flag in ["-O0", "-O"] {
                let in_hbc = make_temp_path(&format!("{name}_{ver}_{opt_flag}_in"), "hbc");
                let mut c_cmd = Command::new(&hermesc);
                c_cmd
                    .arg(opt_flag)
                    .arg("-g")
                    .arg("-emit-binary")
                    .arg("-out")
                    .arg(&in_hbc)
                    .arg(&js_path);
                let c_out = run_with_timeout(c_cmd, Duration::from_secs(10));
                if c_out.exit_code != 0 {
                    let _ = fs::remove_file(&in_hbc);
                    continue;
                }
                let raw_in = fs::read(&in_hbc).expect("read compiled hbc");
                let _ = fs::remove_file(&in_hbc);

                for run_opt in [false, true] {
                    let ctx = format!("{name} ({ver} {opt_flag} opt={run_opt})");
                    let out_bytes = rewrite_hbc_bytes_to_v99(&raw_in, run_opt)
                        .unwrap_or_else(|e| panic!("rewrite failed on {ctx}: {e}"));
                    let out_hbc = make_temp_path(&format!("{name}_{ver}_out"), "hbc");
                    fs::write(&out_hbc, &out_bytes).expect("write out hbc");

                    assert_hbcdump_v99_clean(&root, &out_hbc, &ctx);

                    let mut vm_cmd = Command::new(&hermes_v99);
                    vm_cmd.arg("-b").arg(&out_hbc);
                    let actual = run_with_timeout(vm_cmd, Duration::from_secs(10));
                    if actual.timed_out
                        || actual.exit_code != expected.exit_code
                        || actual.stdout != expected.stdout
                    {
                        let mut dcmd = Command::new(root.join("exports/hermes-cli/v99/hbcdump"));
                        dcmd.arg("-c").arg("disassemble;quit").arg(&out_hbc);
                        let dout = run_with_timeout(dcmd, Duration::from_secs(10));
                        let _ = fs::remove_file(&out_hbc);
                        panic!(
                            "VM mismatch on {ctx}: got exit={} stdout={:?} stderr={}\n--- HBCDUMP ---\n{}",
                            actual.exit_code, actual.stdout, actual.stderr, dout.stdout
                        );
                    }
                    let _ = fs::remove_file(&out_hbc);
                    total_checked += 1;
                }
            }
        }
        let _ = fs::remove_file(&js_path);
    }

    assert!(
        total_checked >= 80,
        "expected >= 80 cross-version rewrite runs, got {total_checked}"
    );
}
#[test]
#[ignore = "requires hydrated exports/hermes-cli (./scripts/fetch-corpus.sh hbc-all)"]
fn hermesc_commonjs_multi_module_rewrite_v99_parity() {
    let root = workspace_root();
    let hermesc_v96 = root.join("exports/hermes-cli/v96/hermesc");
    let hermes_v96 = root.join("exports/hermes-cli/v96/hermes");
    let hermes_v99 = root.join("exports/hermes-cli/v99/hermes");
    assert!(hermesc_v96.exists() && hermes_v96.exists() && hermes_v99.exists());

    let dir = std::env::temp_dir().join(format!(
        "erek_cjs_v99_{}_{}",
        std::process::id(),
        NEXT_TMP_ID.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir_all(&dir).expect("mkdir cjs");
    let main_js = dir.join("index.js");
    let math_js = dir.join("math_helper.js");
    fs::write(
        &math_js,
        "exports.triple = function(x) { return x * 3 + 1; };\n",
    )
    .expect("write math_helper.js");
    fs::write(
        &main_js,
        "var m = require('./math_helper.js');\nprint('cjs=' + m.triple(13));\n",
    )
    .expect("write index.js");

    let orig_hbc = dir.join("orig.hbc");
    let mut c_cmd = Command::new(&hermesc_v96);
    c_cmd
        .current_dir(&dir)
        .arg("-commonjs")
        .arg("-emit-binary")
        .arg("-out")
        .arg(&orig_hbc)
        .arg("index.js")
        .arg("math_helper.js");
    let c_out = run_with_timeout(c_cmd, Duration::from_secs(10));
    assert_eq!(
        c_out.exit_code, 0,
        "hermesc -commonjs failed: {}",
        c_out.stderr
    );

    let mut base_vm = Command::new(&hermes_v96);
    base_vm.arg("-b").arg(&orig_hbc);
    let expected = run_with_timeout(base_vm, Duration::from_secs(10));
    assert_eq!(
        expected.exit_code, 0,
        "orig cjs vm failed: {}",
        expected.stderr
    );

    let in_bytes = fs::read(&orig_hbc).expect("read orig cjs hbc");
    let rewritten = rewrite_hbc_bytes_to_v99(&in_bytes, true).expect("rewrite cjs");
    let out_hbc = dir.join("rewritten.hbc");
    fs::write(&out_hbc, &rewritten).expect("write rewritten cjs");

    assert_hbcdump_v99_clean(&root, &out_hbc, "commonjs_v99");

    let mut rew_vm = Command::new(&hermes_v99);
    rew_vm.arg("-b").arg(&out_hbc);
    let actual = run_with_timeout(rew_vm, Duration::from_secs(10));
    let _ = fs::remove_dir_all(&dir);

    assert_eq!(
        actual.exit_code, 0,
        "rewritten cjs vm failed: {}",
        actual.stderr
    );
    assert_eq!(actual.stdout, expected.stdout);
}

#[derive(Clone)]
struct CorpusRow {
    version: String,
    hbc_rel: String,
    recorded: bool,
    timeout: bool,
    exit_code: i32,
    stdout: String,
    stderr_err: String,
}

fn unescape_json_str(raw: &str) -> Option<(String, usize)> {
    let bytes = raw.as_bytes();
    let mut out = String::new();
    let mut i = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b'"' => return Some((out, i + 1)),
            b'\\' => {
                i += 1;
                if i >= bytes.len() {
                    return None;
                }
                match bytes[i] {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000C}'),
                    b'u' if i + 4 < bytes.len() => {
                        let hex = std::str::from_utf8(&bytes[i + 1..i + 5]).ok()?;
                        let u = u16::from_str_radix(hex, 16).ok()?;
                        i += 4;
                        if (0xD800..=0xDBFF).contains(&u)
                            && i + 6 < bytes.len()
                            && bytes[i + 1] == b'\\'
                            && bytes[i + 2] == b'u'
                        {
                            let hex2 = std::str::from_utf8(&bytes[i + 3..i + 7]).ok()?;
                            if let Ok(u2) = u16::from_str_radix(hex2, 16)
                                && (0xDC00..=0xDFFF).contains(&u2)
                            {
                                let cp = 0x10000
                                    + (((u32::from(u) - 0xD800) << 10) | (u32::from(u2) - 0xDC00));
                                if let Some(ch) = char::from_u32(cp) {
                                    out.push(ch);
                                    i += 6;
                                    i += 1;
                                    continue;
                                }
                            }
                        }
                        out.push(char::from_u32(u32::from(u)).unwrap_or('\u{FFFD}'));
                    }
                    other => out.push(char::from(other)),
                }
            }
            _ => {
                let ch = raw[i..].chars().next()?;
                out.push(ch);
                i += ch.len_utf8();
                continue;
            }
        }
        i += 1;
    }
    None
}

fn extract_json_str(line: &str, key: &str) -> Option<String> {
    let needle = format!("\"{key}\": \"");
    let pos = line.find(&needle)?;
    unescape_json_str(&line[pos + needle.len()..]).map(|(s, _)| s)
}

fn extract_json_i32(line: &str, key: &str) -> Option<i32> {
    let needle = format!("\"{key}\": ");
    let pos = line.find(&needle)?;
    let rest = &line[pos + needle.len()..];
    let end = rest
        .find(|c: char| !c.is_ascii_digit() && c != '-')
        .unwrap_or(rest.len());
    rest[..end].parse().ok()
}

fn extract_json_bool(line: &str, key: &str) -> Option<bool> {
    let needle = format!("\"{key}\": ");
    let pos = line.find(&needle)?;
    let rest = &line[pos + needle.len()..];
    if rest.starts_with("true") {
        Some(true)
    } else if rest.starts_with("false") {
        Some(false)
    } else {
        None
    }
}
fn load_corpus_rows(index_path: &Path) -> Vec<CorpusRow> {
    let raw = fs::read_to_string(index_path).expect("read exports/hbc-corpus/index.jsonl");
    let mut rows = Vec::new();
    for line in raw.lines() {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let Some(version) = extract_json_str(line, "version") else {
            continue;
        };
        let Some(hbc_rel) = extract_json_str(line, "hbc") else {
            continue;
        };
        let status = extract_json_str(line, "status").unwrap_or_default();
        let recorded = status == "recorded";
        let timeout = extract_json_bool(line, "timeout").unwrap_or(false);
        let exit_code = extract_json_i32(line, "exit_code").unwrap_or(0);
        let stdout = extract_json_str(line, "stdout").unwrap_or_default();
        let stderr_err = extract_json_str(line, "stderr_error_name").unwrap_or_default();
        rows.push(CorpusRow {
            version,
            hbc_rel,
            recorded,
            timeout,
            exit_code,
            stdout,
            stderr_err,
        });
    }
    rows
}

#[derive(Default)]
struct VerTally {
    total: usize,
    rewrite_ok: usize,
    rewrite_fail: Vec<String>,
    vm_tested: usize,
    vm_pass: usize,
    vm_mismatch: Vec<String>,
    hbcdump_checked: usize,
}

#[test]
#[ignore = "requires hydrated exports/hbc-corpus and exports/hermes-cli (./scripts/fetch-corpus.sh hbc-all)"]
fn hbc_corpus_7706_full_v99_rewrite_and_vm_oracle() {
    let root = workspace_root();
    let corpus_dir = root.join("exports/hbc-corpus");
    let index_path = corpus_dir.join("index.jsonl");
    let hermes_v99 = root.join("exports/hermes-cli/v99/hermes");
    assert!(
        index_path.exists() && hermes_v99.exists(),
        "missing corpus or v99 hermes; run ./scripts/fetch-corpus.sh hbc-all"
    );

    let rows = load_corpus_rows(&index_path);
    assert!(!rows.is_empty(), "empty corpus index.jsonl");

    let num_workers = 8usize;
    let next_idx = std::sync::atomic::AtomicUsize::new(0);

    let worker_maps: Vec<BTreeMap<String, VerTally>> = std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(num_workers);
        for w_id in 0..num_workers {
            let rows_ref = &rows;
            let corpus_ref = &corpus_dir;
            let root_ref = &root;
            let hermes_ref = &hermes_v99;
            let next_ref = &next_idx;
            handles.push(s.spawn(move || {
                let mut local: BTreeMap<String, VerTally> = BTreeMap::new();
                loop {
                    let i = next_ref.fetch_add(1, Ordering::Relaxed);
                    if i >= rows_ref.len() {
                        break;
                    }
                    let row = &rows_ref[i];
                    let tally = local.entry(row.version.clone()).or_default();
                    tally.total += 1;

                    let hbc_path = corpus_ref.join(&row.hbc_rel);
                    let Ok(in_bytes) = fs::read(&hbc_path) else {
                        if tally.rewrite_fail.len() < 10 {
                            tally.rewrite_fail.push(format!("{}: missing file", row.hbc_rel));
                        }
                        continue;
                    };

                    let out_bytes = match rewrite_hbc_bytes_to_v99(&in_bytes, true) {
                        Ok(b) => {
                            tally.rewrite_ok += 1;
                            b
                        }
                        Err(e) => {
                            if tally.rewrite_fail.len() < 20 {
                                tally.rewrite_fail.push(format!("{}: {e}", row.hbc_rel));
                            }
                            continue;
                        }
                    };

                    let tmp = make_temp_path(&format!("corp_{w_id}_{i}"), "hbc");
                    fs::write(&tmp, &out_bytes).expect("write tmp corpus hbc");

                    if i.is_multiple_of(25) {
                        assert_hbcdump_v99_clean(root_ref, &tmp, &row.hbc_rel);
                        tally.hbcdump_checked += 1;
                    }

                    if row.recorded && !row.timeout {
                        tally.vm_tested += 1;
                        let mut cmd = Command::new(hermes_ref);
                        cmd.arg("-b").arg(&tmp);
                        let res = run_with_timeout(cmd, Duration::from_millis(2500));
                        let exit_ok = !res.timed_out && (res.exit_code == 0) == (row.exit_code == 0);
                        let out_ok = if row.exit_code == 0 {
                            res.stdout == row.stdout
                        } else if !row.stderr_err.is_empty() {
                            res.stderr.contains(&row.stderr_err)
                        } else {
                            true
                        };
                        if exit_ok && out_ok {
                            tally.vm_pass += 1;
                        } else if tally.vm_mismatch.len() < 25 {
                            tally.vm_mismatch.push(format!(
                                "{} (exp exit={} stdout={:?} err={:?}; got exit={} timeout={} stdout={:?} stderr_head={:?})",
                                row.hbc_rel,
                                row.exit_code,
                                row.stdout,
                                row.stderr_err,
                                res.exit_code,
                                res.timed_out,
                                res.stdout,
                                res.stderr.lines().next().unwrap_or("")
                            ));
                        }
                    }

                    let _ = fs::remove_file(&tmp);
                }
                local
            }));
        }
        handles
            .into_iter()
            .map(|h| h.join().expect("corpus worker panicked"))
            .collect()
    });

    let mut merged: BTreeMap<String, VerTally> = BTreeMap::new();
    for map in worker_maps {
        for (ver, t) in map {
            let dst = merged.entry(ver).or_default();
            dst.total += t.total;
            dst.rewrite_ok += t.rewrite_ok;
            dst.rewrite_fail.extend(t.rewrite_fail);
            dst.vm_tested += t.vm_tested;
            dst.vm_pass += t.vm_pass;
            dst.vm_mismatch.extend(t.vm_mismatch);
            dst.hbcdump_checked += t.hbcdump_checked;
        }
    }

    let mut grand_total = 0usize;
    let mut grand_rewrite_ok = 0usize;
    let mut grand_vm_tested = 0usize;
    let mut grand_vm_pass = 0usize;

    println!("\n=== EREK-HBC-LOWER CORPUS -> V99 ORACLE SUMMARY ===");
    for (ver, t) in &merged {
        grand_total += t.total;
        grand_rewrite_ok += t.rewrite_ok;
        grand_vm_tested += t.vm_tested;
        grand_vm_pass += t.vm_pass;
        let pct = if t.vm_tested > 0 {
            100.0 * (t.vm_pass as f64) / (t.vm_tested as f64)
        } else {
            100.0
        };
        println!(
            "  {ver}: rewrite {}/{} | hbcdump {} | v99 VM {}/{} ({pct:.2}%)",
            t.rewrite_ok, t.total, t.hbcdump_checked, t.vm_pass, t.vm_tested
        );
        for rf in t.rewrite_fail.iter().take(10) {
            println!("    [rewrite-fail] {rf}");
        }
        for mm in t.vm_mismatch.iter().take(15) {
            println!("    [vm-mismatch]  {mm}");
        }
    }
    let grand_pct = 100.0 * (grand_vm_pass as f64) / (grand_vm_tested.max(1) as f64);
    println!(
        "  TOTAL: rewrite {grand_rewrite_ok}/{grand_total} | v99 VM {grand_vm_pass}/{grand_vm_tested} ({grand_pct:.2}%)\n"
    );

    assert_eq!(
        grand_rewrite_ok, grand_total,
        "expected 100% corpus rewrite success across all {grand_total} .hbc fixtures"
    );
    assert!(
        grand_pct >= 99.0,
        "expected >= 99.0% v99 VM corpus behavioral parity, got {grand_pct:.2}%"
    );
}
