//! Dispatch-layer tests: full `argv` → [`Cli::try_parse_from`] →
//! [`erek_cli::run`], the in-process twin of `main` (cli.rs's documented
//! no-spawn entry point).
//!
//! Every other test file drives leaf functions directly; this file pins
//! the dispatch layer itself (`run` + the per-command `run_*` bodies):
//! module selection, the `--all`-requires-`-o` user errors, and the
//! stdout/file routing of each subcommand. Stdout is captured by the test
//! harness and cannot be asserted; assertions land on the returned
//! `Result` and on file side effects.

use crate::common;
use std::path::{Path, PathBuf};

use clap::Parser;
use erek_cli::CliError;
use erek_cli::cli::Cli;

/// Parse `argv` and dispatch it, exactly as `main` does.
fn run_argv(argv: &[&str]) -> Result<(), CliError> {
    let cli = Cli::try_parse_from(argv).expect("argv must parse");
    erek_cli::run(cli)
}

/// Write `bytes` to `dir.join(name)` and return the path as a String.
fn write_in(dir: &Path, name: &str, bytes: &[u8]) -> String {
    let path = dir.join(name);
    std::fs::write(&path, bytes).unwrap();
    path.to_str().unwrap().to_string()
}

/// A tempdir carrying one bare `tiny.abc`.
fn tiny_abc_file(tag: &str) -> (PathBuf, String) {
    let dir = common::tempdir(tag);
    let abc = write_in(&dir, "tiny.abc", &common::tiny_abc());
    (dir, abc)
}

/// A tempdir carrying a two-module `bundle.app` (entry + phone).
fn app_file(tag: &str) -> (PathBuf, String) {
    let dir = common::tempdir(tag);
    let app = common::app(&[
        ("entry.hap", common::hap("entry", &common::tiny_abc())),
        ("phone.hap", common::hap("phone", &common::tiny_abc())),
    ]);
    let path = write_in(&dir, "bundle.app", &app);
    (dir, path)
}

/// A tempdir carrying `tiny.pa`, the pandasm text of `tiny.abc` as
/// produced by our own disassembler.
fn pa_file(tag: &str) -> (PathBuf, String) {
    let dir = common::tempdir(tag);
    let abc = common::tiny_abc();
    let file = erek_abc_file::decode(&abc).expect("decode tiny");
    let pa = erek_abc_file::pandasm::emit_file(&file, "tiny.abc");
    let path = write_in(&dir, "tiny.pa", &pa);
    (dir, path)
}

/// A tempdir carrying a taint config (TAINT source, print sink).
fn taint_config_file(dir: &Path) -> String {
    write_in(
        dir,
        "taint.toml",
        br#"
[[sources]]
kind = "global_load"
name = "TAINT"

[[sinks]]
kind = "call"
name = "print"
"#,
    )
}

/// Decode the file at `path` (every writer command's output must decode).
fn decode_written(path: &Path) -> erek_abc_file::File {
    erek_abc_file::decode(&std::fs::read(path).unwrap()).expect("written file must decode")
}

// ---- extract ----

#[test]
fn extract_writes_module_bytes_to_disk() {
    let dir = common::tempdir("dispatch-extract");
    let hap = write_in(
        &dir,
        "entry.hap",
        &common::hap("entry", &common::tiny_abc()),
    );
    let out_dir = dir.join("out");
    run_argv(&["erek", "extract", &hap, "-o", out_dir.to_str().unwrap()]).expect("extract");
    assert_eq!(
        std::fs::read(out_dir.join("entry.abc")).unwrap(),
        common::tiny_abc(),
        ".abc bytes round-trip exactly"
    );
    assert_eq!(
        std::fs::read(out_dir.join("entry.module.json")).unwrap(),
        common::module_json("entry"),
        "module.json bytes round-trip exactly"
    );
}

#[test]
fn extract_defaults_out_dir_to_the_cwd() {
    // `extract` without -o writes into the current directory (the
    // documented default). Every path in this test binary is absolute, so
    // the temporary chdir cannot leak into a sibling test.
    let dir = common::tempdir("dispatch-extract-cwd");
    let hap = write_in(
        &dir,
        "entry.hap",
        &common::hap("entry", &common::tiny_abc()),
    );
    let work = dir.join("cwd");
    std::fs::create_dir_all(&work).unwrap();
    std::env::set_current_dir(&work).unwrap();
    run_argv(&["erek", "extract", &hap]).expect("extract into cwd");
    assert_eq!(
        std::fs::read(work.join("entry.abc")).unwrap(),
        common::tiny_abc()
    );
}

#[test]
fn extract_unreadable_input_is_a_user_error() {
    let dir = common::tempdir("dispatch-extract-err");
    let missing = dir.join("nope.hap");
    let err = run_argv(&["erek", "extract", missing.to_str().unwrap()]).unwrap_err();
    assert_eq!(err.exit_code(), 1);
    assert!(err.to_string().contains("cannot read"), "{err}");
}

// ---- info ----

#[test]
fn info_prints_a_text_report() {
    // Text is the default output mode; stdout is harness-captured, so the
    // assertion is the successful dispatch itself.
    let (_dir, abc) = tiny_abc_file("dispatch-info");
    run_argv(&["erek", "info", &abc]).expect("info");
}

#[test]
fn info_json_and_verify_flags() {
    let (_dir, abc) = tiny_abc_file("dispatch-info-json");
    run_argv(&["erek", "info", "--json", "--verify", &abc]).expect("info --json --verify");
}

#[test]
fn info_unreadable_input_is_a_user_error() {
    let dir = common::tempdir("dispatch-info-missing");
    let missing = dir.join("nope.abc");
    let err = run_argv(&["erek", "info", missing.to_str().unwrap()]).unwrap_err();
    assert_eq!(err.exit_code(), 1);
    assert!(err.to_string().contains("cannot read"), "{err}");
}

#[test]
fn info_corrupt_abc_is_a_tool_error() {
    let dir = common::tempdir("dispatch-info-corrupt");
    let mut bad = common::tiny_abc();
    bad.truncate(16);
    let bad = write_in(&dir, "bad.abc", &bad);
    let err = run_argv(&["erek", "info", &bad]).unwrap_err();
    assert_eq!(err.exit_code(), 2, "decode failure is a tool error");
}

#[test]
fn info_container_without_selection_lists_modules() {
    let (_dir, app) = app_file("dispatch-info-sel");
    let err = run_argv(&["erek", "info", &app]).unwrap_err();
    assert_eq!(err.exit_code(), 1);
    let msg = err.to_string();
    assert!(msg.contains("--module"), "{msg}");
    assert!(msg.contains("entry"), "{msg}");
    assert!(msg.contains("phone"), "{msg}");
}

#[test]
fn info_container_module_selection() {
    let (_dir, app) = app_file("dispatch-info-mod");
    run_argv(&["erek", "info", &app, "--module", "entry"]).expect("info --module");
}

#[test]
fn info_all_json_multi_module() {
    let (_dir, app) = app_file("dispatch-info-all");
    run_argv(&["erek", "info", &app, "--all", "--json"]).expect("info --all --json");
}

#[test]
fn info_bare_abc_module_selection_and_padded_reader() {
    let (dir, abc) = tiny_abc_file("dispatch-info-bare-sel");
    let padded = erek_cli::input::read_padded_file(&dir.join("tiny.abc")).expect("padded read");
    let raw = common::tiny_abc();
    assert_eq!(padded.len(), raw.len() + 16);
    assert_eq!(&padded[..raw.len()], raw.as_slice());
    assert_eq!(&padded[raw.len()..], &[0u8; 16]);

    run_argv(&["erek", "info", &abc, "--module", "tiny"]).expect("matching --module");
    run_argv(&["erek", "info", &abc, "--all"]).expect("--all on bare abc");

    let err = run_argv(&["erek", "info", &abc, "--module", "other"]).unwrap_err();
    assert_eq!(err.exit_code(), 1);
    assert_eq!(
        err.to_string(),
        format!("{abc} has no module named \"other\"; available modules: tiny")
    );
}

// ---- dis ----

#[test]
fn dis_writes_a_pa_file() {
    let (dir, abc) = tiny_abc_file("dispatch-dis");
    let out = dir.join("tiny.pa");
    run_argv(&["erek", "dis", &abc, "-o", out.to_str().unwrap()]).expect("dis");
    let pa = std::fs::read_to_string(&out).unwrap();
    assert!(pa.contains("# source binary: tiny.abc"), "{pa}");
    assert!(pa.contains("func_main_0"), "{pa}");
}

#[test]
fn dis_to_stdout() {
    let (_dir, abc) = tiny_abc_file("dispatch-dis-stdout");
    run_argv(&["erek", "dis", &abc]).expect("dis to stdout");
}

#[test]
fn dis_all_requires_an_output_dir() {
    let (_dir, app) = app_file("dispatch-dis-allerr");
    let err = run_argv(&["erek", "dis", &app, "--all"]).unwrap_err();
    assert_eq!(
        err,
        CliError::User("--all requires -o <dir> (one <module>.pa per module)".to_string())
    );
    assert_eq!(err.exit_code(), 1);
}

#[test]
fn dis_all_writes_one_pa_per_module() {
    let (dir, app) = app_file("dispatch-dis-all");
    let out = dir.join("pa");
    run_argv(&["erek", "dis", &app, "--all", "-o", out.to_str().unwrap()]).expect("dis --all");
    for name in ["entry", "phone"] {
        let pa = std::fs::read_to_string(out.join(format!("{name}.pa"))).unwrap();
        assert!(pa.contains("func_main_0"), "{name}.pa:\n{pa}");
    }
}

#[test]
fn dis_output_path_on_a_directory_is_a_tool_error() {
    // lib.rs's single-module write failure: -o names an existing
    // directory, so the .pa write fails (a tool error, not a panic).
    let (dir, abc) = tiny_abc_file("dispatch-dis-io");
    let occupied = dir.join("occupied");
    std::fs::create_dir_all(&occupied).unwrap();
    let err = run_argv(&["erek", "dis", &abc, "-o", occupied.to_str().unwrap()]).unwrap_err();
    assert_eq!(err.exit_code(), 2);
    assert!(err.to_string().contains("cannot write"), "{err}");
}

// ---- asm ----

#[test]
fn asm_writes_an_abc_file() {
    let (dir, pa) = pa_file("dispatch-asm");
    let out = dir.join("out.abc");
    run_argv(&["erek", "asm", &pa, "-o", out.to_str().unwrap()]).expect("asm");
    let file = decode_written(&out);
    assert_eq!(file.all_methods().count(), 1);
}

#[test]
fn asm_check_and_version_flags() {
    let (dir, pa) = pa_file("dispatch-asm-ver");
    let out = dir.join("out.abc");
    run_argv(&[
        "erek",
        "asm",
        &pa,
        "--check",
        "--version",
        "12.0.6.0",
        "-o",
        out.to_str().unwrap(),
    ])
    .expect("asm --check --version");
    let file = decode_written(&out);
    assert_eq!(file.version, erek_abc_file::Version::new(12, 0, 6, 0));
}

#[test]
fn asm_to_stdout() {
    let (_dir, pa) = pa_file("dispatch-asm-stdout");
    run_argv(&["erek", "asm", &pa]).expect("asm to stdout");
}

#[test]
fn asm_unreadable_input_is_a_user_error() {
    let dir = common::tempdir("dispatch-asm-err");
    let missing = dir.join("nope.pa");
    let err = run_argv(&["erek", "asm", missing.to_str().unwrap()]).unwrap_err();
    assert_eq!(err.exit_code(), 1);
    assert!(err.to_string().contains("cannot read"), "{err}");
}

#[test]
fn asm_unparsable_input_is_a_user_error() {
    let dir = common::tempdir("dispatch-asm-parse");
    let junk = write_in(&dir, "junk.pa", b"this is not pandasm at all");
    let err = run_argv(&["erek", "asm", &junk]).unwrap_err();
    assert_eq!(err.exit_code(), 1);
    assert!(err.to_string().contains("parse failed"), "{err}");
}

#[test]
fn asm_output_path_on_a_directory_is_a_tool_error() {
    let (dir, pa) = pa_file("dispatch-asm-io");
    let occupied = dir.join("occupied");
    std::fs::create_dir_all(&occupied).unwrap();
    let err = run_argv(&["erek", "asm", &pa, "-o", occupied.to_str().unwrap()]).unwrap_err();
    assert_eq!(err.exit_code(), 2);
    assert!(err.to_string().contains("cannot write"), "{err}");
}

// ---- rewrite ----

#[test]
fn rewrite_writes_a_rewritten_abc() {
    let (dir, abc) = tiny_abc_file("dispatch-rewrite");
    let out = dir.join("out.abc");
    run_argv(&["erek", "rewrite", &abc, "-o", out.to_str().unwrap()]).expect("rewrite");
    let file = decode_written(&out);
    assert_eq!(file.all_methods().count(), 1);
}

#[test]
fn rewrite_opt_with_a_real_change_takes_the_optimized_tag_arm() {
    // The foldable fixture gives erek-opt something to change, so the
    // summary line's `optimized_changed` conditional fires its tag arm
    // (stdout; the side effect is the rewritten file).
    let dir = common::tempdir("dispatch-rewrite-opt");
    let abc = write_in(&dir, "fold.abc", &common::foldable_abc());
    let out = dir.join("out.abc");
    run_argv(&[
        "erek",
        "rewrite",
        &abc,
        "--opt",
        "--check",
        "-o",
        out.to_str().unwrap(),
    ])
    .expect("rewrite --opt");
    let file = decode_written(&out);
    assert_eq!(file.all_methods().count(), 1);
}

#[test]
fn rewrite_to_stdout() {
    let (_dir, abc) = tiny_abc_file("dispatch-rewrite-stdout");
    run_argv(&["erek", "rewrite", &abc]).expect("rewrite to stdout");
}

#[test]
fn rewrite_all_requires_an_output_dir() {
    let (_dir, app) = app_file("dispatch-rewrite-allerr");
    let err = run_argv(&["erek", "rewrite", &app, "--all"]).unwrap_err();
    assert_eq!(
        err,
        CliError::User("--all requires -o <dir> (one <module>.abc per module)".to_string())
    );
    assert_eq!(err.exit_code(), 1);
}

#[test]
fn rewrite_all_writes_one_abc_per_module() {
    let (dir, app) = app_file("dispatch-rewrite-all");
    let out = dir.join("abc");
    run_argv(&[
        "erek",
        "rewrite",
        &app,
        "--all",
        "--check",
        "-o",
        out.to_str().unwrap(),
    ])
    .expect("rewrite --all");
    for name in ["entry", "phone"] {
        let file = decode_written(&out.join(format!("{name}.abc")));
        assert_eq!(file.all_methods().count(), 1, "{name}.abc");
    }
}

#[test]
fn rewrite_output_path_on_a_directory_is_a_tool_error() {
    let (dir, abc) = tiny_abc_file("dispatch-rewrite-io");
    let occupied = dir.join("occupied");
    std::fs::create_dir_all(&occupied).unwrap();
    let err = run_argv(&["erek", "rewrite", &abc, "-o", occupied.to_str().unwrap()]).unwrap_err();
    assert_eq!(err.exit_code(), 2);
    assert!(err.to_string().contains("cannot write"), "{err}");
}

// ---- decompile ----

#[test]
fn decompile_writes_a_js_file() {
    let (dir, abc) = tiny_abc_file("dispatch-decompile");
    let out = dir.join("out.js");
    run_argv(&["erek", "decompile", &abc, "-o", out.to_str().unwrap()]).expect("decompile");
    let js = std::fs::read_to_string(&out).unwrap();
    assert!(js.contains("function func_main_0("), "{js}");
}

#[test]
fn decompile_to_stdout() {
    let (_dir, abc) = tiny_abc_file("dispatch-decompile-stdout");
    run_argv(&["erek", "decompile", &abc, "--call-entry"]).expect("decompile to stdout");
}

#[test]
fn decompile_all_requires_an_output_dir() {
    let (_dir, app) = app_file("dispatch-decompile-allerr");
    let err = run_argv(&["erek", "decompile", &app, "--all"]).unwrap_err();
    assert_eq!(
        err,
        CliError::User("--all requires -o <dir> (one <module>.js per module)".to_string())
    );
    assert_eq!(err.exit_code(), 1);
}

#[test]
fn decompile_all_writes_one_js_per_module() {
    let (dir, app) = app_file("dispatch-decompile-all");
    let out = dir.join("js");
    run_argv(&[
        "erek",
        "decompile",
        &app,
        "--all",
        "-o",
        out.to_str().unwrap(),
    ])
    .expect("decompile --all");
    for name in ["entry", "phone"] {
        let js = std::fs::read_to_string(out.join(format!("{name}.js"))).unwrap();
        assert!(js.contains("function func_main_0("), "{name}.js:\n{js}");
    }
}

#[test]
fn decompile_output_path_on_a_directory_is_a_tool_error() {
    let (dir, abc) = tiny_abc_file("dispatch-decompile-io");
    let occupied = dir.join("occupied");
    std::fs::create_dir_all(&occupied).unwrap();
    let err = run_argv(&["erek", "decompile", &abc, "-o", occupied.to_str().unwrap()]).unwrap_err();
    assert_eq!(err.exit_code(), 2);
    assert!(err.to_string().contains("cannot write"), "{err}");
}

#[test]
fn decompile_split_modules_requires_an_output_dir() {
    let (_dir, abc) = tiny_abc_file("dispatch-decompile-split-err");
    let err = run_argv(&["erek", "decompile", &abc, "--split-modules"]).unwrap_err();
    assert_eq!(
        err,
        CliError::User("--split-modules requires -o <dir>".to_string())
    );
    assert_eq!(err.exit_code(), 1);
}

#[test]
fn decompile_split_modules_and_arkui_write_tree() {
    let (dir, abc) = tiny_abc_file("dispatch-decompile-split-ets");
    let out = dir.join("split");
    run_argv(&[
        "erek",
        "decompile",
        &abc,
        "--split-modules",
        "--arkui",
        "-o",
        out.to_str().unwrap(),
    ])
    .expect("decompile --split-modules --arkui");
    assert!(out.join("index.ets").exists());

    let (app_dir, app) = app_file("dispatch-decompile-split-all");
    let app_out = app_dir.join("split-all");
    run_argv(&[
        "erek",
        "decompile",
        &app,
        "--all",
        "--split-modules",
        "-o",
        app_out.to_str().unwrap(),
    ])
    .expect("decompile --all --split-modules");
    assert!(app_out.join("entry").join("index.js").exists());
    assert!(app_out.join("phone").join("index.js").exists());
}

// ---- analyze ----

#[test]
fn analyze_prints_a_text_report() {
    let (_dir, abc) = tiny_abc_file("dispatch-analyze");
    run_argv(&["erek", "analyze", &abc]).expect("analyze");
}

#[test]
fn analyze_json_with_all_sections() {
    let (_dir, abc) = tiny_abc_file("dispatch-analyze-json");
    run_argv(&[
        "erek",
        "analyze",
        &abc,
        "--callgraph",
        "--dominators",
        "--json",
    ])
    .expect("analyze --callgraph --dominators --json");
}

#[test]
fn analyze_all_json_multi_module() {
    let (_dir, app) = app_file("dispatch-analyze-all");
    run_argv(&["erek", "analyze", &app, "--all", "--json"]).expect("analyze --all --json");
}

// ---- taint ----

#[test]
fn taint_prints_a_text_report() {
    let (dir, abc) = tiny_abc_file("dispatch-taint");
    let config = taint_config_file(&dir);
    run_argv(&["erek", "taint", &abc, "--config", &config]).expect("taint");
}

#[test]
fn taint_missing_config_is_a_user_error() {
    let (dir, abc) = tiny_abc_file("dispatch-taint-err");
    let missing = dir.join("nope.toml");
    let err =
        run_argv(&["erek", "taint", &abc, "--config", missing.to_str().unwrap()]).unwrap_err();
    assert_eq!(err.exit_code(), 1);
    assert!(err.to_string().contains("cannot read"), "{err}");
}

#[test]
fn taint_all_json_multi_module() {
    let (dir, app) = app_file("dispatch-taint-all");
    let config = taint_config_file(&dir);
    run_argv(&[
        "erek", "taint", &app, "--config", &config, "--all", "--json",
    ])
    .expect("taint --all --json");
}

#[test]
fn asm_unsupported_version_exits_one() {
    let (_dir, pa) = pa_file("dispatch-asm-v0002");
    let err = run_argv(&["erek", "asm", &pa, "--version", "0.0.0.2"]).unwrap_err();
    assert_eq!(err.exit_code(), 1, "{err}");
    assert!(err.to_string().contains("0.0.0.2"), "{err}");
}

#[test]
fn stdout_helpers_and_binary_treat_broken_pipe_as_clean_exit_zero() {
    struct ErrWriter(std::io::ErrorKind);
    impl std::io::Write for ErrWriter {
        fn write(&mut self, _buf: &[u8]) -> std::io::Result<usize> {
            Err(std::io::Error::new(self.0, "pipe closed"))
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Err(std::io::Error::new(self.0, "pipe closed"))
        }
    }

    erek_cli::write_stdout_bytes_to(ErrWriter(std::io::ErrorKind::BrokenPipe), b"hello\n")
        .expect("BrokenPipe on bytes writer must return Ok(())");
    erek_cli::write_stdout_fmt_to(
        ErrWriter(std::io::ErrorKind::BrokenPipe),
        format_args!("hello {}\n", 42),
    )
    .expect("BrokenPipe on fmt writer must return Ok(())");

    let err_b = erek_cli::write_stdout_bytes_to(ErrWriter(std::io::ErrorKind::Other), b"hello\n")
        .expect_err("non-BrokenPipe error must return CliError::Tool");
    assert_eq!(err_b.exit_code(), 2);
    assert!(
        err_b.to_string().contains("failed writing to stdout:"),
        "{err_b}"
    );

    let err_f = erek_cli::write_stdout_fmt_to(
        ErrWriter(std::io::ErrorKind::Other),
        format_args!("hello {}\n", 42),
    )
    .expect_err("non-BrokenPipe error must return CliError::Tool");
    assert_eq!(err_f.exit_code(), 2);
    assert!(
        err_f.to_string().contains("failed writing to stdout:"),
        "{err_f}"
    );

    // End-to-end binary subprocess test: close the read end of a real OS pipe
    // before writing > 128 KiB so the write hits EPIPE / BrokenPipe and exits 0.
    let dir = common::tempdir("dispatch-broken-pipe-bin");
    let mut b = erek_abc_file::Builder::new();
    b.set_api(12, "");
    let cls = b.add_global_class();
    let proto = b.create_proto(erek_abc_file::Type::Void, &[]);
    let (code, _) = erek_abc_isa::encode(&[erek_abc_isa::Bytecode::Returnundefined]).unwrap();
    for i in 0..400 {
        b.class_add_method(
            cls,
            &format!("fn_padding_long_symbol_name_{i:04}"),
            proto,
            erek_abc_file::AccessFlags::STATIC,
            &code,
            1,
            3,
        );
    }
    b.deduplicate();
    let big_abc = write_in(&dir, "big.abc", &b.finalize().unwrap());

    for subcmd in [
        vec!["dis", big_abc.as_str()],
        vec!["analyze", big_abc.as_str(), "--dominators", "--json"],
    ] {
        let mut child = std::process::Command::new(env!("CARGO_BIN_EXE_erek"))
            .args(&subcmd)
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .expect("spawn erek binary");
        drop(child.stdout.take());
        let output = child.wait_with_output().expect("wait erek binary");
        assert!(
            output.status.success(),
            "subcmd={subcmd:?} exited {:?}, stderr={}",
            output.status.code(),
            String::from_utf8_lossy(&output.stderr)
        );
    }

    // `stderr` BrokenPipe must also complete cleanly with the intended exit
    // code (1 for user error, never panicking with exit code 101).
    erek_cli::write_stderr_fmt_to(
        ErrWriter(std::io::ErrorKind::BrokenPipe),
        format_args!("error: pipe closed\n"),
    )
    .expect("BrokenPipe on stderr writer must return Ok(())");

    let mut err_child = std::process::Command::new(env!("CARGO_BIN_EXE_erek"))
        .args(["info", "/nonexistent/__erek_missing__.abc"])
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("spawn erek binary with closed stderr");
    drop(err_child.stderr.take());
    let err_status = err_child.wait().expect("wait erek binary");
    assert_eq!(err_status.code(), Some(1));
}

#[test]
fn taint_pta_budget_conflicts_with_alias_rung_below_two() {
    let (_dir, abc) = tiny_abc_file("dispatch-taint-budget-rung");
    let err = run_argv(&[
        "erek",
        "taint",
        &abc,
        "--preset",
        "ohos",
        "--alias-rung",
        "1",
        "--pta-budget",
        "5000",
    ])
    .unwrap_err();
    assert_eq!(err.exit_code(), 1, "{err}");
    assert!(
        err.to_string()
            .contains("--pta-budget requires --alias-rung 2"),
        "{err}"
    );
}

#[test]
fn jobs_flag_accepts_positive_counts_and_rejects_zero_with_exit_one() {
    let (_dir, abc) = tiny_abc_file("dispatch-jobs-flag");

    // `--jobs 2` / `-j 1` succeed across commands.
    run_argv(&["erek", "-j", "2", "analyze", &abc, "--dominators", "--json"]).expect("-j 2");
    run_argv(&["erek", "decompile", &abc, "--jobs", "1", "--call-entry"]).expect("--jobs 1");

    // `--jobs 0` / `-j 0` fail with exit code 1 (`CliError::User`).
    for bad in [
        &["erek", "--jobs", "0", "dis", &abc][..],
        &["erek", "analyze", &abc, "-j", "0"][..],
    ] {
        let err = run_argv(bad).expect_err("--jobs 0 must be rejected");
        assert_eq!(err.exit_code(), 1, "{err}");
        assert_eq!(err, CliError::User("--jobs must be at least 1".to_string()));
    }

    let out = std::process::Command::new(env!("CARGO_BIN_EXE_erek"))
        .args(["--jobs", "0", "dis", &abc])
        .output()
        .expect("spawn erek --jobs 0");
    assert_eq!(out.status.code(), Some(1));
    assert!(out.stdout.is_empty());
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("--jobs must be at least 1"),
        "stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn timings_flag_writes_to_stderr_and_keeps_stdout_byte_identical() {
    let (dir, abc) = tiny_abc_file("dispatch-timings-stdio");

    for subcmd in [
        vec!["dis", abc.as_str()],
        vec!["decompile", abc.as_str(), "--call-entry"],
        vec!["analyze", abc.as_str(), "--dominators", "--json"],
        vec!["taint", abc.as_str(), "--preset", "ohos", "--json"],
        vec!["info", abc.as_str(), "--verify", "--json"],
    ] {
        let plain = std::process::Command::new(env!("CARGO_BIN_EXE_erek"))
            .args(&subcmd)
            .output()
            .expect("spawn plain erek");
        assert!(
            plain.status.success(),
            "plain {subcmd:?} failed: {}",
            String::from_utf8_lossy(&plain.stderr)
        );
        assert!(
            plain.stderr.is_empty(),
            "plain {subcmd:?} unexpectedly wrote stderr: {}",
            String::from_utf8_lossy(&plain.stderr)
        );

        let mut timed_args = vec!["--timings"];
        timed_args.extend_from_slice(&subcmd);
        let timed = std::process::Command::new(env!("CARGO_BIN_EXE_erek"))
            .args(&timed_args)
            .output()
            .expect("spawn timed erek");
        assert!(
            timed.status.success(),
            "timed {subcmd:?} failed: {}",
            String::from_utf8_lossy(&timed.stderr)
        );
        assert_eq!(
            timed.stdout, plain.stdout,
            "--timings must leave stdout 100% byte-identical for {subcmd:?}"
        );
        let stderr = String::from_utf8(timed.stderr).expect("utf8 timing stderr");
        assert!(
            stderr.contains("timing:"),
            "expected timing lines on stderr for {subcmd:?}, got: {stderr:?}"
        );
    }

    // Also pin `rewrite --timings -o`: output `.abc` bytes are identical and stderr gets timings.
    let out_plain = dir.join("rw_plain.abc");
    let out_timed = dir.join("rw_timed.abc");
    let rw1 = std::process::Command::new(env!("CARGO_BIN_EXE_erek"))
        .args(["rewrite", &abc, "-o", out_plain.to_str().unwrap()])
        .output()
        .unwrap();
    let rw2 = std::process::Command::new(env!("CARGO_BIN_EXE_erek"))
        .args([
            "rewrite",
            &abc,
            "--timings",
            "-o",
            out_timed.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(rw1.status.success() && rw2.status.success());
    assert_eq!(
        std::fs::read(&out_plain).unwrap(),
        std::fs::read(&out_timed).unwrap()
    );
    let rw_stderr = String::from_utf8(rw2.stderr).unwrap();
    assert!(rw_stderr.contains("decode"), "{rw_stderr}");
    assert!(rw_stderr.contains("lift"), "{rw_stderr}");
    assert!(rw_stderr.contains("rewrite"), "{rw_stderr}");
}

#[test]
fn forensic_flag_recovers_healthy_methods_on_corrupt_abc_and_rejects_writers() {
    use erek_abc_file::{AccessFlags, Builder, CodeEntity, SourceLang, Type};
    use erek_abc_isa::{Bytecode, EntityId, Imm};

    // Build a 2-method `.abc`: `func_main_0` (healthy) + `decoy_bad` (whose
    // bytecode we corrupt with invalid opcode `0xfe`), PLUS flip the header
    // Adler-32 checksum (`corrupted[8] ^= 0xFF`).
    let mut b = Builder::new();
    b.set_api(12, "");
    let cls = b.add_global_class();
    b.class_set_source_lang(cls, SourceLang::EcmaScript);
    let proto = b.create_proto(Type::Void, &[]);
    let placeholder = EntityId(u16::MAX as u32);

    let s_ok = b.add_string("recovered_forensic_payload");
    let (ok_code, ok_offs) =
        erek_abc_isa::encode(&[Bytecode::LdaStr(placeholder), Bytecode::Return]).unwrap();
    let ok_m = b.class_add_method(
        cls,
        "func_main_0",
        proto,
        AccessFlags::STATIC,
        &ok_code,
        2,
        3,
    );
    b.relocate_code_id(ok_m, ok_offs[0], 0, CodeEntity::String(s_ok))
        .unwrap();

    let marker = [
        Bytecode::Ldai(Imm(0x13)),
        Bytecode::Ldai(Imm(0x37)),
        Bytecode::Ldai(Imm(0x42)),
        Bytecode::Return,
    ];
    let (decoy_code, _) = erek_abc_isa::encode(&marker).unwrap();
    b.class_add_method(
        cls,
        "decoy_bad",
        proto,
        AccessFlags::STATIC,
        &decoy_code,
        1,
        3,
    );
    b.deduplicate();
    let mut corrupted = b.finalize().expect("finalize seed forensic abc");

    let pos = corrupted
        .windows(decoy_code.len())
        .position(|w| w == decoy_code.as_slice())
        .expect("locate decoy_bad code bytes");
    for slot in &mut corrupted[pos..pos + decoy_code.len() - 1] {
        *slot = 0x65; // returnundefined
    }
    corrupted[pos + decoy_code.len() - 1] = 0xfe; // invalid opcode
    corrupted[8] ^= 0xFF; // corrupt Adler-32 header checksum

    let dir = common::tempdir("dispatch-forensic");
    let bad_abc = write_in(&dir, "corrupted.abc", &corrupted);
    let (_, pa_in) = pa_file("dispatch-forensic-pa");
    let hap = write_in(
        &dir,
        "entry.hap",
        &common::hap("entry", &common::tiny_abc()),
    );

    // Without `--forensic`, strict decode rejects `corrupted.abc` with exit code 2.
    for strict_argv in [
        &["erek", "dis", bad_abc.as_str()][..],
        &["erek", "decompile", bad_abc.as_str()][..],
        &["erek", "analyze", bad_abc.as_str()][..],
        &["erek", "taint", bad_abc.as_str(), "--preset", "ohos"][..],
    ] {
        let err = run_argv(strict_argv).expect_err("strict decode must fail on corrupt decoy");
        assert_eq!(err.exit_code(), 2, "{strict_argv:?} -> {err}");
    }

    // With `--forensic`, `dis`, `decompile`, `analyze`, and `taint` recover
    // `func_main_0` on stdout while emitting `[checksum` and `[bytecode` warnings on stderr!
    for (subcmd, expected_stdout) in [
        (
            vec!["dis", "--forensic", bad_abc.as_str()],
            "recovered_forensic_payload",
        ),
        (
            vec!["decompile", "--forensic", bad_abc.as_str()],
            "recovered_forensic_payload",
        ),
        (
            vec!["analyze", "--forensic", "--json", bad_abc.as_str()],
            "\"entry\": \"func_main_0\"",
        ),
        (
            vec![
                "taint",
                "--forensic",
                "--preset",
                "ohos",
                "--json",
                bad_abc.as_str(),
            ],
            "\"module\": \"corrupted\"",
        ),
    ] {
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_erek"))
            .args(&subcmd)
            .output()
            .expect("spawn forensic erek");
        assert!(
            out.status.success(),
            "{subcmd:?} failed: stderr={}",
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8(out.stdout).expect("utf8 stdout");
        let stderr = String::from_utf8(out.stderr).expect("utf8 stderr");
        assert!(
            stdout.contains(expected_stdout),
            "{subcmd:?} stdout missing {expected_stdout:?}:\n{stdout}"
        );
        assert!(
            !stdout.contains("warning:"),
            "{subcmd:?} must never leak warnings onto stdout:\n{stdout}"
        );
        assert!(
            stderr.contains("warning:") && stderr.contains("checksum"),
            "{subcmd:?} stderr missing checksum warning:\n{stderr}"
        );
        assert!(
            stderr.contains("bytecode"),
            "{subcmd:?} stderr missing bytecode warning:\n{stderr}"
        );
    }

    // Writer/non-inspection commands reject `--forensic` cleanly with exit code 1.
    for rejected in [
        &["erek", "rewrite", "--forensic", bad_abc.as_str()][..],
        &["erek", "extract", "--forensic", hap.as_str()][..],
        &["erek", "asm", "--forensic", pa_in.as_str()][..],
        &["erek", "info", "--forensic", bad_abc.as_str()][..],
    ] {
        let err = run_argv(rejected).expect_err("--forensic on unsupported subcommand must fail");
        assert_eq!(err.exit_code(), 1, "{rejected:?} -> {err}");
        assert!(
            err.to_string().contains("--forensic is only supported"),
            "{rejected:?} -> {err}"
        );
    }
}
