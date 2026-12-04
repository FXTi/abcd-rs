//! Command-line definition (clap derive) for the `erek` binary.
//!
//! Kept separate from `main` so argument-parsing unit tests can drive
//! [`Cli::try_parse_from`] without spawning a process.

// `clap` derive uses `///` doc comments verbatim as terminal `--help` prose,
// where `[opt]` and `<module-name>` are CLI notation rather than intra-doc
// links or HTML tags.
#![allow(
    rustdoc::broken_intra_doc_links,
    rustdoc::invalid_html_tags,
    reason = "clap derive uses doc comments verbatim as terminal --help prose where [opt] and <module-name> are CLI notation"
)]

use std::path::PathBuf;

use clap::{Args, Parser, Subcommand};

/// ArkCompiler (.abc) and Meta Hermes / React Native (.hbc) bytecode toolkit.
#[derive(Debug, Parser)]
#[command(
    name = "erek",
    version,
    about = "ArkCompiler (.abc) and Meta Hermes / React Native (.hbc) toolkit: extract / info / dis / asm / decompile / rewrite / analyze / taint",
    long_about = "ArkCompiler (.abc) and Meta Hermes / React Native (.hbc) bytecode toolkit.\n\nEvery command that takes bytecode accepts bare .abc/.hbc files (including\n.bundle/.jsbundle/.js Hermes bundles) and multi-platform containers\n(.hap/.hsp/.app/.hqf/.apk/.aab/.ipa); the input kind is sniffed by magic bytes.\nMulti-module containers require --module <name> or --all."
)]
pub struct Cli {
    /// Best-effort forensic decode mode for packed or partially corrupted .abc/.hbc
    /// inputs (supported on read-only commands: dis, decompile, analyze, taint).
    #[arg(long, global = true)]
    pub forensic: bool,

    /// Number of worker threads for parallel stages (defaults to host CPU count;
    /// must be >= 1).
    #[arg(short = 'j', long = "jobs", global = true, value_name = "N")]
    pub jobs: Option<usize>,

    /// Emit per-phase wall-clock timings to stderr without altering stdout.
    #[arg(long = "timings", global = true)]
    pub timings: bool,

    /// The subcommand to run.
    #[command(subcommand)]
    pub command: Command,
}

/// Top-level subcommands.
#[derive(Debug, Subcommand)]
pub enum Command {
    /// Extract .abc/.hbc bytecode (and module.json) from a container.
    Extract(ExtractArgs),
    /// Print a summary of an .abc/.hbc file or bytecode-carrying container.
    Info(InfoArgs),
    /// Disassemble .abc to pandasm .pa or .hbc to Hermes .hasm text.
    Dis(DisArgs),
    /// Assemble pandasm .pa text into .abc (round-trip direction of dis).
    Asm(AsmArgs),
    /// Decompile bytecode to JavaScript / TypeScript / ArkTS.
    Decompile(DecompileArgs),
    /// Rewrite .abc or .hbc (v84–v99 -> v99) bytecode through the lift→[opt]→lower pipeline.
    Rewrite(RewriteArgs),
    /// Static analysis report (call graph, dominators, pointer analysis).
    Analyze(AnalyzeArgs),
    /// Taint analysis driven by a built-in preset and/or TOML config file.
    Taint(TaintArgs),
}

/// Module-selection flags shared by commands that consume bytecode.
#[derive(Debug, Default, Args)]
pub struct SelectArgs {
    /// Select a single module of a multi-module container by name.
    #[arg(long, value_name = "NAME", conflicts_with = "all")]
    pub module: Option<String>,
    /// Select every module of a multi-module container.
    #[arg(long)]
    pub all: bool,
}

/// `erek extract <container> [-o DIR]`.
#[derive(Debug, Args)]
pub struct ExtractArgs {
    /// Container file (.hap/.hsp/.app/.hqf/.apk/.aab/.ipa) to extract bytecode from.
    pub container: PathBuf,
    /// Output directory (created if missing). Defaults to the current
    /// directory. Existing files are never overwritten without --force.
    #[arg(short = 'o', long = "out-dir", value_name = "DIR")]
    pub out_dir: Option<PathBuf>,
    /// Overwrite existing output files.
    #[arg(long)]
    pub force: bool,
}

/// `erek info [--verify] [--json] <input>`.
#[derive(Debug, Args)]
pub struct InfoArgs {
    /// Input file: bare .abc/.hbc or a container (.hap/.hsp/.app/.hqf/.apk/.aab/.ipa).
    pub input: PathBuf,
    /// Fully decode the file and verify every method's bytecode stream;
    /// the exit code carries the verdict (0 pass, 2 fail).
    #[arg(long)]
    pub verify: bool,
    /// Emit a machine-readable JSON report instead of text.
    #[arg(long)]
    pub json: bool,
    /// Module selection for multi-module containers.
    #[command(flatten)]
    pub select: SelectArgs,
}

/// `erek dis <input> [-o out.pa|out.hasm]`.
#[derive(Debug, Args)]
pub struct DisArgs {
    /// Input file: bare .abc/.hbc or a container (.hap/.hsp/.app/.hqf/.apk/.aab/.ipa).
    pub input: PathBuf,
    /// Output path. With a single module this is the .pa/.hasm file (stdout if
    /// omitted); with --all this is a directory receiving
    /// <module-name>.pa / <module-name>.hasm per module and is required.
    #[arg(short = 'o', long = "output", value_name = "PATH")]
    pub output: Option<PathBuf>,
    /// Module selection for multi-module containers.
    #[command(flatten)]
    pub select: SelectArgs,
}

/// `erek asm <input.pa> [-o out.abc] [--version M.m.p.b] [--check]`.
#[derive(Debug, Args)]
pub struct AsmArgs {
    /// Pandasm text file to assemble.
    pub input: PathBuf,
    /// Output .abc path (stdout if omitted).
    #[arg(short = 'o', long = "output", value_name = "PATH")]
    pub output: Option<PathBuf>,
    /// .abc format version to write (a .pa carries no version; defaults to
    /// the current version, matching upstream ark_asm).
    #[arg(long, value_name = "M.m.p.b", value_parser = parse_version)]
    pub version: Option<erek_abc_file::Version>,
    /// Re-decode the emitted bytes before they leave the process
    /// (writer self-check; a failure is a tool error and nothing is
    /// written).
    #[arg(long)]
    pub check: bool,
}

/// Parse a `major.minor.patch.build` version string.
fn parse_version(s: &str) -> Result<erek_abc_file::Version, String> {
    let parts: Vec<&str> = s.split('.').collect();
    if parts.len() != 4 {
        return Err(format!("expected four dot-separated numbers, got {s:?}"));
    }
    let mut bytes = [0u8; 4];
    for (slot, part) in bytes.iter_mut().zip(parts) {
        *slot = part
            .parse::<u8>()
            .map_err(|_| format!("{part:?} is not a number in 0..=255"))?;
    }
    Ok(erek_abc_file::Version::new(
        bytes[0], bytes[1], bytes[2], bytes[3],
    ))
}

/// `erek rewrite <input> [-o out.abc|out.hbc] [--opt] [--check]`.
#[derive(Debug, Args)]
pub struct RewriteArgs {
    /// Input file: bare .abc/.hbc or a container (.hap/.hsp/.app/.hqf/.apk/.aab/.ipa).
    /// .abc inputs are rewritten in-place onto their container; .hbc inputs (v84–v99)
    /// are lowered into Hermes V1 v99 bytecode.
    pub input: PathBuf,
    /// Output path. With a single module this is the .abc/.hbc file (stdout if
    /// omitted); with --all this is a directory receiving
    /// <module-name>.abc / <module-name>.hbc per module and is required.
    #[arg(short = 'o', long = "output", value_name = "PATH")]
    pub output: Option<PathBuf>,
    /// Run the erek-opt optimization pipeline between lift and lower.
    #[arg(long)]
    pub opt: bool,
    /// Re-decode, re-lift, and re-verify the emitted bytes before they leave
    /// the process (writer self-check; a failure is a tool error and nothing
    /// is written).
    #[arg(long)]
    pub check: bool,
    /// Module selection for multi-module containers.
    #[command(flatten)]
    pub select: SelectArgs,
}

/// `erek analyze <input> [--callgraph] [--dominators] [--pta] [--alias-rung <0|1|2>] [--pta-budget <STEPS>] [--json]`.
#[derive(Debug, Args)]
pub struct AnalyzeArgs {
    /// Input file: bare .abc/.hbc or a container (.hap/.hsp/.app/.hqf/.apk/.aab/.ipa).
    pub input: PathBuf,
    /// Include the per-function call-site listing with resolved targets.
    #[arg(long)]
    pub callgraph: bool,
    /// Include the per-function immediate-dominator tree.
    #[arg(long)]
    pub dominators: bool,
    /// Run Rung-2 pointer analysis (`pta::analyze`) to refine the call graph
    /// and report PTA telemetry.
    #[arg(long)]
    pub pta: bool,
    /// Call-graph / alias rung (`0` = base CallGraph, `1` = Rung-1 demand
    /// alias, `2` = Rung-2 PTA).
    #[arg(
        long = "alias-rung",
        value_name = "0|1|2",
        value_parser = clap::value_parser!(u8).range(0..=2)
    )]
    pub alias_rung: Option<u8>,
    /// Override `PtaConfig::step_budget` when `--pta` or `--alias-rung 2` is
    /// active.
    #[arg(long = "pta-budget", value_name = "STEPS")]
    pub pta_budget: Option<usize>,
    /// Emit a machine-readable JSON report instead of text.
    #[arg(long)]
    pub json: bool,
    /// Module selection for multi-module containers.
    #[command(flatten)]
    pub select: SelectArgs,
}

/// `erek taint <input> [--config <PATH>] [--preset <NAME>] [--link-modules] [--alias-rung <0|1|2>] [--pta-budget <STEPS>] [--ifds-budget <STEPS>] [--json]`.
#[derive(Debug, Args)]
pub struct TaintArgs {
    /// Input file: bare .abc/.hbc or a container (.hap/.hsp/.app/.hqf/.apk/.aab/.ipa).
    pub input: PathBuf,
    /// TOML taint configuration (sources, sinks, summaries). Optional when
    /// --preset is given; when both are passed, preset rules merge with the
    /// TOML config.
    #[arg(long, value_name = "PATH", required_unless_present = "preset")]
    pub config: Option<PathBuf>,
    /// Built-in taint rule preset (`ohos` for OpenHarmony, `rn` for React Native / Metro, or `rnoh` for hybrid RNOH).
    #[arg(long, value_name = "NAME")]
    pub preset: Option<String>,
    /// Link all selected container modules (`--all`) into a single unified IR
    /// module so cross-container `@bundle:` imports resolve end-to-end.
    #[arg(long = "link-modules")]
    pub link_modules: bool,
    /// Override `TaintConfig::alias_rung` (`0` = local def-chain, `1` = demand
    /// alias, `2` = k=1 PTA) from TOML/preset.
    #[arg(
        long = "alias-rung",
        value_name = "0|1|2",
        value_parser = clap::value_parser!(u8).range(0..=2)
    )]
    pub alias_rung: Option<u8>,
    /// Override `TaintConfig::pta_step_budget` when supplied.
    #[arg(long = "pta-budget", value_name = "STEPS")]
    pub pta_budget: Option<usize>,
    /// Override `TaintConfig::ifds_step_budget` when supplied.
    #[arg(long = "ifds-budget", value_name = "STEPS")]
    pub ifds_budget: Option<usize>,
    /// Emit a machine-readable JSON report instead of text.
    #[arg(long)]
    pub json: bool,
    /// Module selection for multi-module containers.
    #[command(flatten)]
    pub select: SelectArgs,
}

/// `erek decompile <input> [-o out.js] [--ts] [--line-anchors] [--split-modules] [--arkui]`.
#[derive(Debug, Args)]
pub struct DecompileArgs {
    /// Input file: bare .abc/.hbc or a container (.hap/.hsp/.app/.hqf/.apk/.aab/.ipa).
    pub input: PathBuf,
    /// Output path. With a single module this is the .js file (stdout if
    /// omitted); with --all or --split-modules this is an output directory
    /// and is required.
    #[arg(short = 'o', long = "output", value_name = "PATH")]
    pub output: Option<PathBuf>,
    /// Emit TypeScript annotations where the file format carries signature
    /// metadata (≤11-format files only; bare parameter lists elsewhere).
    #[arg(long)]
    pub ts: bool,
    /// Print `// line N` anchors before statements with a source location.
    #[arg(long = "line-anchors")]
    pub line_anchors: bool,
    /// Append a `func_main_0.call(this);` entry-point invocation after the
    /// top-level functions (off by default: human-facing output stays clean).
    #[arg(long = "call-entry")]
    pub call_entry: bool,
    /// Reconstruct a `--merge-abc` or React Native Metro `.hbc` bundle into a
    /// multi-file directory tree (`.js`/`.ts`/`.ets` and `.json`) under `-o <DIR>`.
    #[arg(long = "split-modules")]
    pub split_modules: bool,
    /// Reconstruct OpenHarmony ArkUI declarative `@Entry` / `@Component struct`
    /// and `build()` syntax from `ViewPU` / `View` classes.
    #[arg(long)]
    pub arkui: bool,
    /// Module selection for multi-module containers.
    #[command(flatten)]
    pub select: SelectArgs,
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(argv: &[&str]) -> Result<Cli, clap::Error> {
        Cli::try_parse_from(argv)
    }

    // ---- extract ----

    #[test]
    fn extract_minimal() {
        let cli = parse(&["erek", "extract", "app.hap"]).unwrap();
        let Command::Extract(a) = cli.command else {
            panic!("expected extract");
        };
        assert_eq!(a.container, PathBuf::from("app.hap"));
        assert_eq!(a.out_dir, None);
        assert!(!a.force);
    }

    #[test]
    fn extract_out_dir_and_force() {
        let cli = parse(&["erek", "extract", "a.app", "-o", "out", "--force"]).unwrap();
        let Command::Extract(a) = cli.command else {
            panic!("expected extract");
        };
        assert_eq!(a.out_dir, Some(PathBuf::from("out")));
        assert!(a.force);
    }

    #[test]
    fn extract_missing_container_is_error() {
        assert!(parse(&["erek", "extract"]).is_err());
    }

    #[test]
    fn extract_rejects_module_flag() {
        // Module selection belongs to bytecode-consuming commands; extract
        // always writes every module.
        assert!(parse(&["erek", "extract", "a.app", "--module", "entry"]).is_err());
        assert!(parse(&["erek", "extract", "a.app", "--all"]).is_err());
    }

    // ---- info ----

    #[test]
    fn info_minimal() {
        let cli = parse(&["erek", "info", "modules.abc"]).unwrap();
        let Command::Info(a) = cli.command else {
            panic!("expected info");
        };
        assert_eq!(a.input, PathBuf::from("modules.abc"));
        assert!(!a.verify);
        assert!(!a.json);
        assert_eq!(a.select.module, None);
        assert!(!a.select.all);
    }

    #[test]
    fn info_all_flags() {
        let cli = parse(&["erek", "info", "--verify", "--json", "x.abc"]).unwrap();
        let Command::Info(a) = cli.command else {
            panic!("expected info");
        };
        assert!(a.verify && a.json);
    }

    #[test]
    fn info_module_selection() {
        let cli = parse(&["erek", "info", "a.app", "--module", "entry"]).unwrap();
        let Command::Info(a) = cli.command else {
            panic!("expected info");
        };
        assert_eq!(a.select.module.as_deref(), Some("entry"));
    }

    #[test]
    fn info_module_and_all_conflict() {
        assert!(parse(&["erek", "info", "a.app", "--module", "entry", "--all"]).is_err());
    }

    #[test]
    fn info_missing_input_is_error() {
        assert!(parse(&["erek", "info"]).is_err());
    }

    // ---- decompile ----

    #[test]
    fn decompile_minimal() {
        let cli = parse(&["erek", "decompile", "modules.abc"]).unwrap();
        let Command::Decompile(a) = cli.command else {
            panic!("expected decompile");
        };
        assert_eq!(a.input, PathBuf::from("modules.abc"));
        assert_eq!(a.output, None);
        assert!(!a.ts && !a.line_anchors && !a.call_entry);
    }

    #[test]
    fn decompile_all_emit_flags() {
        let cli = parse(&[
            "erek",
            "decompile",
            "m.abc",
            "-o",
            "out.js",
            "--ts",
            "--line-anchors",
            "--call-entry",
        ])
        .unwrap();
        let Command::Decompile(a) = cli.command else {
            panic!("expected decompile");
        };
        assert_eq!(a.output, Some(PathBuf::from("out.js")));
        assert!(a.ts && a.line_anchors && a.call_entry);
    }

    #[test]
    fn decompile_module_selection() {
        let cli = parse(&["erek", "decompile", "a.app", "--all", "-o", "outdir"]).unwrap();
        let Command::Decompile(a) = cli.command else {
            panic!("expected decompile");
        };
        assert!(a.select.all);
        assert_eq!(a.output, Some(PathBuf::from("outdir")));
    }

    #[test]
    fn decompile_module_and_all_conflict() {
        assert!(parse(&["erek", "decompile", "a.app", "--module", "entry", "--all"]).is_err());
    }

    #[test]
    fn decompile_missing_input_is_error() {
        assert!(parse(&["erek", "decompile", "--ts"]).is_err());
    }

    // ---- top level ----

    #[test]
    fn no_subcommand_is_error() {
        assert!(parse(&["erek"]).is_err());
    }

    #[test]
    fn unknown_subcommand_is_error() {
        assert!(parse(&["erek", "frobnicate", "x.abc"]).is_err());
    }

    // ---- dis ----

    #[test]
    fn dis_minimal() {
        let cli = parse(&["erek", "dis", "modules.abc"]).unwrap();
        let Command::Dis(a) = cli.command else {
            panic!("expected dis");
        };
        assert_eq!(a.input, PathBuf::from("modules.abc"));
        assert_eq!(a.output, None);
        assert_eq!(a.select.module, None);
        assert!(!a.select.all);
    }

    #[test]
    fn dis_all_with_out_dir() {
        let cli = parse(&["erek", "dis", "a.app", "--all", "-o", "outdir"]).unwrap();
        let Command::Dis(a) = cli.command else {
            panic!("expected dis");
        };
        assert!(a.select.all);
        assert_eq!(a.output, Some(PathBuf::from("outdir")));
    }

    // ---- rewrite ----

    #[test]
    fn rewrite_minimal() {
        let cli = parse(&["erek", "rewrite", "m.abc"]).unwrap();
        let Command::Rewrite(a) = cli.command else {
            panic!("expected rewrite");
        };
        assert_eq!(a.input, PathBuf::from("m.abc"));
        assert!(!a.opt && !a.check);
        assert_eq!(a.output, None);
    }

    #[test]
    fn rewrite_all_flags() {
        let cli = parse(&[
            "erek", "rewrite", "m.abc", "--opt", "--check", "-o", "out.abc",
        ])
        .unwrap();
        let Command::Rewrite(a) = cli.command else {
            panic!("expected rewrite");
        };
        assert!(a.opt && a.check);
        assert_eq!(a.output, Some(PathBuf::from("out.abc")));
    }

    // ---- analyze ----

    #[test]
    fn analyze_minimal() {
        let cli = parse(&["erek", "analyze", "m.abc"]).unwrap();
        let Command::Analyze(a) = cli.command else {
            panic!("expected analyze");
        };
        assert!(!a.callgraph && !a.dominators && !a.pta && !a.json);
        assert_eq!(a.alias_rung, None);
        assert_eq!(a.pta_budget, None);
    }

    #[test]
    fn analyze_all_flags() {
        let cli = parse(&[
            "erek",
            "analyze",
            "m.abc",
            "--callgraph",
            "--dominators",
            "--pta",
            "--alias-rung",
            "2",
            "--pta-budget",
            "500",
            "--json",
        ])
        .unwrap();
        let Command::Analyze(a) = cli.command else {
            panic!("expected analyze");
        };
        assert!(a.callgraph && a.dominators && a.pta && a.json);
        assert_eq!(a.alias_rung, Some(2));
        assert_eq!(a.pta_budget, Some(500));
    }

    #[test]
    fn analyze_alias_rung_bounds_and_pta_budget_validation() {
        for rung in ["0", "1", "2"] {
            let cli = parse(&["erek", "analyze", "m.abc", "--alias-rung", rung]).unwrap();
            let Command::Analyze(a) = cli.command else {
                panic!("expected analyze");
            };
            assert_eq!(a.alias_rung, Some(rung.parse().unwrap()));
        }
        assert!(parse(&["erek", "analyze", "m.abc", "--alias-rung", "3"]).is_err());
        assert!(parse(&["erek", "analyze", "m.abc", "--alias-rung", "nope"]).is_err());
        assert!(parse(&["erek", "analyze", "m.abc", "--pta-budget", "nope"]).is_err());
    }

    // ---- taint ----

    #[test]
    fn taint_requires_config() {
        assert!(parse(&["erek", "taint", "m.abc"]).is_err());
        let cli = parse(&["erek", "taint", "m.abc", "--config", "t.toml", "--json"]).unwrap();
        let Command::Taint(a) = cli.command else {
            panic!("expected taint");
        };
        assert_eq!(a.config, Some(PathBuf::from("t.toml")));
        assert_eq!(a.preset, None);
        assert!(!a.link_modules);
        assert_eq!(a.alias_rung, None);
        assert_eq!(a.pta_budget, None);
        assert_eq!(a.ifds_budget, None);
        assert!(a.json);
    }

    #[test]
    fn taint_preset_and_link_modules() {
        let cli = parse(&[
            "erek",
            "taint",
            "app.app",
            "--all",
            "--link-modules",
            "--preset",
            "ohos",
            "--json",
        ])
        .unwrap();
        let Command::Taint(a) = cli.command else {
            panic!("expected taint");
        };
        assert_eq!(a.config, None);
        assert_eq!(a.preset.as_deref(), Some("ohos"));
        assert!(a.link_modules && a.select.all && a.json);
    }

    #[test]
    fn taint_alias_rung_and_pta_budget_flags() {
        for rung in ["0", "1", "2"] {
            let cli = parse(&[
                "erek",
                "taint",
                "m.abc",
                "--preset",
                "ohos",
                "--alias-rung",
                rung,
                "--pta-budget",
                "42",
                "--ifds-budget",
                "99",
            ])
            .unwrap();
            let Command::Taint(a) = cli.command else {
                panic!("expected taint");
            };
            assert_eq!(a.alias_rung, Some(rung.parse().unwrap()));
            assert_eq!(a.pta_budget, Some(42));
            assert_eq!(a.ifds_budget, Some(99));
        }
        assert!(
            parse(&[
                "erek",
                "taint",
                "m.abc",
                "--preset",
                "ohos",
                "--alias-rung",
                "3"
            ])
            .is_err()
        );
        assert!(
            parse(&[
                "erek",
                "taint",
                "m.abc",
                "--preset",
                "ohos",
                "--pta-budget",
                "bad",
            ])
            .is_err()
        );
        assert!(
            parse(&[
                "erek",
                "taint",
                "m.abc",
                "--preset",
                "ohos",
                "--ifds-budget",
                "bad",
            ])
            .is_err()
        );
        assert!(
            parse(&[
                "erek",
                "taint",
                "m.abc",
                "--preset",
                "ohos",
                "--ifds-budget",
                "-1",
            ])
            .is_err()
        );
    }

    // ---- asm ----

    #[test]
    fn asm_minimal() {
        let cli = parse(&["erek", "asm", "input.pa"]).unwrap();
        let Command::Asm(a) = cli.command else {
            panic!("expected asm");
        };
        assert_eq!(a.input, PathBuf::from("input.pa"));
        assert_eq!(a.output, None);
        assert_eq!(a.version, None);
        assert!(!a.check);
    }

    #[test]
    fn asm_version_and_check() {
        let cli = parse(&[
            "erek",
            "asm",
            "x.pa",
            "--version",
            "12.0.6.0",
            "--check",
            "-o",
            "x.abc",
        ])
        .unwrap();
        let Command::Asm(a) = cli.command else {
            panic!("expected asm");
        };
        assert_eq!(a.version, Some(erek_abc_file::Version::new(12, 0, 6, 0)));
        assert!(a.check);
        assert_eq!(a.output, Some(PathBuf::from("x.abc")));
    }

    #[test]
    fn asm_bad_version_is_error() {
        assert!(parse(&["erek", "asm", "x.pa", "--version", "12.0"]).is_err());
        assert!(parse(&["erek", "asm", "x.pa", "--version", "a.b.c.d"]).is_err());
        assert!(parse(&["erek", "asm", "x.pa", "--version", "1.2.3.256"]).is_err());
    }

    // ---- global flags (--jobs / --timings / --forensic) ----

    #[test]
    fn global_flags_parse_before_and_after_subcommand() {
        let before = parse(&[
            "erek",
            "-j",
            "2",
            "--timings",
            "--forensic",
            "dis",
            "modules.abc",
        ])
        .unwrap();
        assert_eq!(before.jobs, Some(2));
        assert!(before.timings);
        assert!(before.forensic);

        let after = parse(&[
            "erek",
            "decompile",
            "modules.abc",
            "--jobs",
            "4",
            "--timings",
            "--forensic",
        ])
        .unwrap();
        assert_eq!(after.jobs, Some(4));
        assert!(after.timings);
        assert!(after.forensic);

        let defaults = parse(&["erek", "dis", "modules.abc"]).unwrap();
        assert_eq!(defaults.jobs, None);
        assert!(!defaults.timings);
        assert!(!defaults.forensic);
    }
}
