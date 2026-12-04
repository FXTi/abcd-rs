//! TOML configuration for `erek taint` (design/cli.md §2, design/analysis.md §3).
//!
//! The schema maps [`erek_taint::TaintConfig`] field-by-field. Example:
//!
//! ```toml
//! # All five analysis toggles default to true (the driver defaults).
//! builtin_summaries = true
//! seed_all_functions = true
//! follow_returns_past_seeds = true
//! native_identity = true
//! ohos_lifecycle = true # (alias: lifecycle_harness = true)
//! max_field_chain = 5   # access-path k-limit (DEFAULT_MAX_FIELD_CHAIN)
//! alias_rung = 2        # 0 | 1 | 2 (see design/analysis.md §2.3)
//! # pta_step_budget = 250000  # optional Rung-2 PTA worklist step cap
//! # ifds_step_budget = 500000 # optional IFDS tabulation step cap
//!
//! # Sources: name-keyed (SourceSpec).
//! [[sources]]
//! kind = "function_params"   # parameters of every function with this name
//! name = "func_main_0"       # "*" = every function
//! # params = [3, 4]          # optional: only these indices; absent = all
//!
//! [[sources]]
//! kind = "global_load"       # every TryGetGlobal(name) result is tainted
//! name = "TAINT"
//!
//! # Sinks: name-keyed (SinkSpec).
//! [[sinks]]
//! kind = "call"              # calls whose callee name candidates match
//! name = "print"             # bare global or qualified ("console.log")
//!
//! # Extra summaries (TaintConfig::extra_summaries): a compact subset of
//! # the full Summary model. Endpoints are strings: "param:N" (0-based
//! # call argument), "any_param_from:N" (any call argument at index >= N),
//! # "base" (receiver), "return" (call result).
//! # Field-chain endpoints are NOT expressible here — FieldKey::Named
//! # needs module-interned symbols, which a module-independent config
//! # file cannot supply (the builtin registry avoids named keys the
//! # same way).
//! [[extra_summaries]]
//! name = "sanitize"
//! arity = 1                  # optional; absent = variadic
//! doc = "returns its argument unchanged"
//! exclusive = false          # optional; true = model is complete
//! callback_param = 2         # optional: mini-gap tag (arg N is a callback)
//! flows = [ { from = "param:0", to = "return" } ]
//! alias_flows = [ { from = "param:0", to = "base" } ]
//! clears = [ "param:1" ]
//! ```
//!
//! An empty (or absent-section) file is legal: it is `TaintConfig`'s
//! defaults with no sources and no sinks — the analysis runs and reports
//! zero hits. Parse and validation failures are USER errors (exit 1)
//! carrying the TOML position.

use erek_taint::{Endpoint, SinkSpec, SourceSpec, Summary, TaintConfig};
use serde::Deserialize;

use crate::CliError;

/// The default access-path k-limit (erek-analysis `DEFAULT_MAX_FIELD_CHAIN`).
fn default_max_field_chain() -> usize {
    erek_analysis::dataflow::heap::DEFAULT_MAX_FIELD_CHAIN
}

/// The driver default for every boolean toggle.
fn driver_default_true() -> bool {
    true
}

/// The driver default alias rung (the whole-module PTA).
fn default_alias_rung() -> u8 {
    2
}

/// The top-level TOML document. Unknown keys are rejected — a typo'd
/// knob must never silently no-op (hard-errors-over-warnings rule).
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct TaintToml {
    /// Optional built-in rule preset (`"ohos"`, `"rn"`, or `"rnoh"`).
    preset: Option<String>,
    /// Taint sources.
    #[serde(default)]
    sources: Vec<SourceToml>,
    /// Taint sinks.
    #[serde(default)]
    sinks: Vec<SinkToml>,
    /// Register the top-20 corpus builtins (default true).
    #[serde(default = "driver_default_true")]
    builtin_summaries: bool,
    /// Seed every function with the zero fact (default true).
    #[serde(default = "driver_default_true")]
    seed_all_functions: bool,
    /// heros `followReturnsPastSeeds` (default true).
    #[serde(default = "driver_default_true")]
    follow_returns_past_seeds: bool,
    /// Unknown-call identity heuristic (default true).
    #[serde(default = "driver_default_true")]
    native_identity: bool,
    /// Synthesize platform lifecycle harness when applicable (default true).
    /// Accepts `ohos_lifecycle`, `rn_lifecycle`, and `lifecycle_harness`.
    #[serde(default, alias = "lifecycle_harness", alias = "rn_lifecycle")]
    ohos_lifecycle: Option<bool>,
    /// Access-path k-limit (default `DEFAULT_MAX_FIELD_CHAIN` = 5).
    #[serde(default = "default_max_field_chain")]
    max_field_chain: usize,
    /// Alias-oracle rung: 0, 1, or 2 (default 2).
    #[serde(default = "default_alias_rung")]
    alias_rung: u8,
    /// Optional Rung-2 pointer-analysis step budget override.
    pta_step_budget: Option<usize>,
    /// Optional IFDS tabulation step budget override.
    ifds_step_budget: Option<usize>,
    /// Extra `(name, arity, summary)` registrations.
    #[serde(default)]
    extra_summaries: Vec<SummaryToml>,
}

/// `[[sources]]` entry — tagged on `kind`, mirroring [`SourceSpec`].
#[derive(Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum SourceToml {
    /// Parameters of every function named `name` are tainted.
    FunctionParams {
        /// The function name (`func_main_0` for module entry points;
        /// `"*"` = every function).
        name: String,
        /// Specific parameter indices; absent = all parameters.
        params: Option<Vec<u16>>,
    },
    /// Every `TryGetGlobal(name)` result is tainted.
    GlobalLoad {
        /// The global's name.
        name: String,
    },
    /// Return value (and trailing `(err, data)` callback data arg) of `name`.
    CallReturn {
        /// Qualified callee name (e.g. `"@ohos.pasteboard.SystemPasteboard.getData"`).
        name: String,
    },
    /// Binding imported from ES module `specifier`.
    ModuleImport {
        /// Module specifier (e.g. `"@ohos.deviceInfo"`).
        specifier: String,
        /// Optional exported binding name; absent = all bindings.
        import_name: Option<String>,
    },
}

/// `[[sinks]]` entry — tagged on `kind`, mirroring [`SinkSpec`].
#[derive(Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum SinkToml {
    /// A call whose callee-name candidates include `name`.
    Call {
        /// The callee name (bare global like `print`, or qualified like
        /// `console.log`).
        name: String,
    },
}

/// `[[extra_summaries]]` entry — the compact TOML subset of [`Summary`]
/// (see the module docs for the field-chain limitation).
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SummaryToml {
    /// The callee name this summary registers under.
    name: String,
    /// Exact argument count; absent = variadic.
    arity: Option<usize>,
    /// Human-readable semantics note (rendered in reports).
    #[serde(default)]
    doc: String,
    /// Complete model: kills the call edge into the callee body.
    #[serde(default)]
    exclusive: bool,
    /// Propagation flows (non-aliasing).
    #[serde(default)]
    flows: Vec<FlowToml>,
    /// Aliasing flows (the reference itself is stored — mutators).
    #[serde(default)]
    alias_flows: Vec<FlowToml>,
    /// Endpoints whose taint is killed.
    #[serde(default)]
    clears: Vec<String>,
    /// Mini-gap tag: the builtin invokes argument N with elements of
    /// the base.
    callback_param: Option<u16>,
}

/// One `{ from, to }` propagation rule.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct FlowToml {
    /// Source endpoint string (`param:N` / `any_param_from:N` / `base`).
    from: String,
    /// Sink endpoint string (`param:N` / `any_param_from:N` / `base` / `return`).
    to: String,
}

/// Parse one endpoint string via [`erek_taint::Endpoint::parse`]. Field-chain
/// endpoints remain rejected in TOML because module-independent config files
/// cannot name module-interned `FieldKey::Named` symbols.
fn endpoint(text: &str) -> Result<Endpoint, CliError> {
    Endpoint::parse(text).map_err(|_| {
        CliError::User(format!(
            "invalid summary endpoint {text:?} (expected \"param:N\", \"any_param_from:N\", \"base\", or \"return\")"
        ))
    })
}

impl FlowToml {
    /// Convert to `(from, to)` endpoints, rejecting the shapes the
    /// summary model itself declares meaningless (`Endpoint::Return` is
    /// never a flow source).
    fn endpoints(&self) -> Result<(Endpoint, Endpoint), CliError> {
        let from = endpoint(&self.from)?;
        let to = endpoint(&self.to)?;
        if !from.is_valid_flow_source() {
            return Err(CliError::User(format!(
                "invalid flow {:?} -> {:?}: \"return\" is never a flow source",
                self.from, self.to
            )));
        }
        Ok((from, to))
    }
}

impl SummaryToml {
    /// Build the [`Summary`] and its registration key.
    fn build(&self) -> Result<(String, Option<usize>, Summary), CliError> {
        let mut summary = Summary::new(&self.doc);
        for f in &self.flows {
            let (from, to) = f.endpoints()?;
            summary = summary.flow(from, to);
        }
        for f in &self.alias_flows {
            let (from, to) = f.endpoints()?;
            summary = summary.alias_flow(from, to);
        }
        for c in &self.clears {
            summary = summary.clear(endpoint(c)?);
        }
        if self.exclusive {
            summary = summary.exclusive();
        }
        if let Some(param) = self.callback_param {
            summary = summary.callback(param);
        }
        Ok((self.name.clone(), self.arity, summary))
    }
}

/// Parse a TOML taint configuration into [`TaintConfig`].
///
/// Errors are [`CliError::User`] (exit 1): TOML parse failures carry the
/// `toml` crate's `line N, column M` position verbatim; semantic
/// failures (bad endpoint strings, `alias_rung` outside 0..=2) name the
/// offending value.
pub fn parse(text: &str) -> Result<TaintConfig, CliError> {
    let raw: TaintToml =
        toml::from_str(text).map_err(|e| CliError::User(format!("invalid taint config: {e}")))?;
    raw.into_config()
}

/// Apply a named preset (`"ohos"`, `"rn"`, or `"rnoh"`) onto `config`, rejecting unknown preset names.
pub fn apply_preset_by_name(config: &mut TaintConfig, preset: &str) -> Result<(), CliError> {
    match preset {
        "ohos" => {
            erek_model_ohos::apply_ohos_preset(config);
            Ok(())
        }
        "rn" => {
            erek_model_rn::apply_rn_preset(config);
            Ok(())
        }
        "rnoh" => {
            erek_model_rnoh::apply_rnoh_preset(config);
            Ok(())
        }
        other => Err(CliError::User(format!(
            "unknown taint preset {other:?} (expected \"ohos\", \"rn\", or \"rnoh\")"
        ))),
    }
}

impl TaintToml {
    /// Validate and lower to the driver's [`TaintConfig`].
    fn into_config(self) -> Result<TaintConfig, CliError> {
        if self.alias_rung > 2 {
            return Err(CliError::User(format!(
                "invalid alias_rung {} (expected 0, 1, or 2)",
                self.alias_rung
            )));
        }
        let sources = self
            .sources
            .into_iter()
            .map(|s| match s {
                SourceToml::FunctionParams { name, params } => {
                    SourceSpec::FunctionParams { name, params }
                }
                SourceToml::GlobalLoad { name } => SourceSpec::GlobalLoad { name },
                SourceToml::CallReturn { name } => SourceSpec::CallReturn { name },
                SourceToml::ModuleImport {
                    specifier,
                    import_name,
                } => SourceSpec::ModuleImport {
                    specifier,
                    import_name,
                },
            })
            .collect();
        let sinks = self
            .sinks
            .into_iter()
            .map(|s| match s {
                SinkToml::Call { name } => SinkSpec::Call { name },
            })
            .collect();
        let mut extra_summaries = Vec::with_capacity(self.extra_summaries.len());
        for s in &self.extra_summaries {
            extra_summaries.push(s.build()?);
        }
        let mut cfg = TaintConfig {
            sources,
            sinks,
            builtin_summaries: self.builtin_summaries,
            extra_summaries,
            seed_all_functions: self.seed_all_functions,
            follow_returns_past_seeds: self.follow_returns_past_seeds,
            native_identity: self.native_identity,
            max_field_chain: self.max_field_chain,
            alias_rung: self.alias_rung,
            pta_step_budget: self.pta_step_budget,
            lifecycle_harness: self.ohos_lifecycle.unwrap_or_else(driver_default_true),
            manifest_json: None,
            ifds_step_budget: self.ifds_step_budget,
            platform_model: None,
        };
        if let Some(preset) = &self.preset {
            apply_preset_by_name(&mut cfg, preset)?;
        }
        if let Some(explicit_lh) = self.ohos_lifecycle {
            cfg.lifecycle_harness = explicit_lh;
        }
        Ok(cfg)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_config_is_the_driver_defaults() {
        let cfg = parse("").unwrap();
        assert!(cfg.sources.is_empty() && cfg.sinks.is_empty());
        assert!(cfg.builtin_summaries);
        assert!(cfg.seed_all_functions);
        assert!(cfg.follow_returns_past_seeds);
        assert!(cfg.native_identity);
        assert_eq!(
            cfg.max_field_chain,
            erek_analysis::dataflow::heap::DEFAULT_MAX_FIELD_CHAIN
        );
        assert_eq!(cfg.alias_rung, 2);
        assert_eq!(cfg.pta_step_budget, None);
        assert_eq!(cfg.ifds_step_budget, None);
        assert!(cfg.lifecycle_harness);
        assert!(cfg.platform_model.is_none());
    }

    #[test]
    fn lifecycle_harness_alias_and_preset_override() {
        let aliased = parse("lifecycle_harness = false").unwrap();
        assert!(!aliased.lifecycle_harness);
        assert!(aliased.platform_model.is_none());

        let preset_only = parse("preset = \"ohos\"").unwrap();
        assert!(preset_only.lifecycle_harness);
        assert!(preset_only.platform_model.is_some());
        assert!(!preset_only.sources.is_empty());
        assert!(!preset_only.sinks.is_empty());

        let preset_override_legacy = parse("preset = \"ohos\"\nohos_lifecycle = false\n").unwrap();
        assert!(!preset_override_legacy.lifecycle_harness);
        assert!(preset_override_legacy.platform_model.is_some());

        let preset_override_alias =
            parse("preset = \"ohos\"\nlifecycle_harness = false\n").unwrap();
        assert!(!preset_override_alias.lifecycle_harness);
        assert!(preset_override_alias.platform_model.is_some());

        let rn_preset_cfg = parse("preset = \"rn\"").unwrap();
        assert!(rn_preset_cfg.lifecycle_harness);
        assert!(rn_preset_cfg.platform_model.is_some());
        assert!(!rn_preset_cfg.sources.is_empty());
        assert!(!rn_preset_cfg.sinks.is_empty());

        let rn_override = parse("preset = \"rn\"\nrn_lifecycle = false\n").unwrap();
        assert!(!rn_override.lifecycle_harness);
        assert!(rn_override.platform_model.is_some());

        let rnoh_preset_cfg = parse("preset = \"rnoh\"").unwrap();
        assert!(rnoh_preset_cfg.lifecycle_harness);
        assert!(rnoh_preset_cfg.platform_model.is_some());
        assert!(!rnoh_preset_cfg.sources.is_empty());
        assert!(!rnoh_preset_cfg.sinks.is_empty());

        let bad = parse("preset = \"bogus\"").unwrap_err();
        assert_eq!(bad.exit_code(), 1);
        assert!(
            bad.to_string()
                .contains("expected \"ohos\", \"rn\", or \"rnoh\""),
            "{bad}"
        );
    }

    #[test]
    fn full_config_round_trips() {
        let cfg = parse(
            r##"
            builtin_summaries = false
            alias_rung = 1
            pta_step_budget = 12345
            ifds_step_budget = 67890
            max_field_chain = 3

            [[sources]]
            kind = "function_params"
            name = "func_main_0"
            params = [3, 4]

            [[sources]]
            kind = "global_load"
            name = "TAINT"

            [[sinks]]
            kind = "call"
            name = "print"

            [[extra_summaries]]
            name = "sanitize"
            arity = 1
            doc = "identity"
            flows = [ { from = "param:0", to = "return" } ]
            clears = [ "base" ]
            exclusive = true
            callback_param = 2
            "##,
        )
        .unwrap();
        assert_eq!(cfg.sources.len(), 2);
        assert_eq!(
            cfg.sources[0],
            SourceSpec::FunctionParams {
                name: "func_main_0".to_string(),
                params: Some(vec![3, 4]),
            }
        );
        assert_eq!(
            cfg.sources[1],
            SourceSpec::GlobalLoad {
                name: "TAINT".to_string()
            }
        );
        assert_eq!(
            cfg.sinks,
            vec![SinkSpec::Call {
                name: "print".to_string()
            }]
        );
        assert!(!cfg.builtin_summaries);
        assert_eq!(cfg.alias_rung, 1);
        assert_eq!(cfg.pta_step_budget, Some(12345));
        assert_eq!(cfg.ifds_step_budget, Some(67890));
        assert_eq!(cfg.max_field_chain, 3);
        let (name, arity, summary) = &cfg.extra_summaries[0];
        assert_eq!(name, "sanitize");
        assert_eq!(*arity, Some(1));
        assert_eq!(summary.doc, "identity");
        assert!(summary.exclusive);
        assert_eq!(summary.flows.len(), 1);
        assert_eq!(summary.clears, vec![Endpoint::Base]);
        assert!(summary.callback.is_some());
    }

    #[test]
    fn bad_toml_is_a_user_error_with_position() {
        let err = parse("kind = [").unwrap_err();
        assert_eq!(err.exit_code(), 1);
        let msg = err.to_string();
        assert!(msg.contains("line"), "{msg}");
        assert!(msg.contains("column"), "{msg}");
    }

    #[test]
    fn wrong_field_type_is_a_user_error_with_position() {
        let err = parse("max_field_chain = \"five\"").unwrap_err();
        assert_eq!(err.exit_code(), 1);
        let msg = err.to_string();
        assert!(msg.contains("line"), "{msg}");
    }

    #[test]
    fn unknown_keys_are_rejected() {
        let err = parse("surces = []").unwrap_err();
        assert_eq!(err.exit_code(), 1);
        assert!(err.to_string().contains("surces"), "{err}");
    }

    #[test]
    fn unknown_source_kind_is_rejected() {
        let err = parse("[[sources]]\nkind = \"env\"\nname = \"x\"").unwrap_err();
        assert_eq!(err.exit_code(), 1);
    }

    #[test]
    fn alias_rung_out_of_range_is_a_user_error() {
        let err = parse("alias_rung = 3").unwrap_err();
        assert_eq!(err.exit_code(), 1);
        assert!(err.to_string().contains("alias_rung"), "{err}");
    }

    #[test]
    fn pta_step_budget_rejects_bad_types() {
        let err = parse("pta_step_budget = -1").unwrap_err();
        assert_eq!(err.exit_code(), 1);
        let err = parse("pta_step_budget = \"lots\"").unwrap_err();
        assert_eq!(err.exit_code(), 1);
    }

    #[test]
    fn ifds_step_budget_rejects_bad_types() {
        let err = parse("ifds_step_budget = -1").unwrap_err();
        assert_eq!(err.exit_code(), 1);
        let err = parse("ifds_step_budget = \"lots\"").unwrap_err();
        assert_eq!(err.exit_code(), 1);
    }

    #[test]
    fn return_as_flow_source_is_rejected() {
        let err = parse(
            r#"[[extra_summaries]]
            name = "x"
            flows = [ { from = "return", to = "base" } ]
            "#,
        )
        .unwrap_err();
        assert_eq!(err.exit_code(), 1);
        assert!(err.to_string().contains("never a flow source"), "{err}");
    }

    #[test]
    fn bad_endpoint_string_is_a_user_error() {
        let err = parse(
            r#"[[extra_summaries]]
            name = "x"
            flows = [ { from = "param:0", to = "result" } ]
            "#,
        )
        .unwrap_err();
        assert_eq!(err.exit_code(), 1);
        let msg = err.to_string();
        assert!(msg.contains("invalid summary endpoint"), "{msg}");
        assert!(msg.contains("any_param_from:N"), "{msg}");
    }

    #[test]
    fn any_param_from_endpoint_parses_and_rejects_bad_indices() {
        let cfg = parse(
            r#"[[extra_summaries]]
            name = "variadic"
            flows = [ { from = "any_param_from:0", to = "return" } ]
            alias_flows = [ { from = "any_param_from:1", to = "param:0" } ]
            clears = [ "any_param_from:2" ]
            "#,
        )
        .unwrap();
        let (_, _, summary) = &cfg.extra_summaries[0];
        assert_eq!(summary.flows.len(), 2);
        assert_eq!(summary.flows[0].from, Endpoint::AnyParamFrom(0));
        assert_eq!(summary.flows[0].to, Endpoint::Return);
        assert!(!summary.flows[0].is_alias);
        assert_eq!(summary.flows[1].from, Endpoint::AnyParamFrom(1));
        assert_eq!(summary.flows[1].to, Endpoint::Param(0));
        assert!(summary.flows[1].is_alias);
        assert_eq!(summary.clears, vec![Endpoint::AnyParamFrom(2)]);

        for bad in [
            "any_param_from:",
            "any_param_from:-1",
            "any_param_from:65536",
            "any_param_from:abc",
        ] {
            let err = parse(&format!(
                "[[extra_summaries]]\nname = \"x\"\nflows = [ {{ from = {bad:?}, to = \"return\" }} ]\n"
            ))
            .unwrap_err();
            assert_eq!(err.exit_code(), 1);
            assert!(err.to_string().contains("any_param_from:N"), "{err}");
        }
    }
}
