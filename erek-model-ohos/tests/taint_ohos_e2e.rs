//! End-to-end OpenHarmony / ArkUI taint integration suites (including `.abc` lift -> taint).

#![allow(
    dead_code,
    unused_imports,
    reason = "shared test harness helpers and re-exports across topic submodules"
)]

#[path = "taint_e2e_suite/common.rs"]
pub(crate) mod taint_common;

use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::{CallKind, FuncId, Module, Op, ValueId};
use erek_model_ohos::{
    OHOS_SPECIFIER_POLICY, attach_ohos_model, plan_ohos_entry_model, synthesize_ohos_harness,
};
use erek_taint::{SinkSpec, SourceSpec, TaintConfig, TaintReport};

pub(crate) mod i94_helpers {
    use crate::taint_common::*;
    use erek_ir::{CallKind, Module, Op, ValueId};
    use erek_model_ohos::attach_ohos_model;
    use erek_taint::{SinkSpec, SourceSpec, TaintConfig};

    pub(crate) fn std_config_at(rung: u8) -> TaintConfig {
        let mut cfg = TaintConfig {
            sources: vec![SourceSpec::FunctionParams {
                name: "func_main_0".to_owned(),
                params: None,
            }],
            sinks: vec![SinkSpec::Call {
                name: "print".to_owned(),
            }],
            builtin_summaries: false,
            alias_rung: rung,
            ..TaintConfig::default()
        };
        attach_ohos_model(&mut cfg);
        cfg
    }

    pub(crate) fn emit_print(m: &mut Module, b: erek_ir::BlockId, arg: ValueId) -> erek_ir::InstId {
        let p = try_get_global(m, b, "print");
        push_inst(
            m,
            b,
            Op::Call {
                callee: p,
                this: None,
                args: vec![arg],
                kind: CallKind::Dynamic,
            },
        )
    }
}

pub(crate) fn ohos_run_taint(m: &Module, cfg: &TaintConfig) -> TaintReport {
    if cfg.platform_model.is_some() {
        erek_taint::run_taint(m, cfg)
    } else {
        let mut c = cfg.clone();
        attach_ohos_model(&mut c);
        erek_taint::run_taint(m, &c)
    }
}

pub(crate) fn synth_cloned(m: &Module, manifest_json: Option<&str>) -> Option<(Module, FuncId)> {
    let links = ModuleLinkTable::build_with_policy(m, None, OHOS_SPECIFIER_POLICY);
    let plan = plan_ohos_entry_model(m, &links, manifest_json);
    if !plan.needs_harness() {
        return None;
    }
    let mut aug = m.clone();
    let harness = synthesize_ohos_harness(&mut aug, &links, manifest_json);
    harness.func.map(|fid| (aug, fid))
}

#[path = "taint_e2e_suite/evolution_viewpu.rs"]
mod evolution_viewpu;
#[path = "taint_e2e_suite/ohos_steady_state_and_api.rs"]
mod ohos_steady_state_and_api;
#[path = "taint_e2e_suite/regressions_soundness.rs"]
mod regressions_soundness;
#[path = "taint_e2e_suite/scaling_and_singleton.rs"]
mod scaling_and_singleton;
#[path = "taint_e2e_suite/scopes_and_esm.rs"]
mod scopes_and_esm;
#[path = "taint_e2e_suite/telemetry_and_abc_lift.rs"]
mod telemetry_and_abc_lift;
#[path = "taint_e2e_suite/viewpu_overflow_and_apply.rs"]
mod viewpu_overflow_and_apply;
