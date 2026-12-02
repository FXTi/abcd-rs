# `erek-model-ohos`

OpenHarmony / HarmonyOS NEXT platform model pack for `erek` (`ADR-26` §3).

`erek-model-ohos` layers OpenHarmony Stage/FA lifecycle, ArkUI V1/V2 reactive state, `AppStorage` / `LocalStorage` channels, and OHMUrl / OHPM specifier semantics cleanly on top of the engine-neutral `erek-ir` + `erek-analysis` + `erek-taint` core (and optionally `erek-decompile` under `feature = "decompile"`). Core analysis and decompilation passes remain 100% framework-agnostic and monomorphic (`0` `dyn Trait`) on hot solver loops.

---

## Dependency Ring & Feature Flags

- **Default dependencies**: `erek-ir`, `erek-analysis`, `erek-taint`, `serde_json` (`#![forbid(unsafe_code)]`, zero `*-sys`).
- **Optional feature `decompile`**: enables `erek-model-ohos::decompile` (`dep:erek-decompile`) for ArkTS `@Entry` / `@Component` struct & decorator recovery (`ArkUiDecompileExtension`, `arkui_emit_options`) and OHMUrl multi-file workspace splitting (`OHOS_SPLIT_POLICY`).

---

## Module Layout

| Module | Key Exports | Responsibility |
| :--- | :--- | :--- |
| `ohmurl` | `OhmUrl`, `OhmUrlKind`, `OHOS_SPECIFIER_POLICY` | Zero-allocation parser for `&N` normalized OHMUrls, `@bundle:`, `@package:`, `@app:`, `@ohos.*`, `@kit.*`, `@hms.*`, `@arkts.*`, `@system.*`, and `@native:`, plus specifier resolution hooks for `ModuleLinkTable`. |
| `lifecycle` | `discover_components`, `parse_manifest_src_entries`, `plan_ohos_entry_model`, `synthesize_ohos_harness`, `OHOS_HARNESS_FUNC`, `OHOS_WANT_GLOBAL`, `OHOS_CONTEXT_GLOBAL` | Iterative JSON5 `module.json5` / `router_map.json` entry extraction, `UIAbility` / `*ExtensionAbility` / `AbilityStage` / `ViewPU` / `ViewV2` discovery, and synthetic `__erek_ohos_harness__` entry generation. |
| `reactive` | `build_ohos_reactive_index`, `build_ohos_reactive_index_with_lex_env`, `OHOS_CHANNEL_CANARY_POLICY` | Pre-indexed monomorphic `ReactiveModelIndex` builder covering `ObservedProperty*PU` / `SynchedProperty*` wrappers, `@Observed` / `@Track`, `AppStorage` / `LocalStorage`, `LazyForEach`, `ViewV2`, and OHOS SDK callback/sealing edges. |
| `taint` | `OhosPlatformModel`, `OhosNameRules`, `ohos_platform_model`, `ohos_preset`, `apply_ohos_preset`, `attach_ohos_model`, `ohos_sources`, `ohos_sinks`, `ohos_summaries` | Pluggable `TaintPlatformModel` & `PlatformNameRules` implementation, `@ohos.*` / `@kit.*` framework summaries (`@ohos.util.json.stringify`, `UIAbilityContext`, …), and the curated OpenHarmony IFDS taint preset. |
| `decompile` *(feature = `"decompile"`)* | `ArkUiDecompileExtension`, `arkui_extension`, `arkui_emit_options`, `OHOS_SPLIT_POLICY` | Recovers `@Entry` / `@Component struct` declarations, `@State` / `@Prop` / `@Link` / `@Provide` / `@Consume` / `@StorageLink` properties, declarative `build() { ... }` UI trees, and `.ets` path layouts. |

---

## Usage Examples

### Lifecycle, Reactive PTA & IFDS Taint

```rust
use std::sync::Arc;

use erek_analysis::callgraph::CallGraph;
use erek_analysis::dataflow::pta::{PtaConfig, analyze_with_links_and_roots};
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::Module;
use erek_model_ohos::{
    OHOS_CHANNEL_CANARY_POLICY, OHOS_SPECIFIER_POLICY, build_ohos_reactive_index, ohos_preset,
    plan_ohos_entry_model, synthesize_ohos_harness,
};
use erek_taint::run_taint;

pub fn analyze_ohos_bundle(module: &Module, module_json5: Option<&str>) {
    // 1. Link ESM / OHMUrl / OHPM specifiers and inspect/synthesize lifecycle harness:
    let init_links = ModuleLinkTable::build_with_policy(module, None, OHOS_SPECIFIER_POLICY);
    let _plan = plan_ohos_entry_model(module, &init_links, module_json5);

    let mut aug = module.clone();
    let harness = synthesize_ohos_harness(&mut aug, &init_links, module_json5);
    let links = ModuleLinkTable::build_with_policy(&aug, harness.func, OHOS_SPECIFIER_POLICY);

    // 2. Build ArkUI / AppStorage / LocalStorage reactive index & points-to analysis:
    let reactive = Arc::new(build_ohos_reactive_index(&aug, &links));
    let base_cg = CallGraph::build_with_reactive(&aug, &links, &reactive);
    let pta_cfg = PtaConfig {
        harness_func: harness.func,
        reactive_model: Some(reactive),
        canary_policy: OHOS_CHANNEL_CANARY_POLICY,
        ..PtaConfig::default()
    };
    let _pta = analyze_with_links_and_roots(&aug, &links, &base_cg, &pta_cfg, None);

    // 3. Run the curated OpenHarmony / ArkUI IFDS taint preset (via OhosPlatformModel):
    let cfg = ohos_preset();
    let _report = run_taint(module, &cfg);
}
```

### ArkTS / ArkUI Decompilation (`feature = "decompile"`)

```rust,ignore
use erek_decompile::{EmitOptions, decompile_module, decompile_module_split};
use erek_ir::Module;
use erek_model_ohos::decompile::{OHOS_SPLIT_POLICY, arkui_emit_options};

pub fn emit_arkui_sources(module: &Module) {
    // `arkui_emit_options()` configures both `arkui_extension()` and `OHOS_SPLIT_POLICY`:
    let opts = arkui_emit_options();
    let _single = decompile_module(module, &opts);
    let _split = decompile_module_split(module, &opts);

    // Or OHMUrl multi-file splitting without ArkUI struct sugar:
    let plain_split_opts = EmitOptions {
        split_policy: Some(OHOS_SPLIT_POLICY),
        ..EmitOptions::default()
    };
    let _plain_split = decompile_module_split(module, &plain_split_opts);
}
```
