# `erek-model-rnoh`

React Native for OpenHarmony (`RNOH`, `.abc` ArkTS ↔ `.hbc` React Native JS) cross-bridge container discovery, pure-IR linker, call-graph, and unified IFDS taint platform model pack (`ADR-26` §3, `#111`).

`erek-model-rnoh` composes `erek-model-ohos`, `erek-model-rn`, `erek-pkg`, `erek-ir`, `erek-analysis`, and `erek-taint` in 100% pure Safe Rust (`#![forbid(unsafe_code)]`, zero C/C++ dependencies, zero recursion, bit-exact `N20` determinism).

## Architecture & Subsystems

- **Hybrid `.hap` Container Discovery (`src/container.rs`)**:
  - `discover_rnoh_container(&[PkgModule])` and `discover_rnoh_from_hap_bytes(&[u8])` classify unpacked OpenHarmony packages (`ets/modules.abc`, split feature `.abc`s, and `resources/rawfile/bundle.harmony.js` / `*.hbc` Hermes bundles) into `RnohContainerLayout`, detecting hybrid RNOH packages via `RnohContainerLayout::is_hybrid_rnoh()`.
- **Bidirectional Bridge Surface Extraction (`src/bridge/`)**:
  - **ArkTS `.abc` side (`extract_arkts_bridge_surface`)**: discovers `UITurboModule` / `TurboModule` / `AnyThreadTurboModule` subclasses, `NAME` / `getName()` bindings, `createTurboModule` / `getTurboModule` factory string comparisons and `switch` arms, `rnInstance.emitDeviceEvent(event, payload)` sites, and `rnInstance.callRNFunction(...)` invocations.
  - **React Native `.hbc` side (`extract_rn_bridge_surface`)**: discovers `TurboModuleRegistry.get` / `getEnforcing`, `__turboModuleProxy("Mod")`, `NativeModules.<Mod>` property loads across `"react-native"` imports/requires/globals and lexical scopes, plus `DeviceEventEmitter` / `NativeEventEmitter` `addListener` and `emit` sites.
- **Pure-IR Cross-Bridge Linker (`src/link.rs`)**:
  - `link_rnoh_modules` and `link_rnoh_tagged_modules` run `recover_metro_modules` on `.hbc` inputs, merge all `.abc` and `.hbc` `erek_ir::Module`s under `RNOH_SPECIFIER_POLICY`, and synthesize `verify_module`-clean cross-bridge wiring:
    1. `__rnoh_bridge_init__` (`RNOH_BRIDGE_INIT_FUNC`, hosted on a dedicated `ClassRole::Global` `__rnoh_bridge__` class with `FuncRole::SyntheticHarness`) instantiating `RNOHTurboModuleContext` (`ctx.uiAbilityContext`, `ctx.abilityContext`, `ctx.rnInstance`), invoking each `TurboModule` constructor, binding per-method trampolines (`__rnoh_tramp_<Mod>_<method>`, preserving `FunctionKind::Async` for Promise-returning ArkTS methods), and publishing `__rnoh_tm_inst_<Mod>` globals.
    2. In-place rewriting of matched RN JS `TurboModuleRegistry` / `__turboModuleProxy` / `NativeModules` lookup sites to load `__rnoh_tm_inst_<Mod>` (leaving unmatched modules untouched and mapping `__rnoh_tm_inst_<Mod>` back to `NativeModules.<Mod>` via `RnohNameRules::global_alias_cow`).
    3. Cross-bridge event-bus wiring (`__rnoh_evt_cb_<event>`) connecting ArkTS `emitDeviceEvent(event, payload)` and `callRNFunction("RCTDeviceEventEmitter" | "DeviceEventEmitter", "emit", [event, payload])` directly to matching RN `DeviceEventEmitter` / `NativeEventEmitter` `addListener(event, cb)` closures, with telemetry for `unresolved_turbo_module_sites` and `unresolved_event_sites`.
- **Unified Taint Platform Model & Preset (`src/taint/`)**:
  - `RnohPlatformModel` (`TaintPlatformModel`), `RnohNameRules` (`PlatformNameRules`), `plan_rnoh_entry_model` (`__erek_rnoh_harness__`), `build_rnoh_reactive_index` across 4 disjoint `ChannelDomain`s (`DOMAIN_0`: OHOS `AppStorage` / `emitter`, `DOMAIN_1`: OHOS `LocalStorage`, `DOMAIN_2`: RN/RNOH `DeviceEventEmitter` / `NativeEventEmitter`, `DOMAIN_3`: RN `MMKV`), `rnoh_preset()` (`RNOH_PRESET_VERSION = "1.0.0"`), and `run_rnoh_taint`.

## Cross-Bridge Taint Rules (`RNOH001`–`RNOH004`)

| Rule | Name | Modeled Cross-Bridge Flow |
| :--- | :--- | :--- |
| **`RNOH001`** | RN JS Source → ArkTS TurboModule / `@ohos` Sink | Untrusted or sensitive RN JS inputs (`Linking.getInitialURL`, `Clipboard.getString`, `WebView`, deep links) flow across `TurboModuleRegistry` / `__turboModuleProxy` / `NativeModules` into ArkTS `UIAbilityContext.startAbility` or `@ohos.*` sinks. |
| **`RNOH002`** | ArkTS `@ohos` Source → RN JS Sink via Return / `Promise.then` | OpenHarmony `@ohos.*` / `Want` sensitive data returned synchronously or resolved via `AsyncResolve` + `Promise.prototype.then` from an ArkTS `TurboModule` flows into RN JS `fetch`, `WebView.injectJavaScript`, or navigation sinks. |
| **`RNOH003`** | ArkTS `@ohos` Source → RN JS Sink via `emitDeviceEvent` | OpenHarmony `@ohos.*` / `Want` sensitive data emitted from ArkTS via `this.ctx.rnInstance.emitDeviceEvent(ev, payload)` flows into RN `DeviceEventEmitter` / `NativeEventEmitter` listener sinks. |
| **`RNOH004`** | Cross-Bridge Callback / Event Flow | Untrusted or sensitive payloads passed across `TurboModule` callback parameters (`readOaid(cb)`) or bidirectional bridge events flow into `@ohos.*` or RN JS sinks. |

## Verification

Domain-organized L1 integration and `256 KiB`-stack tests live in [`tests/integration/`](tests/integration/main.rs) (`rnoh_cross_bridge`, `rnoh_hap_determinism`, `rnoh_bridge_soundness`):

```sh
./scripts/run-capped.sh cargo test -p erek-model-rnoh
```
