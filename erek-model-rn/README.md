# `erek-model-rn`

React Native, Metro bundler, TurboModule / NativeModules / JSBridge, WebView, and Expo IFDS taint platform model pack for `erek` (`ADR-26` §3, `#110`).

Symmetric to `erek-model-ohos`, `erek-model-rn` depends solely on `erek-ir`, `erek-analysis`, and `erek-taint` (`#![forbid(unsafe_code)]`, zero C/C++ dependencies, zero recursion).

## Subsystems

- **Metro Module Graph Recovery (`src/metro/`, `src/specifier.rs`)**:
  - `recover_metro_modules(&mut Module) -> MetroRecoveryStats` discovers top-level `__d(factory, moduleId, depMap?, verboseName?)` registrations, re-homes each factory closure tree onto a dedicated `ClassRole::ModuleRecord` carrier class (`ModuleRecordKind::Metro`), and rewrites `_$$_REQUIRE(_dependencyMap[k])`, `_$$_IMPORT_DEFAULT(...)`, `_$$_IMPORT_ALL(...)`, Babel interop helpers (`_interopRequireDefault`, `_interopRequireWildcard`, `importDefault`, `importAll`), and global `__r(id)` calls into canonical `Op::RequireModule` instructions while keeping `erek_ir::verify_module` clean.
  - `RN_SPECIFIER_POLICY` links standard `node_modules/`, pnpm virtual-store (`node_modules/.pnpm/<pkg>@<ver>/node_modules/<subpath>`), and Yarn `.yarn/` package paths while preserving intra-bundle `node_modules/react-native/...` records.
- **React Native Lifecycle Entry Planning (`src/lifecycle/`)**:
  - `discover_rn_entries`, `plan_rn_entry_model`, and `synthesize_rn_harness` (`__erek_rn_harness__`) drive `AppRegistry.registerComponent` / `registerRunnable` (both class and function components seeded with `__rn_initial_props__`), `BatchedBridge.registerCallableModule` (`__rn_bridge_payload__`), `Linking` / `DeviceEventEmitter` / `NativeEventEmitter` / `AppState` listeners, `WebView` `onMessage` handlers, and React Navigation `Screen` components (`__rn_deep_link__`).
- **Reactive Event & Storage Channels (`src/reactive.rs`, `src/taint/`)**:
  - Models key-isolated `DeviceEventEmitter` / `NativeEventEmitter` (`emit(event, payload)` -> `addListener(event, cb)`) dispatch on `ChannelDomain::DOMAIN_2` and synchronous `MMKV` (`set` <-> `getString` / `getNumber` / `getBoolean`) storage channels on `ChannelDomain::DOMAIN_3`.
- **Taint Platform Model & Rule Pack (`src/taint/`)**:
  - `RnPlatformModel` (`TaintPlatformModel`), `RnNameRules` (`PlatformNameRules`), `rn_preset()` (`RN_PRESET_VERSION = "1.0.0"`), and `RN_RULES` (`RN001`–`RN008` rule catalog) provide specifier/alias normalization across `"react-native"`, `TurboModuleRegistry.get[Enforcing]`, `NativeModules.*`, `global.__turboModuleProxy`, `WebView`, `@react-native-community/geolocation` / `navigator.geolocation`, and Expo packages, alongside curated `GlobalLoad`, `CallReturn`, and positional `SourceSpec::CallbackParam` sources (`Geolocation.getCurrentPosition` / `watchPosition`, `Linking.addEventListener`), sinks, and summaries.

## Verification

Domain-organized L1 integration and `256 KiB`-stack tests live in [`tests/integration/`](tests/integration/main.rs) (`metro_and_stack`, `rn_lifecycle_and_channels`, `rn_turbomodule_and_webview`):

```sh
./scripts/run-capped.sh cargo test -p erek-model-rn
```
