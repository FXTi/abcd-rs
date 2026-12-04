//! Unified OpenHarmony (`@ohos.*` / `@kit.*`) + React Native / Metro / RNOH
//! [`PlatformNameRules`] implementation (`ADR-26` §3, `#111`).

use std::borrow::Cow;
use std::sync::OnceLock;

use erek_model_ohos::{OHOS_CONTEXT_GLOBAL, OhosNameRules};
use erek_model_rn::RnNameRules;
use erek_taint::platform::{JsBridgeRegistrationSpec, PlatformNameRules};

static OHOS_RULES: OhosNameRules = OhosNameRules;
static RN_RULES: RnNameRules = RnNameRules;

fn rnoh_jsbridge_registrars() -> &'static [JsBridgeRegistrationSpec] {
    static REGS: OnceLock<Vec<JsBridgeRegistrationSpec>> = OnceLock::new();
    REGS.get_or_init(|| {
        let mut v = Vec::new();
        for spec in OHOS_RULES
            .jsbridge_registrars()
            .iter()
            .chain(RN_RULES.jsbridge_registrars().iter())
        {
            if !v.contains(spec) {
                v.push(*spec);
            }
        }
        v
    })
}

/// Cold-path hybrid RNOH (`@ohos.*` + React Native + `UITurboModule` context)
/// [`PlatformNameRules`] implementation.
#[derive(Clone, Copy, Debug, Default)]
pub struct RnohNameRules;

impl PlatformNameRules for RnohNameRules {
    fn normalize_specifier<'a>(&self, raw: &'a str) -> Cow<'a, str> {
        let ohos = OHOS_RULES.normalize_specifier(raw);
        if ohos.as_ref() != raw {
            return ohos;
        }
        RN_RULES.normalize_specifier(raw)
    }

    fn canonical_import_alias(&self, norm_spec: &str, binding: &str) -> Option<&'static str> {
        match (norm_spec, binding) {
            ("RNOHTurboModuleContext", "uiAbilityContext" | "abilityContext") => {
                return Some("@ohos.app.ability.UIAbilityContext");
            }
            ("@ohos.app.ability.UIAbilityContext", "startAbility") => {
                return Some("UIAbilityContext.startAbility");
            }
            ("@ohos.app.ability.UIAbilityContext", "startAbilityForResult") => {
                return Some("UIAbilityContext.startAbilityForResult");
            }
            ("@ohos.app.ability.UIAbilityContext", "connectServiceExtensionAbility") => {
                return Some("UIAbilityContext.connectServiceExtensionAbility");
            }
            _ => {}
        }
        OHOS_RULES
            .canonical_import_alias(norm_spec, binding)
            .or_else(|| RN_RULES.canonical_import_alias(norm_spec, binding))
    }

    fn factory_return_type(&self, callee_cand: &str) -> Option<&'static str> {
        OHOS_RULES
            .factory_return_type(callee_cand)
            .or_else(|| RN_RULES.factory_return_type(callee_cand))
    }

    fn global_alias(&self, global_name: &str) -> Option<&'static str> {
        if global_name == OHOS_CONTEXT_GLOBAL {
            return Some("@ohos.app.ability.UIAbilityContext");
        }
        OHOS_RULES
            .global_alias(global_name)
            .or_else(|| RN_RULES.global_alias(global_name))
    }

    fn global_alias_cow(&self, global_name: &str) -> Option<Cow<'static, str>> {
        if let Some(mod_name) = global_name.strip_prefix(crate::link::RNOH_TM_GLOBAL_PREFIX)
            && !mod_name.is_empty()
        {
            return Some(Cow::Owned(format!("NativeModules.{mod_name}")));
        }
        self.global_alias(global_name).map(Cow::Borrowed)
    }

    fn this_prop_receiver_alias(&self, prop_leaf: &str) -> Option<&'static str> {
        match prop_leaf {
            "uiAbilityContext" | "abilityContext" => Some("@ohos.app.ability.UIAbilityContext"),
            "ctx" => Some("RNOHTurboModuleContext"),
            _ => OHOS_RULES
                .this_prop_receiver_alias(prop_leaf)
                .or_else(|| RN_RULES.this_prop_receiver_alias(prop_leaf)),
        }
    }

    fn intrinsic_method_prefix(&self, method_leaf: &str) -> Option<&'static str> {
        OHOS_RULES
            .intrinsic_method_prefix(method_leaf)
            .or_else(|| RN_RULES.intrinsic_method_prefix(method_leaf))
    }

    fn is_sdk_receiver_candidate(&self, cand: &str) -> bool {
        matches!(
            cand,
            "@ohos.app.ability.UIAbilityContext" | "RNOHTurboModuleContext"
        ) || OHOS_RULES.is_sdk_receiver_candidate(cand)
            || RN_RULES.is_sdk_receiver_candidate(cand)
    }

    fn may_alias_class_prop_leaf(&self, leaf: &str) -> bool {
        matches!(
            leaf,
            "ctx" | "uiAbilityContext" | "abilityContext" | "rnInstance"
        ) || OHOS_RULES.may_alias_class_prop_leaf(leaf)
            || RN_RULES.may_alias_class_prop_leaf(leaf)
    }

    fn returns_async_promise_unless_callback(&self, cand: &str) -> bool {
        OHOS_RULES.returns_async_promise_unless_callback(cand)
            || RN_RULES.returns_async_promise_unless_callback(cand)
    }

    fn default_import_tainted_props(
        &self,
        canon_spec: &str,
        requested_import: Option<&str>,
        actual_binding: Option<&str>,
    ) -> Option<&'static [&'static str]> {
        OHOS_RULES
            .default_import_tainted_props(canon_spec, requested_import, actual_binding)
            .or_else(|| {
                RN_RULES.default_import_tainted_props(canon_spec, requested_import, actual_binding)
            })
    }

    fn is_non_escaping_call(&self, cand: &str, arg_count: usize, arg0_non_heap: bool) -> bool {
        OHOS_RULES.is_non_escaping_call(cand, arg_count, arg0_non_heap)
            || RN_RULES.is_non_escaping_call(cand, arg_count, arg0_non_heap)
    }

    fn is_non_storing_ui_callee(&self, name: &str) -> bool {
        OHOS_RULES.is_non_storing_ui_callee(name) || RN_RULES.is_non_storing_ui_callee(name)
    }

    fn jsbridge_registrars(&self) -> &[JsBridgeRegistrationSpec] {
        rnoh_jsbridge_registrars()
    }

    fn global_source_wildcard_depth(&self, global_name: &str) -> u8 {
        OHOS_RULES
            .global_source_wildcard_depth(global_name)
            .max(RN_RULES.global_source_wildcard_depth(global_name))
    }

    fn is_unshadowable_sdk_global(&self, global_name: &str) -> bool {
        OHOS_RULES.is_unshadowable_sdk_global(global_name)
            || RN_RULES.is_unshadowable_sdk_global(global_name)
    }

    fn is_channel_has_method_name(&self, method_name: &str) -> bool {
        OHOS_RULES.is_channel_has_method_name(method_name)
            || RN_RULES.is_channel_has_method_name(method_name)
    }
}
