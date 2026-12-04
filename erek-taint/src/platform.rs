//! Cold-path platform extension contracts (`PlatformNameRules` and
//! `TaintPlatformModel`) for domain-specific SDK/framework modeling (`ADR-26` §3).
//!
//! All trait methods here run strictly during pre-indexing and candidate-name
//! resolution cold paths — **never** inside the IFDS tabulation hot loop, which
//! operates exclusively over monomorphic dense tables ([`crate::reactive::ReactiveTaintIndex`]
//! and [`erek_analysis::callgraph::ReactiveModelIndex`]).

use std::any::TypeId;
use std::borrow::Cow;
use std::cell::Ref;
use std::collections::{BTreeMap, HashMap};
use std::fmt::Debug;

use erek_analysis::callgraph::{CallGraph, ChannelCanaryPolicy, ReactiveModelIndex};
use erek_analysis::dataflow::StaticLexEnvIndex;
use erek_analysis::lifecycle::{EntryPlan, plan_module_init_entries};
use erek_analysis::module_link::{ModuleLinkTable, SpecifierPolicy};
use erek_ir::{FuncId, InstId, Module, Sym, ValueId};

use crate::names::ClassPropStores;
use crate::oracle::Oracle;
use crate::problem::TaintProblem;
use crate::reactive::ReactiveTaintIndex;
use crate::summary::{Summary, SummaryRegistry};

/// Declarative specification for a host-to-JS bridge proxy registration call
/// whose exposed proxy methods become externally invocable parameter taint roots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct JsBridgeRegistrationSpec {
    /// Unqualified method leaf name used for fast `quick_callee_leaf_sym` pre-filtering.
    pub leaf_name: &'static str,
    /// Canonical qualified callee name matched against `callee_name_candidates`.
    pub canonical_callee: &'static str,
    /// Zero-based argument index supplying the proxy object.
    pub proxy_obj_arg: usize,
    /// Optional zero-based argument index supplying an explicit array of exposed method names.
    pub method_list_arg: Option<usize>,
}

/// Cold-path specifier normalization, SDK alias, factory return-type, and
/// non-escaping call classification rules supplied by a [`TaintPlatformModel`].
pub trait PlatformNameRules: Debug + Send + Sync + 'static {
    /// Unique concrete type identifier used to key per-rule name-resolution caches safely even for ZSTs.
    fn cache_type_id(&self) -> TypeId {
        TypeId::of::<Self>()
    }

    /// Optional per-instance disambiguator (`0` for stateless/ZST rule tables) combined with
    /// [`Self::cache_type_id`] when keying name-resolution caches across stateful instances.
    fn cache_instance_id(&self) -> u64 {
        0
    }

    /// Normalize an external module specifier string (`Cow::Borrowed(raw)` by default).
    fn normalize_specifier<'a>(&self, raw: &'a str) -> Cow<'a, str> {
        Cow::Borrowed(raw)
    }

    /// Map a `(normalized_specifier, binding_name)` pair onto a canonical SDK prefix.
    fn canonical_import_alias(&self, norm_spec: &str, binding: &str) -> Option<&'static str> {
        let _ = (norm_spec, binding);
        None
    }

    /// Map a two-step SDK factory call name onto its returned receiver type prefix.
    fn factory_return_type(&self, callee_cand: &str) -> Option<&'static str> {
        let _ = callee_cand;
        None
    }

    /// Map a synthetic or host global name onto a canonical SDK receiver type name.
    fn global_alias(&self, global_name: &str) -> Option<&'static str> {
        let _ = global_name;
        None
    }

    /// Map a synthetic or host global name onto an owned or borrowed canonical SDK
    /// receiver type name (defaults to [`Self::global_alias`]).
    fn global_alias_cow(&self, global_name: &str) -> Option<Cow<'static, str>> {
        self.global_alias(global_name).map(Cow::Borrowed)
    }

    /// Map a `this.<prop_leaf>` receiver load onto a canonical host context type name.
    fn this_prop_receiver_alias(&self, prop_leaf: &str) -> Option<&'static str> {
        let _ = prop_leaf;
        None
    }

    /// Map a framework intrinsic method leaf onto its base class prefix (`"<Prefix>.<leaf>"`).
    fn intrinsic_method_prefix(&self, method_leaf: &str) -> Option<&'static str> {
        let _ = method_leaf;
        None
    }

    /// Whether `cand` is an external SDK receiver or constructor candidate eligible
    /// for class-property receiver propagation (`this.client = createClient()`).
    fn is_sdk_receiver_candidate(&self, cand: &str) -> bool {
        let _ = cand;
        false
    }

    /// Whether `leaf` on a `LoadProp` may expand to a canonical alias whose final
    /// `.`-segment differs from `leaf` (disabling `quick_callee_leaf_sym` shortcutting).
    fn may_alias_class_prop_leaf(&self, leaf: &str) -> bool {
        let _ = leaf;
        false
    }

    /// Whether `cand` returns an async `Promise` when invoked without a trailing callback.
    fn returns_async_promise_unless_callback(&self, cand: &str) -> bool {
        let _ = cand;
        false
    }

    /// Return a restricted slice of tainted property names when importing a default
    /// or namespace property-bag module (or `None` to taint the whole binding).
    fn default_import_tainted_props(
        &self,
        canon_spec: &str,
        requested_import: Option<&str>,
        actual_binding: Option<&str>,
    ) -> Option<&'static [&'static str]> {
        let _ = (canon_spec, requested_import, actual_binding);
        None
    }

    /// Whether `cand` (with `arg_count` arguments and `arg0_non_heap` flag) is a
    /// pure telemetry/void/stack call that never escapes heap arguments to host state.
    fn is_non_escaping_call(&self, cand: &str, arg_count: usize, arg0_non_heap: bool) -> bool {
        let _ = (cand, arg_count, arg0_non_heap);
        false
    }

    /// Whether `name` is a non-storing UI/render helper summary whose arguments
    /// do not persist on the receiver or global heap.
    fn is_non_storing_ui_callee(&self, name: &str) -> bool {
        let _ = name;
        false
    }

    /// Host-to-JS bridge proxy registration APIs recognized when `lifecycle_harness` is enabled.
    fn jsbridge_registrars(&self) -> &[JsBridgeRegistrationSpec] {
        &[]
    }

    /// Additional `[AnyDynamic]` wildcard field-chain depth (`0` by default) seeded at
    /// `TryGetGlobal` for structured host payload globals when `lifecycle_harness` is enabled.
    fn global_source_wildcard_depth(&self, global_name: &str) -> u8 {
        let _ = global_name;
        0
    }

    /// Whether `global_name` is an unshadowable host-injected reactive storage
    /// channel global (not an arbitrary logging module) exempted during thin
    /// channel wrapper verification under dynamic global stores.
    fn is_unshadowable_sdk_global(&self, global_name: &str) -> bool {
        let _ = global_name;
        false
    }

    /// Whether `method_name` is a platform-specific existence-check method leaf
    /// (beyond standard `"has"`) on a reactive storage channel receiver inside
    /// thin channel wrappers.
    fn is_channel_has_method_name(&self, method_name: &str) -> bool {
        let _ = method_name;
        false
    }
}

/// No-op [`PlatformNameRules`] implementation for standard ECMAScript analysis.
#[derive(Clone, Copy, Debug, Default)]
pub struct EmptyPlatformNameRules;

impl PlatformNameRules for EmptyPlatformNameRules {}

/// Read-only module context passed to [`TaintPlatformModel::build_reactive_taint`]
/// during Phase 1 pre-indexing (before callback-gap scanning).
pub struct ReactiveTaintBuildCtx<'a> {
    /// Active IR module.
    pub module: &'a Module,
    /// Cross-module ES linkage table.
    pub links: &'a ModuleLinkTable,
    /// Pre-indexed class property stores.
    pub prop_stores: &'a ClassPropStores,
    /// Static lexical-environment scope index.
    pub static_lex_env: &'a StaticLexEnvIndex,
    /// Prebuilt whole-module reactive model index.
    pub reactive_model: &'a ReactiveModelIndex,
    /// Active call graph.
    pub callgraph: &'a CallGraph,
    /// Active alias oracle (rungs 0–2).
    pub oracle: &'a Oracle<'a>,
    /// Active summary registry.
    pub registry: &'a SummaryRegistry,
    /// Global symbol → stored `ValueId`s map.
    pub global_stores: &'a HashMap<Sym, Vec<ValueId>>,
    /// Whether any dynamic `globalThis[k] = v` store exists in `module`.
    pub has_dyn_global_store: bool,
    /// Optional synthesized lifecycle harness function ID.
    pub harness_func: Option<FuncId>,
}

/// Read-only problem view passed to [`TaintPlatformModel::populate_reactive_view_edges`]
/// during Phase 2 pre-indexing (after `scan_gap_edges`).
pub struct ReactiveTaintViewCtx<'a, 'm> {
    problem: &'a TaintProblem<'m>,
}

impl<'a, 'm> ReactiveTaintViewCtx<'a, 'm> {
    pub(crate) fn new(problem: &'a TaintProblem<'m>) -> Self {
        Self { problem }
    }

    /// Borrow the active IR [`Module`].
    #[must_use]
    #[inline]
    pub fn module(&self) -> &'m Module {
        self.problem.module()
    }

    /// Borrow the cross-module [`ModuleLinkTable`].
    #[must_use]
    #[inline]
    pub fn links(&self) -> &ModuleLinkTable {
        self.problem.links()
    }

    /// Borrow the prebuilt [`ClassPropStores`] index.
    #[must_use]
    #[inline]
    pub fn prop_stores(&self) -> &ClassPropStores {
        self.problem.prop_stores()
    }

    /// Borrow the [`StaticLexEnvIndex`].
    #[must_use]
    #[inline]
    pub fn static_lex_env(&self) -> &StaticLexEnvIndex {
        self.problem.static_lex_env()
    }

    /// Borrow the cached [`ReactiveModelIndex`], if available.
    #[must_use]
    #[inline]
    pub fn reactive_model(&self) -> Option<&ReactiveModelIndex> {
        self.problem.reactive_model()
    }

    /// Borrow the active [`CallGraph`].
    #[must_use]
    #[inline]
    pub fn callgraph(&self) -> &'m CallGraph {
        self.problem.callgraph()
    }

    /// Borrow the active [`Oracle`].
    #[must_use]
    #[inline]
    pub fn oracle(&self) -> Ref<'_, Oracle<'m>> {
        self.problem.oracle_ref()
    }

    /// Borrow the [`SummaryRegistry`].
    #[must_use]
    #[inline]
    pub fn registry(&self) -> &'m SummaryRegistry {
        self.problem.registry()
    }

    /// Borrow the global symbol → stored `ValueId`s map.
    #[must_use]
    #[inline]
    pub fn global_stores(&self) -> &HashMap<Sym, Vec<ValueId>> {
        self.problem.global_stores()
    }

    /// Whether any dynamic `globalThis[k] = v` store exists in `module`.
    #[must_use]
    #[inline]
    pub fn has_dyn_global_store(&self) -> bool {
        self.problem.has_dyn_global_store()
    }

    /// Return the synthesized lifecycle harness `FuncId`, if present.
    #[must_use]
    #[inline]
    pub fn harness_func(&self) -> Option<FuncId> {
        self.problem.harness_fid()
    }

    /// Whether `v` is guaranteed never to carry a user heap allocation site,
    /// consulting the live Phase-1 [`ReactiveTaintIndex`] and pre-scanned callback
    /// gap edges.
    #[must_use]
    #[inline]
    pub fn cannot_be_user_heap_site(&self, v: ValueId) -> bool {
        self.problem.cannot_be_user_heap_site(v)
    }

    /// Whether `call` resolves in [`CallGraph`] to at least one non-empty internal body.
    #[must_use]
    #[inline]
    pub fn call_has_body_callee(&self, call: InstId) -> bool {
        self.problem.call_has_body_callee(call)
    }

    /// Return the implicit constructor `this` `ValueId` of `fid`, if `fid` has a precise `this` slot.
    #[must_use]
    #[inline]
    pub fn ctor_this_of(&self, fid: FuncId) -> Option<ValueId> {
        self.problem.ctor_this_of(fid)
    }

    /// Check positive local alias evidence between `v1` and `v2` at instruction `at`.
    #[must_use]
    #[inline]
    pub fn local_alias_evidence(&self, v1: ValueId, v2: ValueId, at: InstId) -> bool {
        self.problem.local_alias_evidence(v1, v2, at)
    }

    /// Resolve callback functions stored on property `prop_name` of an object operand `obj_val`.
    #[must_use]
    pub fn resolve_local_object_prop_callbacks(
        &self,
        caller: FuncId,
        obj_val: ValueId,
        prop_name: &str,
        call: InstId,
    ) -> Vec<FuncId> {
        self.problem
            .resolve_local_object_prop_callbacks(caller, obj_val, prop_name, call)
    }
}

/// Pluggable platform/framework model supplying module linking policy, lifecycle
/// entry planning, `ReactiveModelIndex` construction, framework summaries, and
/// pre-indexed [`ReactiveTaintIndex`] tables (`ADR-26` §3).
pub trait TaintPlatformModel: Debug + Send + Sync {
    /// Module-specifier normalization and bundle-resolution policy for [`ModuleLinkTable`].
    fn specifier_policy(&self) -> SpecifierPolicy {
        SpecifierPolicy::STANDARD
    }

    /// Cold-path specifier/callee naming and escape classification rules.
    fn name_rules(&self) -> &dyn PlatformNameRules {
        &EmptyPlatformNameRules
    }

    /// Plan the steady-state lifecycle [`EntryPlan`] when `config.lifecycle_harness` is enabled.
    fn plan_entry(
        &self,
        module: &Module,
        links: &ModuleLinkTable,
        manifest_json: Option<&str>,
    ) -> EntryPlan {
        let _ = manifest_json;
        plan_module_init_entries(module, links)
    }

    /// Build the whole-module [`ReactiveModelIndex`] consumed by `CallGraph`, `PtaConfig`,
    /// and `ClosedDispatchIndex`.
    fn build_reactive_model(&self, module: &Module, links: &ModuleLinkTable) -> ReactiveModelIndex {
        let lex_env = StaticLexEnvIndex::build(module, links);
        ReactiveModelIndex::from_es_accessors_with_links_and_lex_env(module, links, &lex_env)
    }

    /// Storage-channel canary policy passed to [`erek_analysis::dataflow::pta::PtaConfig`].
    fn canary_policy(&self) -> ChannelCanaryPolicy {
        ChannelCanaryPolicy::default()
    }

    /// Additional framework/SDK [`Summary`] entries registered when `builtin_summaries` is enabled
    /// (lower precedence than user `extra_summaries` and concrete internal function bodies).
    fn framework_summaries(&self) -> Vec<(&'static str, Option<usize>, Summary)> {
        Vec::new()
    }

    /// Phase 1 pre-indexing hook: construct the initial [`ReactiveTaintIndex`] (bridges,
    /// wrappers, channels, handles) before `scan_gap_edges`.
    fn build_reactive_taint(&self, ctx: &ReactiveTaintBuildCtx<'_>) -> ReactiveTaintIndex {
        ReactiveTaintIndex::from_reactive_model_bridges(ctx.module, ctx.reactive_model)
    }

    /// Phase 2 pre-indexing hook: populate view/render/watch/lazy-iterator edges and
    /// additional callback `gap_edges` after `scan_gap_edges`.
    fn populate_reactive_view_edges(
        &self,
        ctx: &ReactiveTaintViewCtx<'_, '_>,
        index: &mut ReactiveTaintIndex,
        gap_edges: &mut BTreeMap<InstId, Vec<FuncId>>,
    ) {
        let _ = (ctx, index, gap_edges);
    }
}

#[cfg(test)]
pub(crate) mod test_support;
#[cfg(test)]
mod tests;
