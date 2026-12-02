use std::collections::{BTreeMap, VecDeque};
use std::sync::Arc;

use erek_analysis::callgraph::reactive::{
    ChannelDomain, ReactiveAccessorBridge, ReactiveModelIndex, ReactiveWrapperKind,
    WrapperCallSite, WrapperMethodOp, WrapperMethodSite, recognize_reactive_getter_body,
    recognize_reactive_setter_body,
};
use erek_analysis::dataflow::StaticLexEnvIndex;
use erek_analysis::dataflow::heap::peel_movs;
use erek_analysis::lifecycle::{
    ContextPropSpec, EntryPlan, LifecycleArgSpec, LifecycleComponentSpec, LifecycleHookCall,
    SharedPreambleInit, plan_module_init_entries,
};
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::{
    CallKind, ClassId, Const, FuncId, FunctionKind, InstId, LitMethodKind, Module, Op, Sym,
    ValueDef, ValueId,
};

use super::{
    EmptyPlatformNameRules, PlatformNameRules, ReactiveTaintBuildCtx, ReactiveTaintViewCtx,
    TaintPlatformModel,
};
use crate::reactive::ReactiveTaintIndex;
use crate::summary::Summary;

pub(crate) const TEST_HOST_CTX_GLOBAL: &str = "__erek_host_ctx__";
pub(crate) const TEST_HOST_INTENT_GLOBAL: &str = "__erek_host_intent__";

pub(crate) fn observed_wrapper_site(func: FuncId, init_arg: Option<ValueId>) -> WrapperCallSite {
    WrapperCallSite {
        func,
        kind: ReactiveWrapperKind::ObservedLocal,
        init_arg,
        channel_domain: None,
        channel_key_val: None,
        channel_key: None,
        channel_two_way: false,
    }
}

pub(crate) fn two_way_wrapper_site(func: FuncId, init_arg: Option<ValueId>) -> WrapperCallSite {
    WrapperCallSite {
        func,
        kind: ReactiveWrapperKind::SynchedTwoWay,
        init_arg,
        channel_domain: None,
        channel_key_val: None,
        channel_key: None,
        channel_two_way: true,
    }
}

pub(crate) fn consume_wrapper_site(func: FuncId, alias: Sym) -> WrapperCallSite {
    WrapperCallSite {
        func,
        kind: ReactiveWrapperKind::ContextConsume { alias },
        init_arg: None,
        channel_domain: None,
        channel_key_val: None,
        channel_key: None,
        channel_two_way: true,
    }
}

pub(crate) fn channel_wrapper_site(
    func: FuncId,
    domain: ChannelDomain,
    key: Option<Sym>,
    init_arg: Option<ValueId>,
    two_way: bool,
) -> WrapperCallSite {
    WrapperCallSite {
        func,
        kind: ReactiveWrapperKind::ChannelBacked,
        init_arg,
        channel_domain: Some(domain),
        channel_key_val: None,
        channel_key: key,
        channel_two_way: two_way,
    }
}

type ReactiveModelHook =
    Arc<dyn Fn(&Module, &ModuleLinkTable, &mut ReactiveModelIndex) + Send + Sync>;
type BuildTaintHook =
    Arc<dyn Fn(&ReactiveTaintBuildCtx<'_>, &mut ReactiveTaintIndex) + Send + Sync>;
type ViewEdgesHook = Arc<
    dyn Fn(
            &ReactiveTaintViewCtx<'_, '_>,
            &mut ReactiveTaintIndex,
            &mut BTreeMap<InstId, Vec<FuncId>>,
        ) + Send
        + Sync,
>;

#[derive(Clone, Copy, PartialEq, Eq)]
enum TestBaseKind {
    HostAbility,
    BaseView,
}

fn resolve_test_base_kind(
    module: &Module,
    links: &ModuleLinkTable,
    owner_cid: ClassId,
    heritage: Option<ValueId>,
) -> Option<TestBaseKind> {
    let hv = peel_movs(module, heritage?);
    let ValueDef::Inst(hiid) = module.value(hv)?.def else {
        return None;
    };
    let _ = links;
    let name = match &module.inst(hiid)?.op {
        Op::TryGetGlobal { name, .. } => module.sym.resolve(*name),
        Op::LoadModuleVar { index, kind } if !kind.is_local() => module
            .module_records
            .iter()
            .find(|r| r.owner_class == Some(owner_cid))
            .and_then(|r| match &r.kind {
                erek_ir::ModuleRecordKind::Esm(esm) => {
                    esm.imports.get(*index as usize).and_then(|imp| match imp {
                        erek_ir::module::ImportDecl::Regular {
                            import_name,
                            local_name,
                            ..
                        } => {
                            let imp_s = module.sym.resolve(*import_name)?;
                            if imp_s == "default" {
                                module.sym.resolve(*local_name)
                            } else {
                                Some(imp_s)
                            }
                        }
                        _ => None,
                    })
                }
                _ => None,
            }),
        _ => None,
    }?;
    match name {
        "HostAbility" => Some(TestBaseKind::HostAbility),
        "BaseView" => Some(TestBaseKind::BaseView),
        _ => None,
    }
}

fn collect_define_class_methods(
    module: &Module,
    cls: &erek_ir::DefineClassData,
) -> Vec<(String, FuncId, bool, FunctionKind)> {
    let mut out = Vec::new();
    let Some(Const::ArrayLiteral(items)) = module.consts.get(cls.members) else {
        return out;
    };
    let mut pair_idx = 0usize;
    let mut idx = 0usize;
    while idx + 1 < items.len() {
        if let (Some(Const::String(nsym)), Some(Const::MethodRef { func, kind })) = (
            module.consts.get(items[idx]),
            module.consts.get(items[idx + 1]),
        ) {
            let is_static = cls.member_attrs.get(pair_idx).is_some_and(|a| a.is_static);
            let fkind = cls
                .member_attrs
                .get(pair_idx)
                .map(|a| a.kind)
                .unwrap_or_else(|| match kind {
                    LitMethodKind::Getter => FunctionKind::Getter,
                    LitMethodKind::Setter => FunctionKind::Setter,
                    _ => module
                        .func(*func)
                        .map_or(FunctionKind::Function, |fd| fd.kind),
                });
            if let Some(mname) = module.sym.resolve(*nsym) {
                out.push((mname.to_owned(), *func, is_static, fkind));
            }
            pair_idx += 1;
            idx += 2;
        } else {
            idx += 1;
        }
    }
    out
}

pub(crate) fn populate_test_reactive_bridges(module: &Module, reactive: &mut ReactiveModelIndex) {
    let mut grouped: BTreeMap<(InstId, Sym), (Option<FuncId>, Option<FuncId>)> = BTreeMap::new();
    for acc in &reactive.class_accessors {
        if acc.is_static {
            continue;
        }
        let entry = grouped.entry((acc.class_site, acc.prop)).or_default();
        if let Some(g) = acc.getter {
            entry.0 = Some(g);
        }
        if let Some(s) = acc.setter {
            entry.1 = Some(s);
        }
    }
    for ((cls_site, prop_sym), (getter, setter)) in grouped {
        let Some(gf) = getter else {
            continue;
        };
        let Some((gbp, unwraps_observed)) =
            recognize_reactive_getter_body(module, gf, &reactive.get_raw_object_calls)
        else {
            continue;
        };
        if let Some(sf) = setter
            && !recognize_reactive_setter_body(module, sf, gbp)
        {
            continue;
        }
        let bridge = ReactiveAccessorBridge {
            class_site: cls_site,
            prop: prop_sym,
            backing_prop: gbp,
            getter: gf,
            setter,
            unwraps_observed,
        };
        reactive
            .bridges_by_class_prop
            .insert((cls_site, prop_sym), bridge);
        reactive
            .bridges_by_class
            .entry(cls_site)
            .or_default()
            .push(bridge);
        for afid in [Some(gf), setter].into_iter().flatten() {
            let Some(fd) = module.func(afid) else {
                continue;
            };
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    if let Some(Op::Call { callee, args, .. }) = module.inst(iid).map(|i| &i.op)
                        && let Some(ValueDef::Inst(load_iid)) =
                            module.value(peel_movs(module, *callee)).map(|v| v.def)
                        && let Some(Op::LoadProp { object, name }) =
                            module.inst(load_iid).map(|i| &i.op)
                    {
                        let op = match module.sym.resolve(*name) {
                            Some("get" | "getUnmonitored") if args.is_empty() => {
                                Some(WrapperMethodOp::Get)
                            }
                            Some("set" | "reset") if args.len() == 1 => {
                                Some(WrapperMethodOp::Set(args[0]))
                            }
                            _ => None,
                        };
                        if let Some(op) = op {
                            reactive.wrapper_method_loads.insert(load_iid, *object);
                            reactive.wrapper_method_calls.insert(
                                iid,
                                WrapperMethodSite {
                                    func: afid,
                                    load_inst: load_iid,
                                    recv: *object,
                                    op,
                                },
                            );
                        }
                    }
                }
            }
        }
    }
}

#[derive(Clone, Default)]
pub(crate) struct TestHostModel {
    name_rules: Option<Arc<dyn PlatformNameRules>>,
    summaries: Vec<(&'static str, Option<usize>, Summary)>,
    on_reactive_model: Option<ReactiveModelHook>,
    on_build_taint: Option<BuildTaintHook>,
    on_view_edges: Option<ViewEdgesHook>,
}

impl std::fmt::Debug for TestHostModel {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("TestHostModel").finish()
    }
}

impl TestHostModel {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    pub(crate) fn arc() -> Arc<dyn TaintPlatformModel> {
        Arc::new(Self::default())
    }

    pub(crate) fn with_name_rules(mut self, rules: Arc<dyn PlatformNameRules>) -> Self {
        self.name_rules = Some(rules);
        self
    }

    pub(crate) fn with_summary(
        mut self,
        name: &'static str,
        arity: Option<usize>,
        summary: Summary,
    ) -> Self {
        self.summaries.push((name, arity, summary));
        self
    }

    pub(crate) fn with_reactive_model(
        mut self,
        f: impl Fn(&Module, &ModuleLinkTable, &mut ReactiveModelIndex) + Send + Sync + 'static,
    ) -> Self {
        self.on_reactive_model = Some(Arc::new(f));
        self
    }

    pub(crate) fn with_taint(
        mut self,
        f: impl Fn(&ReactiveTaintBuildCtx<'_>, &mut ReactiveTaintIndex) + Send + Sync + 'static,
    ) -> Self {
        self.on_build_taint = Some(Arc::new(f));
        self
    }

    pub(crate) fn with_view_edges(
        mut self,
        f: impl Fn(
            &ReactiveTaintViewCtx<'_, '_>,
            &mut ReactiveTaintIndex,
            &mut BTreeMap<InstId, Vec<FuncId>>,
        ) + Send
        + Sync
        + 'static,
    ) -> Self {
        self.on_view_edges = Some(Arc::new(f));
        self
    }

    pub(crate) fn into_arc(self) -> Arc<dyn TaintPlatformModel> {
        Arc::new(self)
    }
}

impl TaintPlatformModel for TestHostModel {
    fn name_rules(&self) -> &dyn PlatformNameRules {
        self.name_rules
            .as_deref()
            .unwrap_or(&EmptyPlatformNameRules)
    }

    fn plan_entry(
        &self,
        module: &Module,
        links: &ModuleLinkTable,
        _manifest_json: Option<&str>,
    ) -> EntryPlan {
        let mut plan = plan_module_init_entries(module, links);
        let mut has_ability = false;
        for (fi, fd) in module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            let owner_cid = links.func_class(fid).unwrap_or(fd.class_id);
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(Op::DefineClass(cls) | Op::DefineSendableClass(cls)) =
                        module.inst(iid).map(|i| &i.op)
                    else {
                        continue;
                    };
                    let Some(kind) = resolve_test_base_kind(module, links, owner_cid, cls.heritage)
                    else {
                        continue;
                    };
                    let methods = collect_define_class_methods(module, cls);
                    match kind {
                        TestBaseKind::HostAbility => {
                            has_ability = true;
                            let mut creation_calls = Vec::new();
                            let mut steady_calls = Vec::new();
                            let mut teardown_calls = Vec::new();
                            for (mname, mfid, is_static, fkind) in methods {
                                if is_static
                                    || matches!(fkind, FunctionKind::Getter | FunctionKind::Setter)
                                {
                                    continue;
                                }
                                match mname.as_str() {
                                    "onCreate" => creation_calls.push(LifecycleHookCall {
                                        func: mfid,
                                        args: vec![
                                            LifecycleArgSpec::SharedPreamble(0),
                                            LifecycleArgSpec::SharedPreamble(1),
                                        ],
                                    }),
                                    "onDestroy" => teardown_calls.push(LifecycleHookCall {
                                        func: mfid,
                                        args: Vec::new(),
                                    }),
                                    "onNewWant" => steady_calls.push(LifecycleHookCall {
                                        func: mfid,
                                        args: vec![
                                            LifecycleArgSpec::SharedPreamble(0),
                                            LifecycleArgSpec::SharedPreamble(1),
                                        ],
                                    }),
                                    _ => steady_calls.push(LifecycleHookCall {
                                        func: mfid,
                                        args: Vec::new(),
                                    }),
                                }
                            }
                            plan.components.push(LifecycleComponentSpec {
                                class_id: owner_cid,
                                ctor: cls.ctor,
                                ctor_args: Vec::new(),
                                context_prop: Some(ContextPropSpec {
                                    prop_name: "context",
                                    global_marker: TEST_HOST_CTX_GLOBAL,
                                }),
                                creation_calls,
                                steady_calls,
                                teardown_calls,
                            });
                        }
                        TestBaseKind::BaseView => {
                            let mut creation_calls = Vec::new();
                            let mut steady_calls = Vec::new();
                            let mut teardown_calls = Vec::new();
                            for (mname, mfid, is_static, fkind) in methods {
                                if is_static
                                    || matches!(fkind, FunctionKind::Getter | FunctionKind::Setter)
                                {
                                    continue;
                                }
                                match mname.as_str() {
                                    "aboutToAppear" => {
                                        creation_calls.push(LifecycleHookCall {
                                            func: mfid,
                                            args: Vec::new(),
                                        });
                                    }
                                    "onPageShow" | "initialRender" | "build" | "rerender"
                                    | "updateStateVars" | "onBackPress" | "onPageHide" => {
                                        steady_calls.push(LifecycleHookCall {
                                            func: mfid,
                                            args: Vec::new(),
                                        });
                                    }
                                    "aboutToDisappear" => {
                                        teardown_calls.push(LifecycleHookCall {
                                            func: mfid,
                                            args: Vec::new(),
                                        });
                                    }
                                    _ => {}
                                }
                            }
                            plan.components.push(LifecycleComponentSpec {
                                class_id: owner_cid,
                                ctor: cls.ctor,
                                ctor_args: vec![
                                    LifecycleArgSpec::Undefined,
                                    LifecycleArgSpec::FreshEmptyObject,
                                ],
                                context_prop: None,
                                creation_calls,
                                steady_calls,
                                teardown_calls,
                            });
                        }
                    }
                }
            }
        }
        if has_ability {
            plan.shared_preamble = vec![
                SharedPreambleInit::GlobalLoad(TEST_HOST_INTENT_GLOBAL),
                SharedPreambleInit::EmptyObject,
            ];
        }
        plan
    }

    fn build_reactive_model(&self, module: &Module, links: &ModuleLinkTable) -> ReactiveModelIndex {
        let lex_env = StaticLexEnvIndex::build(module, links);
        let mut rm =
            ReactiveModelIndex::from_es_accessors_with_links_and_lex_env(module, links, &lex_env);
        let mut work: VecDeque<FuncId> = VecDeque::new();
        for (fi, fd) in module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            let owner_cid = links.func_class(fid).unwrap_or(fd.class_id);
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    match module.inst(iid).map(|i| &i.op) {
                        Some(Op::DefineClass(cls) | Op::DefineSendableClass(cls)) => {
                            rm.ctor_to_class_site.insert(cls.ctor, iid);
                            match resolve_test_base_kind(module, links, owner_cid, cls.heritage) {
                                Some(TestBaseKind::BaseView) => {
                                    rm.reactive_view_classes.insert(iid);
                                    if rm.view_related_funcs.insert(cls.ctor) {
                                        work.push_back(cls.ctor);
                                    }
                                    for (_, mfid, _, _) in collect_define_class_methods(module, cls)
                                    {
                                        if rm.view_related_funcs.insert(mfid) {
                                            work.push_back(mfid);
                                        }
                                    }
                                }
                                Some(TestBaseKind::HostAbility) => {
                                    rm.sdk_lifecycle_classes.insert(iid);
                                }
                                None => {}
                            }
                        }
                        Some(Op::Call { callee, args, .. }) if args.len() == 1 => {
                            if let Some(ValueDef::Inst(liid)) =
                                module.value(peel_movs(module, *callee)).map(|v| v.def)
                                && let Some(Op::LoadProp { object, name }) =
                                    module.inst(liid).map(|i| &i.op)
                                && module.sym.resolve(*name) == Some("create")
                                && resolve_test_base_kind(module, links, owner_cid, Some(*object))
                                    == Some(TestBaseKind::BaseView)
                            {
                                rm.root_registration_calls.insert(iid);
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        for acc in &rm.class_accessors {
            if rm.reactive_view_classes.contains(&acc.class_site) {
                for afid in [acc.getter, acc.setter].into_iter().flatten() {
                    if rm.view_related_funcs.insert(afid) {
                        work.push_back(afid);
                    }
                }
            }
        }
        while let Some(cur) = work.pop_front() {
            let Some(fd) = module.func(cur) else {
                continue;
            };
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    if let Some(Op::DefineFunc { body, .. }) = module.inst(iid).map(|i| &i.op)
                        && rm.view_related_funcs.insert(*body)
                    {
                        work.push_back(*body);
                    }
                }
            }
        }
        populate_test_reactive_bridges(module, &mut rm);
        if let Some(hook) = &self.on_reactive_model {
            hook(module, links, &mut rm);
        }
        rm
    }

    fn framework_summaries(&self) -> Vec<(&'static str, Option<usize>, Summary)> {
        let mut out = vec![(
            "BaseView.create",
            Some(1),
            Summary::new("BaseView.create").exclusive(),
        )];
        out.extend(self.summaries.iter().cloned());
        out
    }

    fn build_reactive_taint(&self, ctx: &ReactiveTaintBuildCtx<'_>) -> ReactiveTaintIndex {
        let mut idx =
            ReactiveTaintIndex::from_reactive_model_bridges(ctx.module, ctx.reactive_model);
        for &iid in &ctx.reactive_model.root_registration_calls {
            idx.view_create_calls.insert(iid);
        }
        for (&ctor_fid, &csite) in &ctx.reactive_model.ctor_to_class_site {
            if !ctx.reactive_model.reactive_view_classes.contains(&csite)
                && !ctx.reactive_model.sdk_lifecycle_classes.contains(&csite)
            {
                continue;
            }
            let Some(fd) = ctx.module.func(ctor_fid) else {
                continue;
            };
            let own_this = fd.params.get(2).copied();
            for &b in &fd.blocks {
                let Some(bb) = ctx.module.block(b) else {
                    continue;
                };
                for &iid in &bb.insts {
                    if let Some(Op::Call {
                        kind:
                            CallKind::Super
                            | CallKind::SuperForwardAllArgs
                            | CallKind::SuperSpread
                            | CallKind::SuperArrow,
                        ..
                    }) = ctx.module.inst(iid).map(|i| &i.op)
                    {
                        idx.sdk_super_ctor_calls.insert(iid, own_this);
                    }
                }
            }
        }
        if let Some(hook) = &self.on_build_taint {
            hook(ctx, &mut idx);
        }
        idx
    }

    fn populate_reactive_view_edges(
        &self,
        ctx: &ReactiveTaintViewCtx<'_, '_>,
        index: &mut ReactiveTaintIndex,
        gap_edges: &mut BTreeMap<InstId, Vec<FuncId>>,
    ) {
        if let Some(hook) = &self.on_view_edges {
            hook(ctx, index, gap_edges);
        }
    }
}
