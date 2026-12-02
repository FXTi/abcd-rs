//! Shared IR module scaffolding for `erek-taint` integration tests.

#![allow(
    dead_code,
    reason = "shared test scaffolding helpers; individual test modules use subsets"
)]

use erek_ir::consts::Const;
use erek_ir::function::{Block, Catch, FunctionData, Inst, TryRegion, Value};
use erek_ir::module::{ClassData, FunctionKind};
use erek_ir::ty::Ty;
use erek_ir::{
    BlockId, ClassId, ConstId, Edge, EdgeKind, FuncId, InstId, Loc, Module, Op, Sym, ValueDef,
    ValueId,
};

// ── IR module scaffolding (mechanism/probe tests) ────────────────────

/// A module with one empty class record (the function home).
pub fn mk_module() -> Module {
    let mut m = Module::new();
    let name = m.sym.intern("Ltest;");
    m.classes.push(ClassData::new(name, name));
    m
}

/// A fresh named function with one (entry) block, wired into class 0.
pub fn add_func_named(m: &mut Module, name: &str) -> FuncId {
    let raw = name;
    let name = m.sym.intern(name);
    let id = FuncId::new(m.functions.len() as u32);
    let mut fd = FunctionData::new(ClassId::new(0), name, FunctionKind::Function);
    if raw == "func_main_0" {
        fd.role = erek_ir::FuncRole::ModuleInit;
    } else if raw == "<cctor>" {
        fd.role = erek_ir::FuncRole::ClassStaticInit;
    }
    m.functions.push(fd);
    m.classes[0].methods.push(id);
    add_block(m, id); // entry
    id
}

/// A fresh external (bodyless) function record: no blocks at all.
pub fn add_external_func(m: &mut Module, name: &str) -> FuncId {
    let name = m.sym.intern(name);
    let id = FuncId::new(m.functions.len() as u32);
    let mut fd = FunctionData::new(ClassId::new(0), name, FunctionKind::Function);
    fd.is_external = true;
    m.functions.push(fd);
    m.classes[0].methods.push(id);
    id
}

/// A fresh empty block appended to `f`.
pub fn add_block(m: &mut Module, f: FuncId) -> BlockId {
    let id = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    m.func_mut(f).unwrap().blocks.push(id);
    id
}

/// Append an instruction without wiring a result, with a location.
pub fn push_inst_loc(m: &mut Module, b: BlockId, op: Op, loc: Option<Loc>) -> InstId {
    let id = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op,
        result: None,
        block: b,
        loc,
    });
    m.block_mut(b).unwrap().insts.push(id);
    id
}

/// Append an instruction without wiring a result.
pub fn push_inst(m: &mut Module, b: BlockId, op: Op) -> InstId {
    push_inst_loc(m, b, op, None)
}

/// Append an op that produces a value; returns the result value.
pub fn emit(m: &mut Module, b: BlockId, op: Op) -> ValueId {
    emit_loc(m, b, op, None)
}

/// Append an op with a location that produces a value; returns the
/// result value.
pub fn emit_loc(m: &mut Module, b: BlockId, op: Op, loc: Option<Loc>) -> ValueId {
    assert!(op.has_result());
    let inst = push_inst_loc(m, b, op, loc);
    let val = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::Inst(inst),
        ty: Ty::Any,
    });
    m.inst_mut(inst).unwrap().result = Some(val);
    val
}

/// Append an op that produces no value; returns the instruction.
pub fn emit_void(m: &mut Module, b: BlockId, op: Op) -> InstId {
    assert!(!op.has_result());
    push_inst(m, b, op)
}

/// Append an op with a location that produces no value.
pub fn emit_void_loc(m: &mut Module, b: BlockId, op: Op, loc: Option<Loc>) -> InstId {
    assert!(!op.has_result());
    push_inst_loc(m, b, op, loc)
}

/// Append a parameter value (`params[0]` = `this` by convention).
pub fn add_param(m: &mut Module, f: FuncId, idx: u16) -> ValueId {
    let val = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::Param(idx),
        ty: Ty::Any,
    });
    m.func_mut(f).unwrap().params.push(val);
    val
}

/// Append the exception-parameter value delivered at a handler entry.
pub fn add_exception_param(m: &mut Module, handler: BlockId) -> ValueId {
    let val = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::ExceptionParam(handler),
        ty: Ty::Any,
    });
    val
}

/// Record a Normal edge (on the successor side, as the IR stores them).
pub fn link(m: &mut Module, from: BlockId, to: BlockId) {
    m.block_mut(to).unwrap().preds.push(Edge {
        from,
        kind: EdgeKind::Normal,
    });
}

/// Add a try region protecting `protected` with a single catch-all
/// handler.
pub fn add_try(m: &mut Module, f: FuncId, protected: Vec<BlockId>, handler: BlockId, exc: ValueId) {
    for &p in &protected {
        m.block_mut(handler).unwrap().preds.push(Edge {
            from: p,
            kind: EdgeKind::Exceptional,
        });
    }
    m.func_mut(f).unwrap().try_regions.push(TryRegion {
        protected,
        catches: vec![Catch {
            handler,
            exception: exc,
            type_class: None,
        }],
    });
}

/// The entry block of `f`.
pub fn entry_of(m: &Module, f: FuncId) -> BlockId {
    m.func(f).unwrap().blocks[0]
}

/// `lhs + rhs`.
pub fn add(m: &mut Module, b: BlockId, l: ValueId, r: ValueId) -> ValueId {
    emit(
        m,
        b,
        Op::BinaryOp {
            op: erek_ir::BinOp::Add,
            lhs: l,
            rhs: r,
        },
    )
}

/// A number literal load.
pub fn load_number(m: &mut Module, b: BlockId, x: f64) -> ValueId {
    let c = m.consts.push(Const::number(x));
    emit(m, b, Op::LoadConst(c))
}

/// A string literal load; returns the value.
pub fn load_string(m: &mut Module, b: BlockId, s: &str) -> ValueId {
    let sym = m.sym.intern(s);
    let c = m.consts.push(Const::String(sym));
    emit(m, b, Op::LoadConst(c))
}

/// Intern a name.
pub fn intern(m: &mut Module, s: &str) -> Sym {
    m.sym.intern(s)
}

/// An `AllocObject` site.
pub fn alloc_object(m: &mut Module, b: BlockId) -> ValueId {
    let shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    emit(m, b, Op::AllocObject { shape })
}

/// An `AllocArray` site (empty array).
pub fn alloc_array(m: &mut Module, b: BlockId) -> ValueId {
    emit(m, b, Op::AllocArray { shape: None })
}

/// `TryGetGlobal(name)` (no default).
pub fn try_get_global(m: &mut Module, b: BlockId, name: &str) -> ValueId {
    let sym = intern(m, name);
    emit(
        m,
        b,
        Op::TryGetGlobal {
            name: sym,
            default: None,
        },
    )
}

/// The ConstId of a pushed constant (for odd test needs).
pub fn push_const(m: &mut Module, c: Const) -> ConstId {
    m.consts.push(c)
}

/// A const-defined value (`ValueDef::Const`, no instruction).
pub fn const_value(m: &mut Module, c: Const) -> ValueId {
    let cid = m.consts.push(c);
    let val = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::Const(cid),
        ty: Ty::Any,
    });
    val
}

/// A `Const::MethodRef` load (function value as a pooled constant).
pub fn load_method_ref(m: &mut Module, b: BlockId, func: FuncId) -> ValueId {
    let c = m.consts.push(Const::MethodRef {
        func,
        kind: erek_ir::LitMethodKind::Method,
    });
    emit(m, b, Op::LoadConst(c))
}

/// Define + allocate a closure of `body` in block `b`; returns the
/// closure value.
pub fn closure_of(m: &mut Module, b: BlockId, body: FuncId) -> ValueId {
    let def = emit(
        m,
        b,
        Op::DefineFunc {
            body,
            env: erek_ir::EnvBase::Current,
            captures: vec![],
            length: 0,
        },
    );
    emit(m, b, Op::AllocClosure { func: def })
}

// ── Neutral test host platform model (`ADR-26` §3) ───────────────────

pub const TEST_HOST_CTX_GLOBAL: &str = "__erek_host_ctx__";
pub const TEST_HOST_INTENT_GLOBAL: &str = "__erek_host_intent__";

pub fn observed_wrapper_site(
    func: FuncId,
    init_arg: Option<ValueId>,
) -> erek_analysis::callgraph::reactive::WrapperCallSite {
    use erek_analysis::callgraph::reactive::{ReactiveWrapperKind, WrapperCallSite};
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

pub fn two_way_wrapper_site(
    func: FuncId,
    init_arg: Option<ValueId>,
) -> erek_analysis::callgraph::reactive::WrapperCallSite {
    use erek_analysis::callgraph::reactive::{ReactiveWrapperKind, WrapperCallSite};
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

pub fn consume_wrapper_site(
    func: FuncId,
    alias: Sym,
) -> erek_analysis::callgraph::reactive::WrapperCallSite {
    use erek_analysis::callgraph::reactive::{ReactiveWrapperKind, WrapperCallSite};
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

pub fn channel_wrapper_site(
    func: FuncId,
    domain: erek_taint::reactive::ChannelDomain,
    key: Option<Sym>,
    init_arg: Option<ValueId>,
    two_way: bool,
) -> erek_analysis::callgraph::reactive::WrapperCallSite {
    use erek_analysis::callgraph::reactive::{ReactiveWrapperKind, WrapperCallSite};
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

type ReactiveModelHook = std::sync::Arc<
    dyn Fn(
            &Module,
            &erek_analysis::module_link::ModuleLinkTable,
            &mut erek_analysis::callgraph::ReactiveModelIndex,
        ) + Send
        + Sync,
>;
type BuildTaintHook = std::sync::Arc<
    dyn Fn(
            &erek_taint::platform::ReactiveTaintBuildCtx<'_>,
            &mut erek_taint::reactive::ReactiveTaintIndex,
        ) + Send
        + Sync,
>;
type ViewEdgesHook = std::sync::Arc<
    dyn Fn(
            &erek_taint::platform::ReactiveTaintViewCtx<'_, '_>,
            &mut erek_taint::reactive::ReactiveTaintIndex,
            &mut std::collections::BTreeMap<InstId, Vec<FuncId>>,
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
    owner_cid: ClassId,
    heritage: Option<ValueId>,
) -> Option<TestBaseKind> {
    let hv = erek_analysis::dataflow::heap::peel_movs(module, heritage?);
    let ValueDef::Inst(hiid) = module.value(hv)?.def else {
        return None;
    };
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
                    erek_ir::LitMethodKind::Getter => FunctionKind::Getter,
                    erek_ir::LitMethodKind::Setter => FunctionKind::Setter,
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

fn populate_test_reactive_bridges(
    module: &Module,
    reactive: &mut erek_analysis::callgraph::ReactiveModelIndex,
) {
    use erek_analysis::callgraph::reactive::{
        ReactiveAccessorBridge, WrapperMethodOp, WrapperMethodSite, recognize_reactive_getter_body,
        recognize_reactive_setter_body,
    };
    let mut grouped: std::collections::BTreeMap<(InstId, Sym), (Option<FuncId>, Option<FuncId>)> =
        std::collections::BTreeMap::new();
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
                        && let Some(ValueDef::Inst(load_iid)) = module
                            .value(erek_analysis::dataflow::heap::peel_movs(module, *callee))
                            .map(|v| v.def)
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
pub struct TestHostModel {
    name_rules: Option<std::sync::Arc<dyn erek_taint::platform::PlatformNameRules>>,
    summaries: Vec<(&'static str, Option<usize>, erek_taint::Summary)>,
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
    pub fn new() -> Self {
        Self::default()
    }

    pub fn arc() -> std::sync::Arc<dyn erek_taint::platform::TaintPlatformModel> {
        std::sync::Arc::new(Self::default())
    }

    pub fn with_name_rules(
        mut self,
        rules: std::sync::Arc<dyn erek_taint::platform::PlatformNameRules>,
    ) -> Self {
        self.name_rules = Some(rules);
        self
    }

    pub fn with_summary(
        mut self,
        name: &'static str,
        arity: Option<usize>,
        summary: erek_taint::Summary,
    ) -> Self {
        self.summaries.push((name, arity, summary));
        self
    }

    pub fn with_reactive_model(
        mut self,
        f: impl Fn(
            &Module,
            &erek_analysis::module_link::ModuleLinkTable,
            &mut erek_analysis::callgraph::ReactiveModelIndex,
        ) + Send
        + Sync
        + 'static,
    ) -> Self {
        self.on_reactive_model = Some(std::sync::Arc::new(f));
        self
    }

    pub fn with_taint(
        mut self,
        f: impl Fn(
            &erek_taint::platform::ReactiveTaintBuildCtx<'_>,
            &mut erek_taint::reactive::ReactiveTaintIndex,
        ) + Send
        + Sync
        + 'static,
    ) -> Self {
        self.on_build_taint = Some(std::sync::Arc::new(f));
        self
    }

    pub fn with_view_edges(
        mut self,
        f: impl Fn(
            &erek_taint::platform::ReactiveTaintViewCtx<'_, '_>,
            &mut erek_taint::reactive::ReactiveTaintIndex,
            &mut std::collections::BTreeMap<InstId, Vec<FuncId>>,
        ) + Send
        + Sync
        + 'static,
    ) -> Self {
        self.on_view_edges = Some(std::sync::Arc::new(f));
        self
    }

    pub fn into_arc(self) -> std::sync::Arc<dyn erek_taint::platform::TaintPlatformModel> {
        std::sync::Arc::new(self)
    }
}

impl erek_taint::platform::TaintPlatformModel for TestHostModel {
    fn name_rules(&self) -> &dyn erek_taint::platform::PlatformNameRules {
        self.name_rules
            .as_deref()
            .unwrap_or(&erek_taint::platform::EmptyPlatformNameRules)
    }

    fn plan_entry(
        &self,
        module: &Module,
        links: &erek_analysis::module_link::ModuleLinkTable,
        _manifest_json: Option<&str>,
    ) -> erek_analysis::lifecycle::EntryPlan {
        use erek_analysis::lifecycle::{
            ContextPropSpec, LifecycleArgSpec, LifecycleComponentSpec, LifecycleHookCall,
            SharedPreambleInit, plan_module_init_entries,
        };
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
                    let Some(kind) = resolve_test_base_kind(module, owner_cid, cls.heritage) else {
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
                                    "aboutToAppear" => creation_calls.push(LifecycleHookCall {
                                        func: mfid,
                                        args: Vec::new(),
                                    }),
                                    "onPageShow" | "initialRender" | "build" | "rerender"
                                    | "updateStateVars" | "onBackPress" | "onPageHide" => {
                                        steady_calls.push(LifecycleHookCall {
                                            func: mfid,
                                            args: Vec::new(),
                                        });
                                    }
                                    "aboutToDisappear" => teardown_calls.push(LifecycleHookCall {
                                        func: mfid,
                                        args: Vec::new(),
                                    }),
                                    _ if module.func(mfid).is_some_and(|mfd| {
                                        mfd.blocks.iter().any(|&mb| {
                                            module.block(mb).is_some_and(|mbb| {
                                                mbb.insts.iter().any(|&mi| {
                                                    matches!(
                                                        module.inst(mi).map(|i| &i.op),
                                                        Some(Op::LoadProp { name, .. })
                                                            if matches!(
                                                                module.sym.resolve(*name),
                                                                Some(
                                                                    "observeComponentCreation"
                                                                        | "observeComponentCreation2"
                                                                )
                                                            )
                                                    )
                                                })
                                            })
                                        })
                                    }) =>
                                    {
                                        steady_calls.push(LifecycleHookCall {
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

    fn build_reactive_model(
        &self,
        module: &Module,
        links: &erek_analysis::module_link::ModuleLinkTable,
    ) -> erek_analysis::callgraph::ReactiveModelIndex {
        let lex_env = erek_analysis::dataflow::StaticLexEnvIndex::build(module, links);
        let mut rm =
            erek_analysis::callgraph::ReactiveModelIndex::from_es_accessors_with_links_and_lex_env(
                module, links, &lex_env,
            );
        let mut work: std::collections::VecDeque<FuncId> = std::collections::VecDeque::new();
        for (fi, fd) in module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            let owner_cid = links.func_class(fid).unwrap_or(fd.class_id);
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    match module.inst(iid).map(|i| &i.op) {
                        Some(Op::DefineClass(cls) | Op::DefineSendableClass(cls)) => {
                            rm.ctor_to_class_site.insert(cls.ctor, iid);
                            match resolve_test_base_kind(module, owner_cid, cls.heritage) {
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
                            if let Some(ValueDef::Inst(liid)) = module
                                .value(erek_analysis::dataflow::heap::peel_movs(module, *callee))
                                .map(|v| v.def)
                                && let Some(Op::LoadProp { object, name }) =
                                    module.inst(liid).map(|i| &i.op)
                                && module.sym.resolve(*name) == Some("create")
                                && resolve_test_base_kind(module, owner_cid, Some(*object))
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
        if rm.all_channel_writer_funcs[0].is_empty()
            && rm.all_channel_writer_funcs[1].is_empty()
            && (!rm.channel_api_calls.is_empty()
                || !rm.cand_channel_handle_calls.is_empty()
                || !rm.wrapper_calls.is_empty())
        {
            use erek_analysis::callgraph::reactive::{CandChannelOp, ChannelApiCall};
            let mut inst_func: std::collections::HashMap<InstId, FuncId> =
                std::collections::HashMap::new();
            for (fi, fd) in module.functions.iter().enumerate() {
                let fid = FuncId::new(fi as u32);
                for &b in &fd.blocks {
                    if let Some(bb) = module.block(b) {
                        for &iid in &bb.insts {
                            inst_func.insert(iid, fid);
                        }
                    }
                }
            }
            let mut all_w: [std::collections::BTreeSet<FuncId>; 2] = Default::default();
            let mut dyn_w: [std::collections::BTreeSet<FuncId>; 2] = Default::default();
            let mut by_key: [std::collections::BTreeMap<Sym, std::collections::BTreeSet<FuncId>>;
                2] = Default::default();
            for (&iid, call) in &rm.channel_api_calls {
                let Some(&fid) = inst_func.get(&iid) else {
                    continue;
                };
                match *call {
                    ChannelApiCall::Write { domain, key, .. } => {
                        let di = domain.idx();
                        all_w[di].insert(fid);
                        if let Some(k) = key {
                            by_key[di].entry(k).or_default().insert(fid);
                        } else {
                            dyn_w[di].insert(fid);
                        }
                    }
                    ChannelApiCall::NewHandle {
                        domain,
                        init_obj: Some(_),
                    } => {
                        let di = domain.idx();
                        all_w[di].insert(fid);
                        dyn_w[di].insert(fid);
                    }
                    _ => {}
                }
            }
            for cand in rm.cand_channel_handle_calls.values() {
                let di = cand.domain.idx();
                match cand.op {
                    CandChannelOp::Write { key, .. }
                    | CandChannelOp::Wrapper {
                        key,
                        init_arg: Some(_),
                        ..
                    } => {
                        all_w[di].insert(cand.func);
                        if let Some(k) = key {
                            by_key[di].entry(k).or_default().insert(cand.func);
                        } else {
                            dyn_w[di].insert(cand.func);
                        }
                    }
                    _ => {}
                }
            }
            for w in rm.wrapper_calls.values() {
                if let Some(dom) = w.channel_domain
                    && w.init_arg.is_some()
                {
                    let di = dom.idx();
                    all_w[di].insert(w.func);
                    if let Some(k) = w.channel_key {
                        by_key[di].entry(k).or_default().insert(w.func);
                    } else {
                        dyn_w[di].insert(w.func);
                    }
                }
            }
            for di in 0..2 {
                rm.all_channel_writer_funcs[di] = all_w[di].iter().copied().collect();
                rm.dyn_channel_writer_funcs[di] = dyn_w[di].iter().copied().collect();
                rm.channel_writer_funcs_by_key[di] = by_key[di]
                    .iter()
                    .map(|(&k, set)| (k, set.iter().copied().collect()))
                    .collect();
            }
        }
        rm.rebuild_derived_tables();
        rm
    }

    fn framework_summaries(&self) -> Vec<(&'static str, Option<usize>, erek_taint::Summary)> {
        let mut out = vec![(
            "BaseView.create",
            Some(1),
            erek_taint::Summary::new("BaseView.create").exclusive(),
        )];
        out.extend(self.summaries.iter().cloned());
        out
    }

    fn build_reactive_taint(
        &self,
        ctx: &erek_taint::platform::ReactiveTaintBuildCtx<'_>,
    ) -> erek_taint::reactive::ReactiveTaintIndex {
        let mut idx = erek_taint::reactive::ReactiveTaintIndex::from_reactive_model_bridges(
            ctx.module,
            ctx.reactive_model,
        );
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
                            erek_ir::CallKind::Super
                            | erek_ir::CallKind::SuperForwardAllArgs
                            | erek_ir::CallKind::SuperSpread
                            | erek_ir::CallKind::SuperArrow,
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
        ctx: &erek_taint::platform::ReactiveTaintViewCtx<'_, '_>,
        index: &mut erek_taint::reactive::ReactiveTaintIndex,
        gap_edges: &mut std::collections::BTreeMap<InstId, Vec<FuncId>>,
    ) {
        if let Some(hook) = &self.on_view_edges {
            hook(ctx, index, gap_edges);
        }
    }
}
