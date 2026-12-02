//! Engine-neutral steady-state `while (*)` component lifecycle harness
//! synthesis (`ADR-26` §3, `D3`).
//!
//! Synthesizes a single callerless [`FuncRole::SyntheticHarness`] entry function
//! in-place on [`Module`] from a declarative [`EntryPlan`]:
//! 1. Topological module initializers (`init_funcs`),
//! 2. Optional shared preamble values (`shared_preamble` + `pre_intern_syms`),
//! 3. Per-component singleton instantiation (`CallKind::New` or `AllocObject`),
//!    optional host-injected receiver property (`ContextPropSpec`), and
//!    creation hooks (`creation_calls`),
//! 4. Steady-state `while (*)` dispatch loop (`steady_calls`, emitted as a
//!    balanced binary `CondBranch` decision tree so RPO and dominator construction
//!    scale linearly even with hundreds of callbacks), and
//! 5. Teardown hooks (`teardown_calls`).

use std::collections::VecDeque;

use erek_ir::consts::Const;
use erek_ir::function::{Block, Edge, EdgeKind, FunctionData, Inst, Value, ValueDef};
use erek_ir::id::{BlockId, ClassId, ConstId, FuncId, InstId, ValueId};
use erek_ir::module::{FuncRole, FunctionKind, Modifiers, Module};
use erek_ir::op::{CallKind, Op};
use erek_ir::ty::Ty;

use crate::module_link::ModuleLinkTable;

/// Default synthetic lifecycle harness function name.
pub const DEFAULT_LIFECYCLE_HARNESS_FUNC: &str = "__erek_lifecycle_harness__";

/// Default nondeterministic branch-condition global name for steady-state loops.
pub const DEFAULT_LIFECYCLE_COND_GLOBAL: &str = "__erek_lifecycle_cond__";

/// Naming configuration for a synthesized [`LifecycleHarness`].
#[derive(Clone, Debug)]
pub struct LifecycleHarnessConfig {
    /// Synthetic harness function name interned on the host class.
    pub harness_func_name: &'static str,
    /// Global symbol queried at each steady-state `while (*)` branch condition.
    pub cond_global: &'static str,
}

impl Default for LifecycleHarnessConfig {
    fn default() -> Self {
        Self {
            harness_func_name: DEFAULT_LIFECYCLE_HARNESS_FUNC,
            cond_global: DEFAULT_LIFECYCLE_COND_GLOBAL,
        }
    }
}

/// Shared preamble value materialized once in `b_entry` after `init_funcs` and
/// before component instantiation.
#[derive(Clone, Debug)]
pub enum SharedPreambleInit {
    /// Emit `TryGetGlobal { name: intern(global), default: Some(undef_val) }`.
    GlobalLoad(&'static str),
    /// Emit `AllocObject { shape: empty_shape }`.
    EmptyObject,
}

/// Declarative argument specification for component constructors and lifecycle hooks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LifecycleArgSpec {
    /// Pass the shared `undefined` constant value.
    Undefined,
    /// Pass the `idx`-th value produced by [`EntryPlan::shared_preamble`].
    SharedPreamble(usize),
    /// Materialize a fresh `AllocObject { shape: empty_shape }` in `b_entry`.
    FreshEmptyObject,
    /// Materialize `TryGetGlobal { name: intern(global), default: Some(undef_val) }` in `b_entry`.
    GlobalLoad(&'static str),
}

/// Host-injected property initialization on a component instance (`inst.<prop_name> = globalThis.<global_marker>`).
#[derive(Clone, Debug)]
pub struct ContextPropSpec {
    /// Receiver property name (for example `"context"`).
    pub prop_name: &'static str,
    /// Global marker symbol loaded via `TryGetGlobal` and stored onto the instance.
    pub global_marker: &'static str,
}

/// One lifecycle method invocation on a synthesized component receiver.
#[derive(Clone, Debug)]
pub struct LifecycleHookCall {
    /// Target method [`FuncId`].
    pub func: FuncId,
    /// Positional arguments passed after `this = inst_obj`.
    pub args: Vec<LifecycleArgSpec>,
}

/// Declarative lifecycle specification for one framework component class.
#[derive(Clone, Debug)]
pub struct LifecycleComponentSpec {
    /// Defining [`ClassId`] (informational / deterministic provenance).
    pub class_id: ClassId,
    /// Component constructor [`FuncId`] (`CallKind::New` when invocable, else `AllocObject`).
    pub ctor: FuncId,
    /// Constructor arguments when `ctor` is invoked via `CallKind::New`.
    pub ctor_args: Vec<LifecycleArgSpec>,
    /// Optional host-injected property store emitted immediately after instantiation.
    pub context_prop: Option<ContextPropSpec>,
    /// Creation-phase callbacks invoked sequentially in `b_entry`.
    pub creation_calls: Vec<LifecycleHookCall>,
    /// Steady-state callbacks dispatched arbitrarily many times inside the `while (*)` loop.
    pub steady_calls: Vec<LifecycleHookCall>,
    /// Teardown callbacks invoked sequentially after exiting the steady-state loop.
    pub teardown_calls: Vec<LifecycleHookCall>,
}

/// Planned module-initializer and component-lifecycle harness specification.
#[derive(Clone, Debug)]
pub struct EntryPlan {
    /// Harness function and branch-condition naming policy.
    pub config: LifecycleHarnessConfig,
    /// Topological module initializer sequence (`func_main_0`).
    pub init_funcs: Vec<FuncId>,
    /// Shared preamble values materialized once in `b_entry`.
    pub shared_preamble: Vec<SharedPreambleInit>,
    /// Additional symbols interned immediately after `shared_preamble` to preserve exact symbol IDs.
    pub pre_intern_syms: Vec<&'static str>,
    /// Ordered component specifications to instantiate and drive.
    pub components: Vec<LifecycleComponentSpec>,
    /// Whether the target [`Module`] has at least one class record (`!module.classes.is_empty()`).
    pub has_classes: bool,
}

/// Result of appending (or no-op finalizing) an [`EntryPlan`] onto a [`Module`].
#[derive(Clone, Debug)]
pub struct LifecycleHarness {
    /// Synthesized harness [`FuncId`], or `None` when no harness was needed.
    pub func: Option<FuncId>,
    /// `module.functions.len()` watermark recorded prior to harness synthesis.
    pub base_funcs: usize,
    /// `module.blocks.len()` watermark recorded prior to harness synthesis.
    pub base_blocks: usize,
    /// `module.insts.len()` watermark recorded prior to harness synthesis.
    pub base_insts: usize,
    /// `module.values.len()` watermark recorded prior to harness synthesis.
    pub base_values: usize,
    /// Topological module initializer sequence.
    pub init_funcs: Vec<FuncId>,
    /// Number of component specifications driven by this plan.
    pub component_count: usize,
    /// Effective root entry functions (`vec![harness_fid]` when synthesized, else initializers/defaults).
    pub entry_funcs: Vec<FuncId>,
}

impl EntryPlan {
    /// Topological module initializer sequence.
    #[must_use]
    pub fn init_funcs(&self) -> &[FuncId] {
        &self.init_funcs
    }

    /// Planned component specifications.
    #[must_use]
    pub fn components(&self) -> &[LifecycleComponentSpec] {
        &self.components
    }

    /// Whether [`Self::append`] will synthesize a lifecycle harness function
    /// (`true` iff `(!components.is_empty() || init_funcs.len() > 1) && has_classes`).
    #[must_use]
    pub fn needs_harness(&self) -> bool {
        (!self.components.is_empty() || self.init_funcs.len() > 1) && self.has_classes
    }

    /// Consume the plan without mutating `module`, returning a [`LifecycleHarness`]
    /// with `func: None`, `base_*` watermarks equal to `module.*.len()`, and
    /// computed `entry_funcs`.
    #[must_use]
    pub fn into_noop_harness(self, module: &Module) -> LifecycleHarness {
        let component_count = self.components.len();
        let entry_funcs = if self.components.is_empty() && self.init_funcs.is_empty() {
            default_single_module_entries(module)
        } else {
            self.init_funcs.clone()
        };
        LifecycleHarness {
            func: None,
            base_funcs: module.functions.len(),
            base_blocks: module.blocks.len(),
            base_insts: module.insts.len(),
            base_values: module.values.len(),
            init_funcs: self.init_funcs,
            component_count,
            entry_funcs,
        }
    }

    /// Record `base_funcs / base_blocks / base_insts / base_values` BEFORE
    /// mutating `m`, then append the creation + steady-state `while (*)`
    /// dispatch loop + teardown harness onto `m` in-place with zero `Module::clone`.
    ///
    /// If [`Self::needs_harness`] is `false` (or `m.classes.is_empty()`),
    /// delegates to [`Self::into_noop_harness`].
    pub fn append(self, m: &mut Module) -> LifecycleHarness {
        if !self.needs_harness() || m.classes.is_empty() {
            return self.into_noop_harness(m);
        }

        let base_funcs = m.functions.len();
        let base_blocks = m.blocks.len();
        let base_insts = m.insts.len();
        let base_values = m.values.len();
        let component_count = self.components.len();

        let host_cid = m
            .classes
            .iter()
            .position(|c| crate::module_link::is_global_class(m, c))
            .map_or(ClassId::new(0), |idx| ClassId::new(idx as u32));
        let harness_sym = m.sym.intern(self.config.harness_func_name);
        let harness_fid = FuncId::new(m.functions.len() as u32);
        let mut hfd = FunctionData::new(host_cid, harness_sym, FunctionKind::Function);
        hfd.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
        hfd.role = FuncRole::SyntheticHarness;
        m.functions.push(hfd);
        if let Some(cls) = m.classes.get_mut(host_cid.index()) {
            cls.methods.push(harness_fid);
        }

        let b_entry = alloc_harness_block(m, harness_fid);
        for idx in 0..3u16 {
            let vid = ValueId::new(m.values.len() as u32);
            m.values.push(Value {
                def: ValueDef::Param(idx),
                ty: Ty::Any,
            });
            if let Some(fd) = m.func_mut(harness_fid) {
                fd.params.push(vid);
            }
        }

        let undef_cid = m.consts.push(Const::Undefined);
        let undef_val = emit_inst_val(m, b_entry, Op::LoadConst(undef_cid));
        let empty_shape = m.consts.push(Const::ObjectLiteral {
            keys: Vec::new(),
            values: Vec::new(),
        });

        // 1. Run top-level module initializers in topological order.
        for &init_fid in &self.init_funcs {
            if m.func(init_fid)
                .is_none_or(|fd| fd.is_external || fd.blocks.is_empty())
            {
                continue;
            }
            let callee = const_method_ref_val(m, init_fid);
            let _ = emit_inst_val(
                m,
                b_entry,
                Op::Call {
                    callee,
                    this: Some(undef_val),
                    args: Vec::new(),
                    kind: CallKind::Direct,
                },
            );
        }

        // 2. Materialize shared preamble values and pre-interned symbols in exact order.
        let mut preamble_vals = Vec::with_capacity(self.shared_preamble.len());
        for item in &self.shared_preamble {
            let v = match item {
                SharedPreambleInit::GlobalLoad(name) => {
                    let sym = m.sym.intern(name);
                    emit_inst_val(
                        m,
                        b_entry,
                        Op::TryGetGlobal {
                            name: sym,
                            default: Some(undef_val),
                        },
                    )
                }
                SharedPreambleInit::EmptyObject => {
                    emit_inst_val(m, b_entry, Op::AllocObject { shape: empty_shape })
                }
            };
            preamble_vals.push(v);
        }
        for &sym_name in &self.pre_intern_syms {
            let _ = m.sym.intern(sym_name);
        }

        // 3. Instantiate each component once in `b_entry`, wire optional `context_prop`,
        //    invoke creation hooks, and collect steady-state & teardown hooks.
        let mut steady_calls: Vec<(FuncId, ValueId, Vec<ValueId>)> = Vec::new();
        let mut teardown_calls: Vec<(FuncId, ValueId, Vec<ValueId>)> = Vec::new();

        for comp in &self.components {
            let inst_obj = if is_invocable_internal(m, comp.ctor) {
                let ctor_args = resolve_arg_specs(
                    m,
                    b_entry,
                    &comp.ctor_args,
                    undef_val,
                    empty_shape,
                    &preamble_vals,
                );
                let callee = const_method_ref_val(m, comp.ctor);
                emit_inst_val(
                    m,
                    b_entry,
                    Op::Call {
                        callee,
                        this: None,
                        args: ctor_args,
                        kind: CallKind::New,
                    },
                )
            } else {
                emit_inst_val(m, b_entry, Op::AllocObject { shape: empty_shape })
            };

            if let Some(ctx_spec) = &comp.context_prop {
                let context_prop = m.sym.intern(ctx_spec.prop_name);
                let ctx_marker_sym = m.sym.intern(ctx_spec.global_marker);
                let ctx_obj = emit_inst_val(
                    m,
                    b_entry,
                    Op::TryGetGlobal {
                        name: ctx_marker_sym,
                        default: Some(undef_val),
                    },
                );
                emit_inst_void(
                    m,
                    b_entry,
                    Op::StoreProp {
                        object: inst_obj,
                        name: context_prop,
                        value: ctx_obj,
                    },
                );
            }

            for hook in &comp.creation_calls {
                if is_invocable_internal(m, hook.func) {
                    let args = resolve_arg_specs(
                        m,
                        b_entry,
                        &hook.args,
                        undef_val,
                        empty_shape,
                        &preamble_vals,
                    );
                    invoke_method(m, b_entry, hook.func, inst_obj, &args);
                }
            }
            for hook in &comp.steady_calls {
                if is_invocable_internal(m, hook.func) {
                    let args = resolve_arg_specs(
                        m,
                        b_entry,
                        &hook.args,
                        undef_val,
                        empty_shape,
                        &preamble_vals,
                    );
                    steady_calls.push((hook.func, inst_obj, args));
                }
            }
            for hook in &comp.teardown_calls {
                if is_invocable_internal(m, hook.func) {
                    let args = resolve_arg_specs(
                        m,
                        b_entry,
                        &hook.args,
                        undef_val,
                        empty_shape,
                        &preamble_vals,
                    );
                    teardown_calls.push((hook.func, inst_obj, args));
                }
            }
        }

        // 4. Steady-state `while (*)` dispatch loop + teardown phase (`D3`).
        if steady_calls.is_empty() {
            for (mfid, recv, args) in teardown_calls {
                invoke_method(m, b_entry, mfid, recv, &args);
            }
            emit_inst_void(m, b_entry, Op::Return { value: None });
        } else {
            let cond_sym = m.sym.intern(self.config.cond_global);
            let b_loop_head = alloc_harness_block(m, harness_fid);
            let b_teardown = alloc_harness_block(m, harness_fid);

            emit_inst_void(m, b_entry, Op::Branch { dest: b_loop_head });
            link_normal_edge(m, b_entry, b_loop_head);

            if steady_calls.len() == 1 {
                let (mfid, recv, args) = &steady_calls[0];
                let b_call = alloc_harness_block(m, harness_fid);
                let cond = emit_inst_val(
                    m,
                    b_loop_head,
                    Op::TryGetGlobal {
                        name: cond_sym,
                        default: Some(undef_val),
                    },
                );
                emit_inst_void(
                    m,
                    b_loop_head,
                    Op::CondBranch {
                        cond,
                        true_dest: b_call,
                        false_dest: b_teardown,
                    },
                );
                link_normal_edge(m, b_loop_head, b_call);
                link_normal_edge(m, b_loop_head, b_teardown);

                invoke_method(m, b_call, *mfid, *recv, args);
                emit_inst_void(m, b_call, Op::Branch { dest: b_loop_head });
                link_normal_edge(m, b_call, b_loop_head);
            } else {
                let b_tree_root = alloc_harness_block(m, harness_fid);
                let mut call_blocks = Vec::with_capacity(steady_calls.len());
                for (mfid, recv, args) in &steady_calls {
                    let b_call = alloc_harness_block(m, harness_fid);
                    invoke_method(m, b_call, *mfid, *recv, args);
                    emit_inst_void(m, b_call, Op::Branch { dest: b_loop_head });
                    link_normal_edge(m, b_call, b_loop_head);
                    call_blocks.push(b_call);
                }

                let cond = emit_inst_val(
                    m,
                    b_loop_head,
                    Op::TryGetGlobal {
                        name: cond_sym,
                        default: Some(undef_val),
                    },
                );
                emit_inst_void(
                    m,
                    b_loop_head,
                    Op::CondBranch {
                        cond,
                        true_dest: b_tree_root,
                        false_dest: b_teardown,
                    },
                );
                link_normal_edge(m, b_loop_head, b_tree_root);
                link_normal_edge(m, b_loop_head, b_teardown);

                let mut tree_q: VecDeque<(BlockId, usize, usize)> = VecDeque::new();
                tree_q.push_back((b_tree_root, 0, steady_calls.len()));
                while let Some((b_node, lo, hi)) = tree_q.pop_front() {
                    let mid = lo + (hi - lo) / 2;
                    let left_dest = if mid - lo == 1 {
                        call_blocks[lo]
                    } else {
                        alloc_harness_block(m, harness_fid)
                    };
                    let right_dest = if hi - mid == 1 {
                        call_blocks[mid]
                    } else {
                        alloc_harness_block(m, harness_fid)
                    };

                    let c_val = emit_inst_val(
                        m,
                        b_node,
                        Op::TryGetGlobal {
                            name: cond_sym,
                            default: Some(undef_val),
                        },
                    );
                    emit_inst_void(
                        m,
                        b_node,
                        Op::CondBranch {
                            cond: c_val,
                            true_dest: left_dest,
                            false_dest: right_dest,
                        },
                    );
                    link_normal_edge(m, b_node, left_dest);
                    link_normal_edge(m, b_node, right_dest);

                    if mid - lo >= 2 {
                        tree_q.push_back((left_dest, lo, mid));
                    }
                    if hi - mid >= 2 {
                        tree_q.push_back((right_dest, mid, hi));
                    }
                }
            }

            for (mfid, recv, args) in teardown_calls {
                invoke_method(m, b_teardown, mfid, recv, &args);
            }
            emit_inst_void(m, b_teardown, Op::Return { value: None });
        }

        LifecycleHarness {
            func: Some(harness_fid),
            base_funcs,
            base_blocks,
            base_insts,
            base_values,
            init_funcs: self.init_funcs,
            component_count,
            entry_funcs: vec![harness_fid],
        }
    }
}

/// Plan default engine-neutral module-initializer entries (`links.init_order()`)
/// with zero framework components.
#[must_use]
pub fn plan_module_init_entries(module: &Module, links: &ModuleLinkTable) -> EntryPlan {
    EntryPlan {
        config: LifecycleHarnessConfig::default(),
        init_funcs: links.init_order().to_vec(),
        shared_preamble: Vec::new(),
        pre_intern_syms: Vec::new(),
        components: Vec::new(),
        has_classes: !module.classes.is_empty(),
    }
}

fn default_single_module_entries(module: &Module) -> Vec<FuncId> {
    let mut mains = Vec::new();
    for (fi, fd) in module.functions.iter().enumerate() {
        if !fd.is_external
            && !fd.blocks.is_empty()
            && crate::module_link::is_module_init_func(module, fd)
        {
            mains.push(FuncId::new(fi as u32));
        }
    }
    if !mains.is_empty() {
        return mains;
    }
    module
        .functions
        .iter()
        .enumerate()
        .filter_map(|(fi, fd)| {
            (!fd.is_external && !fd.blocks.is_empty()).then_some(FuncId::new(fi as u32))
        })
        .collect()
}

fn resolve_arg_specs(
    m: &mut Module,
    b: BlockId,
    specs: &[LifecycleArgSpec],
    undef_val: ValueId,
    empty_shape: ConstId,
    preamble_vals: &[ValueId],
) -> Vec<ValueId> {
    let mut out = Vec::with_capacity(specs.len());
    for &spec in specs {
        let v = match spec {
            LifecycleArgSpec::Undefined => undef_val,
            LifecycleArgSpec::SharedPreamble(idx) => {
                preamble_vals.get(idx).copied().unwrap_or(undef_val)
            }
            LifecycleArgSpec::FreshEmptyObject => {
                emit_inst_val(m, b, Op::AllocObject { shape: empty_shape })
            }
            LifecycleArgSpec::GlobalLoad(name) => {
                let sym = m.sym.intern(name);
                emit_inst_val(
                    m,
                    b,
                    Op::TryGetGlobal {
                        name: sym,
                        default: Some(undef_val),
                    },
                )
            }
        };
        out.push(v);
    }
    out
}

fn alloc_harness_block(m: &mut Module, harness_fid: FuncId) -> BlockId {
    let bid = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    if let Some(fd) = m.func_mut(harness_fid) {
        fd.blocks.push(bid);
    }
    bid
}

fn link_normal_edge(m: &mut Module, from: BlockId, to: BlockId) {
    if let Some(bb) = m.block_mut(to) {
        bb.preds.push(Edge {
            from,
            kind: EdgeKind::Normal,
        });
    }
}

fn is_invocable_internal(m: &Module, target: FuncId) -> bool {
    m.func(target)
        .is_some_and(|fd| !fd.is_external && !fd.blocks.is_empty())
}

fn const_method_ref_val(m: &mut Module, target: FuncId) -> ValueId {
    let mref = m.consts.push(Const::method_ref(target));
    let vid = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::Const(mref),
        ty: Ty::Any,
    });
    vid
}

fn invoke_method(m: &mut Module, b: BlockId, target: FuncId, this_val: ValueId, args: &[ValueId]) {
    let Some(fd) = m.func(target) else { return };
    if fd.is_external || fd.blocks.is_empty() {
        return;
    }
    let callee = const_method_ref_val(m, target);
    let _ = emit_inst_val(
        m,
        b,
        Op::Call {
            callee,
            this: Some(this_val),
            args: args.to_vec(),
            kind: CallKind::Direct,
        },
    );
}

fn emit_inst_val(m: &mut Module, b: BlockId, op: Op) -> ValueId {
    let iid = InstId::new(m.insts.len() as u32);
    let vid = ValueId::new(m.values.len() as u32);
    m.insts.push(Inst {
        op,
        result: Some(vid),
        block: b,
        loc: None,
    });
    m.values.push(Value {
        def: ValueDef::Inst(iid),
        ty: Ty::Any,
    });
    if let Some(bb) = m.block_mut(b) {
        bb.insts.push(iid);
    }
    vid
}

fn emit_inst_void(m: &mut Module, b: BlockId, op: Op) {
    let iid = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op,
        result: None,
        block: b,
        loc: None,
    });
    if let Some(bb) = m.block_mut(b) {
        bb.insts.push(iid);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::control::Dominators;
    use erek_ir::module::{ClassData, ClassRole};

    fn add_simple_func(m: &mut Module, cid: ClassId, name: &str, role: FuncRole) -> FuncId {
        let sym = m.sym.intern(name);
        let fid = FuncId::new(m.functions.len() as u32);
        let bid = BlockId::new(m.blocks.len() as u32);
        let mut bb = Block::default();
        let iid = InstId::new(m.insts.len() as u32);
        m.insts.push(Inst {
            op: Op::Return { value: None },
            result: None,
            block: bid,
            loc: None,
        });
        bb.insts.push(iid);
        m.blocks.push(bb);
        let mut fd = FunctionData::new(cid, sym, FunctionKind::Function);
        fd.role = role;
        fd.blocks.push(bid);
        m.functions.push(fd);
        m.classes[cid.index()].methods.push(fid);
        fid
    }

    #[test]
    fn single_module_without_components_is_noop_harness() {
        let mut m = Module::new();
        let g_desc = m.sym.intern("L_GLOBAL;");
        let g_name = m.sym.intern("_GLOBAL");
        let mut g_cls = ClassData::new(g_desc, g_name);
        g_cls.role = ClassRole::Global;
        m.classes.push(g_cls);
        let main_fid =
            add_simple_func(&mut m, ClassId::new(0), "func_main_0", FuncRole::ModuleInit);

        let links = ModuleLinkTable::build(&m);
        let plan = plan_module_init_entries(&m, &links);
        assert!(!plan.needs_harness());
        let h = plan.append(&mut m);
        assert_eq!(h.func, None);
        assert_eq!(h.entry_funcs, vec![main_fid]);
        assert_eq!(h.component_count, 0);
    }

    #[test]
    fn multi_steady_hook_binary_tree_and_context_prop_isomorphism() {
        let mut m = Module::new();
        let g_desc = m.sym.intern("L_GLOBAL;");
        let g_name = m.sym.intern("_GLOBAL");
        let mut g_cls = ClassData::new(g_desc, g_name);
        g_cls.role = ClassRole::Global;
        m.classes.push(g_cls);

        let init_a = add_simple_func(&mut m, ClassId::new(0), "init_a", FuncRole::ModuleInit);
        let ctor = add_simple_func(&mut m, ClassId::new(0), "AppComp_ctor", FuncRole::Normal);
        let on_init = add_simple_func(&mut m, ClassId::new(0), "onInit", FuncRole::Normal);
        let s0 = add_simple_func(&mut m, ClassId::new(0), "steady0", FuncRole::Normal);
        let s1 = add_simple_func(&mut m, ClassId::new(0), "steady1", FuncRole::Normal);
        let s2 = add_simple_func(&mut m, ClassId::new(0), "steady2", FuncRole::Normal);
        let on_stop = add_simple_func(&mut m, ClassId::new(0), "onStop", FuncRole::Normal);

        let base_funcs = m.functions.len();
        let plan = EntryPlan {
            config: LifecycleHarnessConfig {
                harness_func_name: "__test_harness__",
                cond_global: "__test_cond__",
            },
            init_funcs: vec![init_a],
            shared_preamble: vec![
                SharedPreambleInit::GlobalLoad("__test_input__"),
                SharedPreambleInit::EmptyObject,
            ],
            pre_intern_syms: vec!["ctx"],
            components: vec![LifecycleComponentSpec {
                class_id: ClassId::new(0),
                ctor,
                ctor_args: vec![
                    LifecycleArgSpec::Undefined,
                    LifecycleArgSpec::FreshEmptyObject,
                ],
                context_prop: Some(ContextPropSpec {
                    prop_name: "ctx",
                    global_marker: "__test_ctx__",
                }),
                creation_calls: vec![LifecycleHookCall {
                    func: on_init,
                    args: vec![
                        LifecycleArgSpec::SharedPreamble(0),
                        LifecycleArgSpec::SharedPreamble(1),
                    ],
                }],
                steady_calls: vec![
                    LifecycleHookCall {
                        func: s0,
                        args: vec![LifecycleArgSpec::SharedPreamble(0)],
                    },
                    LifecycleHookCall {
                        func: s1,
                        args: Vec::new(),
                    },
                    LifecycleHookCall {
                        func: s2,
                        args: vec![LifecycleArgSpec::GlobalLoad("__test_evt__")],
                    },
                ],
                teardown_calls: vec![LifecycleHookCall {
                    func: on_stop,
                    args: Vec::new(),
                }],
            }],
            has_classes: true,
        };

        assert!(plan.needs_harness());
        let h = plan.append(&mut m);
        let hfid = h.func.expect("harness synthesized");
        assert_eq!(h.base_funcs, base_funcs);
        assert_eq!(h.component_count, 1);
        assert_eq!(h.entry_funcs, vec![hfid]);
        assert_eq!(
            m.func(hfid).map(|f| f.role),
            Some(FuncRole::SyntheticHarness)
        );

        // Verify dominators build cleanly over the balanced binary dispatch loop.
        let dom = Dominators::normal(&m, hfid);
        let hfd = m.func(hfid).expect("harness func exists");
        assert!(hfd.blocks.len() >= 6);
        assert_eq!(dom.idom(hfd.blocks[0]), None);
        for &b in &hfd.blocks[1..] {
            assert!(dom.idom(b).is_some());
        }
    }
}
