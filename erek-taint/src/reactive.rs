//! Engine-neutral pre-indexed reactive component, wrapper, and cross-component
//! channel taint tables (`ADR-26` §3).
//!
//! [`ReactiveTaintIndex`] is a 100% monomorphic (`0` `dyn Trait`) dense lookup
//! structure consumed by [`crate::problem::TaintProblem`] during IFDS tabulation,
//! sparse intraprocedural jumping, channel-observer indexing, escape-cone
//! pruning, and witness-path replay. External platform models populate it in a
//! cold pre-indexing phase via [`crate::platform::TaintPlatformModel`].

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

pub use erek_analysis::callgraph::ChannelDomain;
use erek_analysis::callgraph::ReactiveModelIndex;
use erek_analysis::dataflow::heap::{AllocSiteSet, FieldKey};
use erek_analysis::dataflow::{FuncBitSet, StaticLexEnvIndex};
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::query::peel_movs;
use erek_ir::{CallKind, ClassId, Const, FuncId, InstId, LexEnvKind, Module, Op, Sym, ValueId};

/// Scoped class property key `(record_class_id, enclosing_define_class_site, prop_sym)`.
pub type ScopedPropKey = (ClassId, Option<InstId>, Sym);

/// `(store_inst, owner_object_val, handle_alloc_sites)` triple recorded when a
/// reactive channel handle is stored onto an object property.
pub type HandlePropStore = (InstId, ValueId, Vec<InstId>);

/// Synthetic symbol tag for context provider/consumer channel aliases (`0xA000_0000..=0xBFFF_FFFF`).
pub const CONTEXT_SYM_TAG: u32 = 0xA000_0000;

/// Top-5-bit mask (`0xF800_0000`, 27-bit payload per domain) partitioning the four
/// [`ChannelDomain`] synthetic symbol bands inside `0xE000_0000..=0xFFFF_FFFB`.
pub const DOMAIN_SYM_MASK: u32 = 0xF800_0000;

/// Synthetic 27-bit symbol tag for [`ChannelDomain::DOMAIN_0`] channels (`0xE000_0000..=0xE7FF_FFFF`).
pub const DOMAIN_0_SYM_TAG: u32 = 0xE000_0000;

/// Synthetic 27-bit symbol tag for [`ChannelDomain::DOMAIN_1`] channels (`0xE800_0000..=0xEFFF_FFFF`).
pub const DOMAIN_1_SYM_TAG: u32 = 0xE800_0000;

/// Synthetic 27-bit symbol tag for [`ChannelDomain::DOMAIN_2`] channels (`0xF000_0000..=0xF7FF_FFFF`).
pub const DOMAIN_2_SYM_TAG: u32 = 0xF000_0000;

/// Synthetic 27-bit symbol tag for [`ChannelDomain::DOMAIN_3`] channels (`0xF800_0000..=0xFFFF_FFFB`,
/// leaving `0xFFFF_FFFC..=0xFFFF_FFFF` reserved for sparse field sentinels).
pub const DOMAIN_3_SYM_TAG: u32 = 0xF800_0000;

/// Wildcard synthetic global symbol for dynamic (non-constant-string) context channel aliases (`0xBFFF_FFFF`).
pub const CONTEXT_ANY_SYM: Sym = Sym::new(CONTEXT_SYM_TAG | 0x1FFF_FFFF);

/// Wildcard synthetic global symbol for dynamic-key [`ChannelDomain::DOMAIN_0`] accesses (`0xE7FF_FFFF`).
pub const DOMAIN_0_ANY_SYM: Sym = Sym::new(0xE7FF_FFFF);

/// Wildcard synthetic global symbol for dynamic-key [`ChannelDomain::DOMAIN_1`] accesses (`0xEFFF_FFFF`).
pub const DOMAIN_1_ANY_SYM: Sym = Sym::new(0xEFFF_FFFF);

/// Wildcard synthetic global symbol for dynamic-key [`ChannelDomain::DOMAIN_2`] accesses (`0xF7FF_FFFF`).
pub const DOMAIN_2_ANY_SYM: Sym = Sym::new(0xF7FF_FFFF);

/// Wildcard synthetic global symbol for dynamic-key [`ChannelDomain::DOMAIN_3`] accesses (`0xFFFF_FFFB`,
/// strictly below `0xFFFF_FFFC` sparse sentinels).
pub const DOMAIN_3_ANY_SYM: Sym = Sym::new(0xFFFF_FFFB);

/// Maximum raw `Sym` value occupied by any storage [`ChannelDomain`] symbol (`0xFFFF_FFFB`).
const MAX_STORAGE_CHANNEL_SYM_RAW: u32 = DOMAIN_3_ANY_SYM.raw();

/// Synthetic `ValueId` tag (`0x7FFF_0000..=0x7FFF_FFFE`) bridging void lazy-iterator
/// `create` `getData` returns to a paired `pop` call when `create` lacks `inst.result`.
pub const LAZY_BRIDGE_VAL_TAG: u32 = 0x7FFF_0000;

/// Map an interned context-channel alias symbol into the collision-free synthetic
/// [`CONTEXT_SYM_TAG`] namespace (`0xA000_0000..=0xBFFF_FFFE`).
#[must_use]
#[inline]
pub const fn context_sym(alias: Sym) -> Sym {
    let raw = alias.raw();
    let payload = if raw > 0x1FFF_FFFE { 0x1FFF_FFFE } else { raw };
    Sym::new(CONTEXT_SYM_TAG | payload)
}

/// Whether `sym` belongs to the synthetic context-channel namespace (`0xA000_0000..=0xBFFF_FFFF`).
#[must_use]
#[inline]
pub const fn is_context_sym(sym: Sym) -> bool {
    (sym.raw() & 0xE000_0000) == CONTEXT_SYM_TAG
}

/// Map an interned storage key symbol into the collision-free 27-bit synthetic namespace
/// for `domain` (`0xE000_0000..=0xE7FF_FFFE`, `0xE800_0000..=0xEFFF_FFFE`,
/// `0xF000_0000..=0xF7FF_FFFE`, or `0xF800_0000..=0xFFFF_FFFA`).
#[must_use]
#[inline]
pub const fn channel_sym(domain: ChannelDomain, key: Sym) -> Sym {
    let raw = key.raw();
    let (tag, max_payload) = match domain {
        ChannelDomain::Domain0 => (DOMAIN_0_SYM_TAG, 0x07FF_FFFE),
        ChannelDomain::Domain1 => (DOMAIN_1_SYM_TAG, 0x07FF_FFFE),
        ChannelDomain::Domain2 => (DOMAIN_2_SYM_TAG, 0x07FF_FFFE),
        ChannelDomain::Domain3 => (DOMAIN_3_SYM_TAG, 0x07FF_FFFA),
    };
    let payload = if raw > max_payload { max_payload } else { raw };
    Sym::new(tag | payload)
}

/// Return the dynamic-key wildcard symbol for `domain`.
#[must_use]
#[inline]
pub const fn channel_any_sym(domain: ChannelDomain) -> Sym {
    match domain {
        ChannelDomain::Domain0 => DOMAIN_0_ANY_SYM,
        ChannelDomain::Domain1 => DOMAIN_1_ANY_SYM,
        ChannelDomain::Domain2 => DOMAIN_2_ANY_SYM,
        ChannelDomain::Domain3 => DOMAIN_3_ANY_SYM,
    }
}

/// Resolve an optional constant key [`Sym`] into `domain`'s synthetic symbol,
/// falling back to [`channel_any_sym`] when dynamic (`None`).
#[must_use]
#[inline]
pub fn channel_sym_or_any(domain: ChannelDomain, key: Option<Sym>) -> Sym {
    key.map_or_else(|| channel_any_sym(domain), |k| channel_sym(domain, k))
}

/// Decode the [`ChannelDomain`] owning `sym` if `sym` lies in `0xE000_0000..=0xFFFF_FFFB`.
#[must_use]
#[inline]
pub const fn channel_domain_of_sym(sym: Sym) -> Option<ChannelDomain> {
    let raw = sym.raw();
    if raw < DOMAIN_0_SYM_TAG || raw > MAX_STORAGE_CHANNEL_SYM_RAW {
        return None;
    }
    match raw & DOMAIN_SYM_MASK {
        DOMAIN_0_SYM_TAG => Some(ChannelDomain::Domain0),
        DOMAIN_1_SYM_TAG => Some(ChannelDomain::Domain1),
        DOMAIN_2_SYM_TAG => Some(ChannelDomain::Domain2),
        DOMAIN_3_SYM_TAG => Some(ChannelDomain::Domain3),
        _ => None,
    }
}

/// Whether `sym` belongs to the given storage `domain` (named or wildcard).
#[must_use]
#[inline]
pub const fn is_domain_sym(domain: ChannelDomain, sym: Sym) -> bool {
    match channel_domain_of_sym(sym) {
        Some(d) => d as u8 == domain as u8,
        None => false,
    }
}

/// Whether `sym` belongs to [`ChannelDomain::DOMAIN_0`] (`0xE000_0000..=0xE7FF_FFFF`).
#[must_use]
#[inline]
pub const fn is_domain_0_sym(sym: Sym) -> bool {
    (sym.raw() & DOMAIN_SYM_MASK) == DOMAIN_0_SYM_TAG
}

/// Whether `sym` belongs to [`ChannelDomain::DOMAIN_1`] (`0xE800_0000..=0xEFFF_FFFF`).
#[must_use]
#[inline]
pub const fn is_domain_1_sym(sym: Sym) -> bool {
    (sym.raw() & DOMAIN_SYM_MASK) == DOMAIN_1_SYM_TAG
}

/// Whether `sym` belongs to [`ChannelDomain::DOMAIN_2`] (`0xF000_0000..=0xF7FF_FFFF`).
#[must_use]
#[inline]
pub const fn is_domain_2_sym(sym: Sym) -> bool {
    (sym.raw() & DOMAIN_SYM_MASK) == DOMAIN_2_SYM_TAG
}

/// Whether `sym` belongs to [`ChannelDomain::DOMAIN_3`] (`0xF800_0000..=0xFFFF_FFFB`).
#[must_use]
#[inline]
pub const fn is_domain_3_sym(sym: Sym) -> bool {
    let raw = sym.raw();
    (raw & DOMAIN_SYM_MASK) == DOMAIN_3_SYM_TAG && raw <= MAX_STORAGE_CHANNEL_SYM_RAW
}

/// Whether `sym` belongs to any storage [`ChannelDomain`] (`0xE000_0000..=0xFFFF_FFFB`).
#[must_use]
#[inline]
pub const fn is_storage_channel_sym(sym: Sym) -> bool {
    let raw = sym.raw();
    raw >= DOMAIN_0_SYM_TAG && raw <= MAX_STORAGE_CHANNEL_SYM_RAW
}

/// Whether synthetic channel global `gsym` matches a read of `want`.
#[must_use]
#[inline]
pub fn matches_channel_sym(want: Sym, gsym: Sym) -> bool {
    if want == CONTEXT_ANY_SYM {
        is_context_sym(gsym)
    } else if is_context_sym(want) {
        gsym == want || gsym == CONTEXT_ANY_SYM
    } else if let Some(dom) = channel_domain_of_sym(want) {
        let any = channel_any_sym(dom);
        if want == any {
            is_domain_sym(dom, gsym)
        } else {
            gsym == want || gsym == any
        }
    } else {
        false
    }
}

/// Metadata for an imperative reactive channel property handle (`get`/`set`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChannelHandleInfo {
    /// Synthetic storage channel symbol (`channel_sym(domain, k)` or `channel_any_sym(domain)`).
    pub channel_sym: Sym,
    /// `true` for two-way handles whose `.set(v)` writes back to `channel_sym`,
    /// `false` for one-way handles.
    pub is_two_way: bool,
}

/// Pre-indexed metadata for a lazy data-source iteration `create` call site.
#[derive(Clone, Debug)]
pub struct LazyIterCreateInfo {
    /// Data-source object operand.
    pub data_source: ValueId,
    /// Resolved `getData(index)` method bodies on `data_source`.
    pub get_data_funcs: Vec<FuncId>,
    /// Item/key generator closures invoked directly at `create` when unpaired with a `pop` call.
    pub unpaired_gen_funcs: Vec<FuncId>,
    /// Candidate heap allocation sites returned by `get_data_funcs` (when unpaired).
    pub get_data_ret_sites: AllocSiteSet,
    /// Optional paired `pop` call instruction in the same function.
    pub paired_pop: Option<InstId>,
    /// Synthetic or SSA bridge value connecting `getData` returns at `create` to `paired_pop`.
    pub bridge_val: Option<ValueId>,
}

/// Pre-indexed metadata for a lazy data-source iteration `pop` call site paired with [`LazyIterCreateInfo`].
#[derive(Clone, Debug)]
pub struct LazyIterPopInfo {
    /// Synthetic or SSA bridge value populated by `create`'s `getData` return flow.
    pub bridge_val: ValueId,
    /// Data-source object operand from the paired `create` call.
    pub data_source: ValueId,
    /// Whether `create` resolved at least one concrete `getData` body.
    pub has_resolved_get_data: bool,
    /// Item/key generator closures invoked at `pop`.
    pub gen_funcs: Vec<FuncId>,
}

/// Pre-indexed metadata for a property-watch registration call (`recv.<watch>(prop_arg, cb)`).
#[derive(Clone, Debug)]
pub struct DeclareWatchInfo {
    /// Component `this` receiver operand.
    pub recv_this: ValueId,
    /// Watched property name operand (forwarded to watch formal `0`).
    pub prop_arg: ValueId,
    /// Resolved watch callback/method bodies.
    pub watch_funcs: Vec<FuncId>,
}

/// Category of a declarative component render closure call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RenderClosureKind {
    /// Component creation closure (`cb(elmtId, isInitialRender)`).
    ObserveComponent,
    /// Conditional branch update closure (`cb()`).
    IfElseBranch,
}

/// Pre-indexed metadata for a declarative render closure call site.
#[derive(Clone, Debug)]
pub struct RenderClosureInfo {
    /// Render closure kind.
    pub kind: RenderClosureKind,
    /// Resolved render callback bodies.
    pub cb_funcs: Vec<FuncId>,
}

/// Pre-indexed metadata for an array iteration update call (`arr` elements passed to `gen_funcs`).
#[derive(Clone, Debug)]
pub struct ForEachUpdateInfo {
    /// Source array operand.
    pub arr: ValueId,
    /// Resolved item/key generator callback bodies.
    pub gen_funcs: Vec<FuncId>,
}

/// Pre-indexed metadata for a component parameter synchronization call (`recv[key] = val`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParamSyncCallInfo {
    /// Component receiver operand.
    pub recv_this: ValueId,
    /// Target property [`FieldKey`] (`Named(sym)` or `AnyDynamic`).
    pub key: FieldKey,
    /// Assigned parameter value operand.
    pub val: ValueId,
}

/// Borrowed inputs for [`prune_pure_wrapper_channel_reads`].
pub struct WrapperReadPruneCtx<'a> {
    /// Active IR module.
    pub module: &'a Module,
    /// Cross-module ES linkage table.
    pub links: &'a ModuleLinkTable,
    /// Enclosing `DefineClass` / `DefineSendableClass` site per `FuncId::index()`.
    pub func_class_sites: &'a [Option<InstId>],
    /// Readable channel properties `(ClassId, Option<DefineClass>, prop) -> [Sym]`.
    pub readable_channel_props: &'a HashMap<ScopedPropKey, Vec<Sym>>,
    /// Wrapper `.get()` call sites (`call_iid -> recv_val`).
    pub wrapper_get_calls: &'a HashMap<InstId, ValueId>,
    /// Wrapper `.set(val)` call sites (`call_iid -> (recv_val, val)`).
    pub wrapper_set_calls: &'a HashMap<InstId, (ValueId, ValueId)>,
    /// Handle `.get()` call sites (`call_iid -> [handle_site]`).
    pub handle_get_calls: &'a HashMap<InstId, Vec<InstId>>,
    /// Handle `.set(val)` call sites (`call_iid -> ([handle_site], val)`).
    pub handle_set_calls: &'a HashMap<InstId, (Vec<InstId>, ValueId)>,
    /// Pure void/primitive bookkeeping call sites.
    pub bookkeeping_noop_calls: &'a HashSet<InstId>,
    /// Context-provider registration call sites (`call_iid -> (context_sym, val)`).
    pub context_provide_calls: &'a HashMap<InstId, (Sym, ValueId)>,
    /// Imperative channel handle allocation sites.
    pub channel_handles: &'a HashMap<InstId, ChannelHandleInfo>,
    /// Channel write call sites.
    pub channel_write_calls: &'a HashMap<InstId, Vec<(Sym, ValueId)>>,
}

#[inline]
fn is_plausible_component_this_recv(module: &Module, recv: ValueId) -> bool {
    let pv = peel_movs(module, recv);
    match module.value(pv).map(|v| v.def) {
        Some(erek_ir::ValueDef::Param(_)) => true,
        Some(erek_ir::ValueDef::Inst(iid)) => matches!(
            module.inst(iid).map(|i| &i.op),
            Some(
                Op::GetLexVar { .. }
                    | Op::Phi { .. }
                    | Op::Call {
                        kind: CallKind::Super
                            | CallKind::SuperForwardAllArgs
                            | CallKind::SuperSpread
                            | CallKind::SuperArrow,
                        ..
                    }
            )
        ),
        _ => false,
    }
}

/// Prune wrapper/handle-allocating calls from `channel_read_calls` (and default-arg
/// `wrapper_init_args`) when their SSA result is used exclusively as a reactive
/// wrapper/handle cell rather than read directly as a raw value.
pub fn prune_pure_wrapper_channel_reads(
    ctx: &WrapperReadPruneCtx<'_>,
    candidates: &[(FuncId, InstId, Option<ValueId>)],
    channel_read_calls: &mut HashMap<InstId, Sym>,
    wrapper_init_args: &mut HashMap<InstId, ValueId>,
) {
    let module = ctx.module;
    let mut start = 0usize;
    while start < candidates.len() {
        let fid = candidates[start].0;
        let mut end = start + 1;
        while end < candidates.len() && candidates[end].0 == fid {
            end += 1;
        }
        let Some(fd) = module.func(fid) else {
            start = end;
            continue;
        };
        let f_cid = ctx.links.func_class(fid).unwrap_or(fd.class_id);
        let cls_site = ctx.func_class_sites.get(fid.index()).copied().flatten();

        let mut mov_outs: HashMap<ValueId, Vec<ValueId>> = HashMap::new();
        let mut uses_of: HashMap<ValueId, Vec<InstId>> = HashMap::new();
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &uiid in &bb.insts {
                let Some(uinst) = module.inst(uiid) else {
                    continue;
                };
                if let Op::Mov { src } = &uinst.op
                    && let Some(dst) = uinst.result
                {
                    mov_outs.entry(*src).or_default().push(dst);
                }
                uinst.op.for_each_operand(|ov| {
                    let list = uses_of.entry(ov).or_default();
                    if list.last() != Some(&uiid) {
                        list.push(uiid);
                    }
                });
            }
        }

        for &(_, cand_iid, res_opt) in &candidates[start..end] {
            let mut pure = true;
            if let Some(v_wrap) = res_opt {
                let v_root = peel_movs(module, v_wrap);
                let mut aliases: Vec<ValueId> = vec![v_wrap];
                let mut q_idx = 0usize;
                while q_idx < aliases.len() {
                    let cur = aliases[q_idx];
                    q_idx += 1;
                    if let Some(outs) = mov_outs.get(&cur) {
                        for &dst in outs {
                            if !aliases.contains(&dst) {
                                aliases.push(dst);
                            }
                        }
                    }
                }

                let is_wrap_val =
                    |v: ValueId| -> bool { aliases.contains(&v) || peel_movs(module, v) == v_root };

                'uses: for &av in &aliases {
                    let Some(use_list) = uses_of.get(&av) else {
                        continue;
                    };
                    for &use_iid in use_list {
                        let Some(uinst) = module.inst(use_iid) else {
                            pure = false;
                            break 'uses;
                        };
                        let ok = match &uinst.op {
                            Op::Mov { src } => aliases.contains(src),
                            Op::StoreProp {
                                object,
                                name,
                                value,
                            }
                            | Op::StoreOwnPropName {
                                object,
                                name,
                                value,
                                ..
                            } => {
                                is_wrap_val(*value)
                                    && !is_wrap_val(*object)
                                    && is_plausible_component_this_recv(module, *object)
                                    && ctx
                                        .readable_channel_props
                                        .contains_key(&(f_cid, cls_site, *name))
                            }
                            Op::Call {
                                callee, this, args, ..
                            } if use_iid != cand_iid => {
                                let no_arg_or_cal =
                                    !is_wrap_val(*callee) && args.iter().all(|&a| !is_wrap_val(a));
                                let modeled_recv = ctx
                                    .wrapper_get_calls
                                    .get(&use_iid)
                                    .is_some_and(|&r| is_wrap_val(r))
                                    || ctx.wrapper_set_calls.get(&use_iid).is_some_and(
                                        |&(r, val_v)| is_wrap_val(r) && !is_wrap_val(val_v),
                                    )
                                    || (ctx.handle_get_calls.contains_key(&use_iid)
                                        && this.is_some_and(is_wrap_val))
                                    || (ctx
                                        .handle_set_calls
                                        .get(&use_iid)
                                        .is_some_and(|&(_, val_v)| !is_wrap_val(val_v))
                                        && this.is_some_and(is_wrap_val));
                                (no_arg_or_cal && modeled_recv)
                                    || ctx.bookkeeping_noop_calls.contains(&use_iid)
                                    || ctx.context_provide_calls.contains_key(&use_iid)
                            }
                            _ => false,
                        };
                        if !ok {
                            pure = false;
                            break 'uses;
                        }
                    }
                }
            }
            if pure {
                channel_read_calls.remove(&cand_iid);
                if ctx.channel_handles.contains_key(&cand_iid)
                    && ctx.channel_write_calls.contains_key(&cand_iid)
                {
                    wrapper_init_args.remove(&cand_iid);
                }
            }
        }
        start = end;
    }
}

/// Compact pre-indexed monomorphic (`0` `dyn Trait`) reactive taint transfer
/// tables consumed by [`crate::problem::TaintProblem`].
#[derive(Clone, Debug, Default)]
pub struct ReactiveTaintIndex {
    /// Bidirectional `prop <-> backing_prop` peers from `ReactiveAccessorBridge`s.
    pub bridged_peers: HashMap<Sym, Vec<Sym>>,
    /// Backing wrapper property symbols (`__prop`) across reactive bridges and wrapper stores.
    pub backing_props: HashSet<Sym>,
    /// Enclosing `DefineClass` / `DefineSendableClass` site per `FuncId::index()`.
    pub func_class_sites: Vec<Option<InstId>>,
    /// Reactive wrapper creation instruction sites.
    pub wrapper_sites: HashSet<InstId>,
    /// Wrapper SSA values (`New` / consume / channel-handle results).
    pub wrapper_val_sites: HashSet<ValueId>,
    /// Wrapper constructor/factory call sites (`iid -> initial/synced arg`).
    pub wrapper_init_args: HashMap<InstId, ValueId>,
    /// Call sites reading a synthetic context or storage channel directly into `result`.
    pub channel_read_calls: HashMap<InstId, Sym>,
    /// Call sites writing an operand into a synthetic channel (`iid -> [(channel_sym, val)]`).
    pub channel_write_calls: HashMap<InstId, Vec<(Sym, ValueId)>>,
    /// Confirmed unshadowed direct channel write calls (`iid -> domain`) eligible for thin-wrapper specialization.
    pub confirmed_channel_writes: HashMap<InstId, ChannelDomain>,
    /// Confirmed unshadowed direct channel read calls (`iid -> domain`) eligible for thin-wrapper specialization.
    pub confirmed_channel_reads: HashMap<InstId, ChannelDomain>,
    /// Confirmed unshadowed direct channel `.has(k)` / `.hasProp(k)` query calls allowed inside thin wrappers.
    pub confirmed_channel_has_calls: HashSet<InstId>,
    /// Post-read field-store load sites that induced a dynamic storage channel write (`(load_iid, sym)`).
    pub post_read_dyn_loads: Vec<(InstId, Sym)>,
    /// Call sites to thin channel forwarding wrappers specialized to constant keys.
    pub specialized_thin_channel_calls: HashSet<InstId>,
    /// Internal `inner_call`s of fully-specialized thin channel wrappers pruned from `*_ANY_SYM` tables.
    pub pruned_thin_channel_inner_calls: HashSet<InstId>,
    /// Whether any context-channel write used a dynamic alias ([`CONTEXT_ANY_SYM`]).
    pub has_dynamic_context_writer: bool,
    /// Whether any [`ChannelDomain::DOMAIN_0`] write used a dynamic key ([`DOMAIN_0_ANY_SYM`]).
    pub has_dynamic_domain_0_writer: bool,
    /// Whether any [`ChannelDomain::DOMAIN_1`] write used a dynamic key ([`DOMAIN_1_ANY_SYM`]).
    pub has_dynamic_domain_1_writer: bool,
    /// Whether any [`ChannelDomain::DOMAIN_2`] write used a dynamic key ([`DOMAIN_2_ANY_SYM`]).
    pub has_dynamic_domain_2_writer: bool,
    /// Whether any [`ChannelDomain::DOMAIN_3`] write used a dynamic key ([`DOMAIN_3_ANY_SYM`]).
    pub has_dynamic_domain_3_writer: bool,
    /// Functions reading a dynamic context channel ([`CONTEXT_ANY_SYM`]).
    pub dynamic_context_reader_funcs: Vec<FuncId>,
    /// Functions reading a dynamic [`ChannelDomain::DOMAIN_0`] key ([`DOMAIN_0_ANY_SYM`]).
    pub dynamic_domain_0_reader_funcs: Vec<FuncId>,
    /// Functions reading a dynamic [`ChannelDomain::DOMAIN_1`] key ([`DOMAIN_1_ANY_SYM`]).
    pub dynamic_domain_1_reader_funcs: Vec<FuncId>,
    /// Functions reading a dynamic [`ChannelDomain::DOMAIN_2`] key ([`DOMAIN_2_ANY_SYM`]).
    pub dynamic_domain_2_reader_funcs: Vec<FuncId>,
    /// Functions reading a dynamic [`ChannelDomain::DOMAIN_3`] key ([`DOMAIN_3_ANY_SYM`]).
    pub dynamic_domain_3_reader_funcs: Vec<FuncId>,
    /// `(consume_call_iid, provider_call_iid, provider_val)` triples for `HeapSiteIndex::store_edges`.
    pub context_provider_links: Vec<(InstId, InstId, ValueId)>,
    /// All `(channel_sym, inst_id, stored_value)` writes for seeding `raw_globals` and post-store heap reads.
    pub channel_value_operands: Vec<(Sym, InstId, ValueId)>,
    /// Per-channel `(inst_id, stored_value)` writes for post-store heap-site matching.
    pub channel_writes_by_sym: HashMap<Sym, Vec<(InstId, ValueId)>>,
    /// `(ClassId, Option<DefineClass InstId>, prop_or_backing) -> synthetic syms` readable at `LoadProp`.
    pub readable_channel_props: HashMap<ScopedPropKey, Vec<Sym>>,
    /// `(ClassId, Option<DefineClass InstId>, prop_or_backing) -> synthetic syms` writable at `StoreProp`/`.set()`.
    pub writable_channel_props: HashMap<ScopedPropKey, Vec<Sym>>,
    /// Wrapper SSA values directly bound to readable synthetic channels (`w.get()`).
    pub readable_wrapper_vals: HashMap<ValueId, Vec<Sym>>,
    /// Wrapper SSA values directly bound to writable synthetic channels (`w.set(v)`).
    pub writable_wrapper_vals: HashMap<ValueId, Vec<Sym>>,
    /// `(synthetic_sym, reader_func)` entries seeded into `GlobalReaderIndex::by_sym`.
    pub channel_global_readers: Vec<(Sym, FuncId)>,
    /// `w.get()` / `w.getUnmonitored()` calls on reactive wrappers (`iid -> wrapper_recv`).
    pub wrapper_get_calls: HashMap<InstId, ValueId>,
    /// `w.set(val)` / `w.reset(val)` calls on reactive wrappers (`iid -> (wrapper_recv, val)`).
    pub wrapper_set_calls: HashMap<InstId, (ValueId, ValueId)>,
    /// Proxy-unwrapping helper calls (`iid -> arg`).
    pub get_raw_object_calls: HashMap<InstId, ValueId>,
    /// Two-way (`SynchedTwoWay`) wrapper creation sites `(child_wrapper_site, init_arg)`.
    pub synched_two_way_inits: Vec<(InstId, ValueId)>,
    /// Fast map `child_wrapper_site -> init_arg` for `.set(v)` reverse sync.
    pub synched_two_way_by_site: HashMap<InstId, ValueId>,
    /// Two-way synced component properties `(ClassId, Option<DefineClass>, prop) -> [(child_w_site, init_arg)]`.
    pub synched_two_way_props: HashMap<ScopedPropKey, Vec<(InstId, ValueId)>>,
    /// Where each wrapper allocation site `w_site` is stored on an owner object:
    /// `w_site -> [(store_iid, owner_obj, prop_or_bridged_peer)]`.
    pub wrapper_owner_props: HashMap<InstId, Vec<(InstId, ValueId, Sym)>>,
    /// Modeled lazy-iterator `create` sites (`create_iid -> info`).
    pub lazy_creates: HashMap<InstId, LazyIterCreateInfo>,
    /// Modeled lazy-iterator `pop` sites (`pop_iid -> info`).
    pub lazy_pops: HashMap<InstId, LazyIterPopInfo>,
    /// Implicit liveness uses (`inst_id -> [value_id]`) for `LocalLiveness`.
    pub lazy_pop_uses: HashMap<InstId, Vec<ValueId>>,
    /// Synthetic [`LAZY_BRIDGE_VAL_TAG`] value -> paired `pop_iid` lifetime end.
    pub synthetic_lazy_bridge_end: HashMap<ValueId, InstId>,
    /// Unshadowed 1-arg component-mount `create(instance)` calls.
    pub view_create_calls: HashSet<InstId>,
    /// Unshadowed immediate transition/animation callback calls (`iid -> [cb_funcs]`).
    pub animate_to_calls: HashMap<InstId, Vec<FuncId>>,
    /// Modeled property-watch registration sites (`iid -> info`).
    pub declare_watch_calls: HashMap<InstId, DeclareWatchInfo>,
    /// Modeled declarative render-closure sites (`iid -> info`).
    pub render_closure_calls: HashMap<InstId, RenderClosureInfo>,
    /// Modeled array iteration update sites (`iid -> info`).
    pub foreach_update_calls: HashMap<InstId, ForEachUpdateInfo>,
    /// Modeled component parameter-sync sites (`iid -> info`).
    pub param_sync_calls: HashMap<InstId, ParamSyncCallInfo>,
    /// Imperative channel handle allocation sites (`iid -> info`).
    pub channel_handles: HashMap<InstId, ChannelHandleInfo>,
    /// `h.get()` calls resolved to channel handle sites (`iid -> [handle_site]`).
    pub handle_get_calls: HashMap<InstId, Vec<InstId>>,
    /// `h.set(val)` calls resolved to `(handle_sites, val)`.
    pub handle_set_calls: HashMap<InstId, (Vec<InstId>, ValueId)>,
    /// `(store_iid, owner_obj, handle_sites)` for `HeapSiteIndex::store_edges`.
    pub handle_prop_stores: Vec<HandlePropStore>,
    /// Unshadowed `new ScopedChannelHandle(...)` constructor calls for [`ChannelDomain::DOMAIN_1`].
    pub domain_1_handle_new_calls: HashSet<InstId>,
    /// Unshadowed `new ScopedChannelHandle(...)` constructor calls for [`ChannelDomain::DOMAIN_3`].
    pub domain_3_handle_new_calls: HashSet<InstId>,
    /// Additional unshadowed scoped channel-handle `new` constructor calls across [`ChannelDomain`]s.
    pub scoped_handle_new_calls: HashSet<InstId>,
    /// Unshadowed storage-handle constructor calls taking an initial property-bag object
    /// (`iid -> (domain, initObj)`).
    pub handle_new_inits: HashMap<InstId, (ChannelDomain, ValueId)>,
    /// Modeled direct external-SDK `super(...)` constructor calls (`iid -> own_this`).
    pub sdk_super_ctor_calls: HashMap<InstId, Option<ValueId>>,
    /// Pure void/primitive component, SDK `super`, wrapper, and channel bookkeeping calls.
    pub bookkeeping_noop_calls: HashSet<InstId>,
    /// Packed `InstId::index() -> bool` bitset of all modeled reactive call sites.
    pub(crate) modeled_call_bits: FuncBitSet,
    /// Packed `InstId::index() -> bool` bitset of reactive call sites with CTR transfers.
    pub(crate) ctr_call_bits: FuncBitSet,
}

impl ReactiveTaintIndex {
    /// Initialize `func_class_sites`, `bridged_peers`, and `backing_props` from
    /// `module`'s `DefineClass` / `DefineSendableClass` instructions and
    /// `reactive_model`'s [`erek_analysis::callgraph::ReactiveAccessorBridge`]s.
    #[must_use]
    pub fn from_reactive_model_bridges(
        module: &Module,
        reactive_model: &ReactiveModelIndex,
    ) -> Self {
        let mut idx = Self::default();
        idx.init_class_bridges(module, reactive_model);
        idx
    }

    /// Populate `func_class_sites`, `bridged_peers`, and `backing_props` in-place
    /// from `module` and `reactive_model` (iterative worklist, zero recursion).
    pub fn init_class_bridges(&mut self, module: &Module, reactive_model: &ReactiveModelIndex) {
        let mut bridged_map: BTreeMap<Sym, BTreeSet<Sym>> = BTreeMap::new();
        let mut backing_props: HashSet<Sym> = HashSet::new();
        let mut func_class_sites: Vec<Option<InstId>> = vec![None; module.functions.len()];
        let mut closure_work: VecDeque<FuncId> = VecDeque::new();

        for (raw_idx, inst) in module.insts.iter().enumerate() {
            if let Op::DefineClass(cls) | Op::DefineSendableClass(cls) = &inst.op {
                let def_iid = InstId::new(raw_idx as u32);
                if cls.ctor.index() < func_class_sites.len() {
                    func_class_sites[cls.ctor.index()] = Some(def_iid);
                    closure_work.push_back(cls.ctor);
                }
                let mut member_cids = vec![cls.members];
                let mut seen_cids: Vec<erek_ir::ConstId> = Vec::new();
                while let Some(mcid) = member_cids.pop() {
                    if seen_cids.contains(&mcid) || seen_cids.len() >= 16 {
                        continue;
                    }
                    seen_cids.push(mcid);
                    match module.consts.get(mcid) {
                        Some(Const::LiteralBufferRef(inner)) => member_cids.push(*inner),
                        Some(Const::ArrayLiteral(items)) => {
                            let mut idx = 0usize;
                            while idx + 1 < items.len() {
                                if let (
                                    Some(Const::String(_)),
                                    Some(Const::MethodRef { func: mfid, .. }),
                                ) = (
                                    module.consts.get(items[idx]),
                                    module.consts.get(items[idx + 1]),
                                ) {
                                    if mfid.index() < func_class_sites.len() {
                                        func_class_sites[mfid.index()] = Some(def_iid);
                                        closure_work.push_back(*mfid);
                                    }
                                    idx += 2;
                                } else {
                                    idx += 1;
                                }
                            }
                        }
                        _ => {}
                    }
                }
                if let Some(csite) = reactive_model.class_site_of_ctor(cls.ctor) {
                    for bridge in reactive_model.bridges_of_class(csite) {
                        if bridge.getter.index() < func_class_sites.len() {
                            func_class_sites[bridge.getter.index()] = Some(csite);
                            closure_work.push_back(bridge.getter);
                        }
                        if let Some(sfid) = bridge.setter
                            && sfid.index() < func_class_sites.len()
                        {
                            func_class_sites[sfid.index()] = Some(csite);
                            closure_work.push_back(sfid);
                        }
                        if bridge.prop != bridge.backing_prop {
                            bridged_map
                                .entry(bridge.prop)
                                .or_default()
                                .insert(bridge.backing_prop);
                            bridged_map
                                .entry(bridge.backing_prop)
                                .or_default()
                                .insert(bridge.prop);
                        }
                        backing_props.insert(bridge.backing_prop);
                    }
                }
            }
        }
        while let Some(enc_fid) = closure_work.pop_front() {
            let Some(csite) = func_class_sites.get(enc_fid.index()).copied().flatten() else {
                continue;
            };
            let Some(fd) = module.func(enc_fid) else {
                continue;
            };
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    if let Some(Op::DefineFunc { body, .. }) = module.inst(iid).map(|i| &i.op)
                        && body.index() < func_class_sites.len()
                        && func_class_sites[body.index()].is_none()
                    {
                        func_class_sites[body.index()] = Some(csite);
                        closure_work.push_back(*body);
                    }
                }
            }
        }

        self.bridged_peers = bridged_map
            .into_iter()
            .map(|(k, set)| (k, set.into_iter().collect()))
            .collect();
        self.backing_props.extend(backing_props);
        self.func_class_sites = func_class_sites;
    }

    /// Propagate reactive `channel_handles` `InstId`s across `Mov`, `Phi`, `LexVar`,
    /// `ModuleVar`, and class properties so `.get()` / `.set(nv)` resolve cleanly.
    #[must_use]
    pub fn propagate_channel_handle_vals(
        &self,
        module: &Module,
        links: &ModuleLinkTable,
        static_lex_env: &StaticLexEnvIndex,
    ) -> (HashMap<ValueId, Vec<InstId>>, Vec<HandlePropStore>) {
        let mut val_handles: HashMap<ValueId, Vec<InstId>> = HashMap::new();
        if self.channel_handles.is_empty() {
            return (val_handles, Vec::new());
        }
        let mut sorted_hs: Vec<InstId> = self.channel_handles.keys().copied().collect();
        sorted_hs.sort_unstable();
        for hs in sorted_hs {
            if let Some(res) = module.inst(hs).and_then(|i| i.result) {
                val_handles.entry(res).or_default().push(hs);
            }
        }

        let push_uniq = |dst: &mut Vec<InstId>, s: InstId| -> bool {
            if dst.contains(&s) || dst.len() >= 16 {
                false
            } else {
                dst.push(s);
                true
            }
        };

        let mut lex_handles: HashMap<(u32, u16), Vec<InstId>> = HashMap::new();
        let mut mod_handles: HashMap<(ClassId, u32), Vec<InstId>> = HashMap::new();
        let mut prop_handles: HashMap<ScopedPropKey, Vec<InstId>> = HashMap::new();

        for _ in 0..4 {
            let mut changed = false;
            for (fi, fd) in module.functions.iter().enumerate() {
                if fd.blocks.is_empty() {
                    continue;
                }
                let fid = FuncId::new(fi as u32);
                let f_cid = links.func_class(fid).unwrap_or(fd.class_id);
                let cls_site = self.func_class_sites.get(fi).copied().flatten();
                for &b in &fd.blocks {
                    let Some(bb) = module.block(b) else { continue };
                    for &iid in &bb.insts {
                        let Some(inst) = module.inst(iid) else {
                            continue;
                        };
                        match &inst.op {
                            Op::Mov { src } => {
                                if let Some(r) = inst.result
                                    && let Some(hs) = val_handles.get(src).cloned()
                                {
                                    let dst = val_handles.entry(r).or_default();
                                    for s in hs {
                                        changed |= push_uniq(dst, s);
                                    }
                                }
                            }
                            Op::Phi { entries } => {
                                if let Some(r) = inst.result {
                                    let mut acc = Vec::new();
                                    for (_, inc) in entries {
                                        if let Some(hs) = val_handles.get(inc) {
                                            for &s in hs {
                                                let _ = push_uniq(&mut acc, s);
                                            }
                                        }
                                    }
                                    if !acc.is_empty() {
                                        let dst = val_handles.entry(r).or_default();
                                        for s in acc {
                                            changed |= push_uniq(dst, s);
                                        }
                                    }
                                }
                            }
                            Op::PutLexVar {
                                slot, value, kind, ..
                            } if *kind != LexEnvKind::Patch => {
                                let pv = peel_movs(module, *value);
                                if let Some(hs) = val_handles
                                    .get(value)
                                    .or_else(|| val_handles.get(&pv))
                                    .cloned()
                                {
                                    for &eid in static_lex_env.env_ids_at(iid) {
                                        let dst = lex_handles.entry((eid, *slot)).or_default();
                                        for s in &hs {
                                            changed |= push_uniq(dst, *s);
                                        }
                                    }
                                }
                            }
                            Op::GetLexVar { slot, kind, .. } if *kind != LexEnvKind::Patch => {
                                if let Some(r) = inst.result {
                                    for &eid in static_lex_env.env_ids_at(iid) {
                                        if let Some(hs) = lex_handles.get(&(eid, *slot)).cloned() {
                                            let dst = val_handles.entry(r).or_default();
                                            for s in hs {
                                                changed |= push_uniq(dst, s);
                                            }
                                        }
                                    }
                                }
                            }
                            Op::StoreModuleVar { index, value } => {
                                let pv = peel_movs(module, *value);
                                if let Some(hs) = val_handles
                                    .get(value)
                                    .or_else(|| val_handles.get(&pv))
                                    .cloned()
                                {
                                    let dst = mod_handles.entry((f_cid, *index)).or_default();
                                    for s in hs {
                                        changed |= push_uniq(dst, s);
                                    }
                                }
                            }
                            Op::LoadModuleVar { index, kind } => {
                                if let Some(r) = inst.result {
                                    if kind.is_local() {
                                        if let Some(hs) = mod_handles.get(&(f_cid, *index)).cloned()
                                        {
                                            let dst = val_handles.entry(r).or_default();
                                            for s in hs {
                                                changed |= push_uniq(dst, s);
                                            }
                                        }
                                    } else if let Some(ext) = links.external_load(f_cid, *index) {
                                        for sr in &ext.slots {
                                            if let Some(hs) =
                                                mod_handles.get(&(sr.class_id, sr.slot)).cloned()
                                            {
                                                let dst = val_handles.entry(r).or_default();
                                                for s in hs {
                                                    changed |= push_uniq(dst, s);
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            Op::StoreProp {
                                object,
                                name,
                                value,
                            }
                            | Op::StoreOwnPropName {
                                object,
                                name,
                                value,
                                ..
                            } => {
                                let pv = peel_movs(module, *value);
                                if let Some(hs) = val_handles
                                    .get(value)
                                    .or_else(|| val_handles.get(&pv))
                                    .cloned()
                                {
                                    let _ = object;
                                    let dst =
                                        prop_handles.entry((f_cid, cls_site, *name)).or_default();
                                    for &s in &hs {
                                        changed |= push_uniq(dst, s);
                                    }
                                    if let Some(peers) = self.bridged_peers.get(name) {
                                        for &peer in peers {
                                            let pdst = prop_handles
                                                .entry((f_cid, cls_site, peer))
                                                .or_default();
                                            for &s in &hs {
                                                changed |= push_uniq(pdst, s);
                                            }
                                        }
                                    }
                                }
                            }
                            Op::LoadProp { name, .. } => {
                                if let Some(r) = inst.result
                                    && let Some(hs) =
                                        prop_handles.get(&(f_cid, cls_site, *name)).cloned()
                                {
                                    let dst = val_handles.entry(r).or_default();
                                    for s in hs {
                                        changed |= push_uniq(dst, s);
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }

        let mut handle_prop_stores: Vec<HandlePropStore> = Vec::new();
        for fd in &module.functions {
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    if let Some(
                        Op::StoreProp { object, value, .. }
                        | Op::StoreOwnPropName { object, value, .. },
                    ) = module.inst(iid).map(|i| &i.op)
                    {
                        let pv = peel_movs(module, *value);
                        if let Some(hs) = val_handles.get(value).or_else(|| val_handles.get(&pv)) {
                            handle_prop_stores.push((iid, *object, hs.clone()));
                        }
                    }
                }
            }
        }

        (val_handles, handle_prop_stores)
    }

    /// Recompute derived lookup maps (`channel_writes_by_sym`, `dynamic_*_reader_funcs`,
    /// `has_dynamic_*_writer`, and `synched_two_way_by_site`) from primary channel tables
    /// in canonical `N20` order.
    pub fn rebuild_derived_channel_tables(&mut self) {
        self.post_read_dyn_loads.sort_unstable();
        self.post_read_dyn_loads.dedup();
        self.channel_value_operands
            .sort_by_key(|&(s, i, v)| (s, i, v));
        self.channel_value_operands.dedup();

        self.channel_writes_by_sym.clear();
        for &(sym, iid, val) in &self.channel_value_operands {
            self.channel_writes_by_sym
                .entry(sym)
                .or_default()
                .push((iid, val));
        }

        for &(w_site, init_v) in &self.synched_two_way_inits {
            self.synched_two_way_by_site.entry(w_site).or_insert(init_v);
        }

        self.channel_global_readers.sort_unstable();
        self.channel_global_readers.dedup();

        self.dynamic_context_reader_funcs = self
            .channel_global_readers
            .iter()
            .filter_map(|&(sym, fid)| (sym == CONTEXT_ANY_SYM).then_some(fid))
            .collect();
        self.dynamic_domain_0_reader_funcs = self
            .channel_global_readers
            .iter()
            .filter_map(|&(sym, fid)| (sym == DOMAIN_0_ANY_SYM).then_some(fid))
            .collect();
        self.dynamic_domain_1_reader_funcs = self
            .channel_global_readers
            .iter()
            .filter_map(|&(sym, fid)| (sym == DOMAIN_1_ANY_SYM).then_some(fid))
            .collect();
        self.dynamic_domain_2_reader_funcs = self
            .channel_global_readers
            .iter()
            .filter_map(|&(sym, fid)| (sym == DOMAIN_2_ANY_SYM).then_some(fid))
            .collect();
        self.dynamic_domain_3_reader_funcs = self
            .channel_global_readers
            .iter()
            .filter_map(|&(sym, fid)| (sym == DOMAIN_3_ANY_SYM).then_some(fid))
            .collect();

        let mut dyn_ctx = self.has_dynamic_context_writer;
        let mut dyn_dom = [false; ChannelDomain::COUNT];
        for &(dom, _) in self.handle_new_inits.values() {
            dyn_dom[dom.idx()] = true;
        }
        for &(csym, _, _) in &self.channel_value_operands {
            if csym == CONTEXT_ANY_SYM {
                dyn_ctx = true;
            } else if let Some(dom) = channel_domain_of_sym(csym)
                && csym == channel_any_sym(dom)
            {
                dyn_dom[dom.idx()] = true;
            }
        }
        for &(_, csym) in &self.post_read_dyn_loads {
            if csym == CONTEXT_ANY_SYM {
                dyn_ctx = true;
            } else if let Some(dom) = channel_domain_of_sym(csym)
                && csym == channel_any_sym(dom)
            {
                dyn_dom[dom.idx()] = true;
            }
        }
        self.has_dynamic_context_writer = dyn_ctx;
        self.has_dynamic_domain_0_writer = dyn_dom[ChannelDomain::Domain0.idx()];
        self.has_dynamic_domain_1_writer = dyn_dom[ChannelDomain::Domain1.idx()];
        self.has_dynamic_domain_2_writer = dyn_dom[ChannelDomain::Domain2.idx()];
        self.has_dynamic_domain_3_writer = dyn_dom[ChannelDomain::Domain3.idx()];
    }

    /// Prune modeled storage/channel/bookkeeping entries whose call site resolved
    /// to an internal user function body (`has_body_callee(iid) == true`).
    pub fn prune_body_resolved_calls(
        &mut self,
        reactive_model: Option<&ReactiveModelIndex>,
        has_body_callee: impl Fn(InstId) -> bool,
    ) {
        let mut to_drop: Vec<InstId> = Vec::new();
        for &iid in self
            .domain_1_handle_new_calls
            .iter()
            .chain(self.domain_3_handle_new_calls.iter())
            .chain(self.scoped_handle_new_calls.iter())
            .chain(self.handle_new_inits.keys())
            .chain(self.handle_get_calls.keys())
            .chain(self.handle_set_calls.keys())
        {
            if has_body_callee(iid) {
                to_drop.push(iid);
            }
        }
        for &iid in self.channel_read_calls.keys() {
            if reactive_model.is_none_or(|rm| rm.wrapper_kind(iid).is_none())
                && has_body_callee(iid)
            {
                to_drop.push(iid);
            }
        }
        for &iid in self.channel_write_calls.keys() {
            if reactive_model.is_none_or(|rm| rm.wrapper_kind(iid).is_none())
                && has_body_callee(iid)
            {
                to_drop.push(iid);
            }
        }
        if !to_drop.is_empty() {
            let drop_set: HashSet<InstId> = to_drop.iter().copied().collect();
            for iid in to_drop {
                self.domain_1_handle_new_calls.remove(&iid);
                self.domain_3_handle_new_calls.remove(&iid);
                self.scoped_handle_new_calls.remove(&iid);
                self.handle_new_inits.remove(&iid);
                if self.handle_get_calls.remove(&iid).is_some() {
                    self.wrapper_get_calls.remove(&iid);
                }
                if self.handle_set_calls.remove(&iid).is_some() {
                    self.wrapper_set_calls.remove(&iid);
                }
                self.channel_handles.remove(&iid);
                self.channel_read_calls.remove(&iid);
                self.channel_write_calls.remove(&iid);
                self.confirmed_channel_writes.remove(&iid);
                self.confirmed_channel_reads.remove(&iid);
                self.wrapper_init_args.remove(&iid);
            }
            self.channel_value_operands
                .retain(|&(_, iid, _)| !drop_set.contains(&iid));
            self.post_read_dyn_loads
                .retain(|&(iid, _)| !drop_set.contains(&iid));
        }
        self.bookkeeping_noop_calls
            .retain(|&iid| !has_body_callee(iid));
    }

    pub(crate) fn shrink_for_path_replay(&mut self) {
        self.backing_props = HashSet::new();
        self.wrapper_sites = HashSet::new();
        self.confirmed_channel_writes = HashMap::new();
        self.confirmed_channel_reads = HashMap::new();
        self.confirmed_channel_has_calls = HashSet::new();
        self.post_read_dyn_loads = Vec::new();
        self.pruned_thin_channel_inner_calls = HashSet::new();
        self.dynamic_context_reader_funcs = Vec::new();
        self.dynamic_domain_0_reader_funcs = Vec::new();
        self.dynamic_domain_1_reader_funcs = Vec::new();
        self.dynamic_domain_2_reader_funcs = Vec::new();
        self.dynamic_domain_3_reader_funcs = Vec::new();
        self.context_provider_links = Vec::new();
        self.channel_value_operands = Vec::new();
        self.channel_global_readers = Vec::new();
        self.synched_two_way_inits = Vec::new();
        self.handle_prop_stores = Vec::new();
        self.domain_1_handle_new_calls = HashSet::new();
        self.domain_3_handle_new_calls = HashSet::new();
        self.scoped_handle_new_calls = HashSet::new();
        self.lazy_pop_uses = HashMap::new();
        self.synthetic_lazy_bridge_end = HashMap::new();
    }

    /// Look up the enclosing `DefineClass` / `DefineSendableClass` site of `fid`.
    #[must_use]
    #[inline]
    pub fn func_class_site(&self, fid: FuncId) -> Option<InstId> {
        self.func_class_sites.get(fid.index()).copied().flatten()
    }

    #[inline]
    pub(crate) fn dynamic_context_reader_funcs(&self) -> &[FuncId] {
        &self.dynamic_context_reader_funcs
    }

    /// Whether `domain` has at least one dynamic-key channel write.
    #[must_use]
    #[inline]
    pub const fn has_dynamic_writer(&self, domain: ChannelDomain) -> bool {
        match domain {
            ChannelDomain::Domain0 => self.has_dynamic_domain_0_writer,
            ChannelDomain::Domain1 => self.has_dynamic_domain_1_writer,
            ChannelDomain::Domain2 => self.has_dynamic_domain_2_writer,
            ChannelDomain::Domain3 => self.has_dynamic_domain_3_writer,
        }
    }

    /// Record that `domain` has a dynamic-key channel write.
    #[inline]
    pub fn set_dynamic_writer(&mut self, domain: ChannelDomain) {
        match domain {
            ChannelDomain::Domain0 => self.has_dynamic_domain_0_writer = true,
            ChannelDomain::Domain1 => self.has_dynamic_domain_1_writer = true,
            ChannelDomain::Domain2 => self.has_dynamic_domain_2_writer = true,
            ChannelDomain::Domain3 => self.has_dynamic_domain_3_writer = true,
        }
    }

    /// Borrow the slice of functions reading a dynamic key on `domain`.
    #[must_use]
    #[inline]
    pub fn dynamic_reader_funcs(&self, domain: ChannelDomain) -> &[FuncId] {
        match domain {
            ChannelDomain::Domain0 => &self.dynamic_domain_0_reader_funcs,
            ChannelDomain::Domain1 => &self.dynamic_domain_1_reader_funcs,
            ChannelDomain::Domain2 => &self.dynamic_domain_2_reader_funcs,
            ChannelDomain::Domain3 => &self.dynamic_domain_3_reader_funcs,
        }
    }

    /// Mutably borrow the vector of functions reading a dynamic key on `domain`.
    #[inline]
    pub fn dynamic_reader_funcs_mut(&mut self, domain: ChannelDomain) -> &mut Vec<FuncId> {
        match domain {
            ChannelDomain::Domain0 => &mut self.dynamic_domain_0_reader_funcs,
            ChannelDomain::Domain1 => &mut self.dynamic_domain_1_reader_funcs,
            ChannelDomain::Domain2 => &mut self.dynamic_domain_2_reader_funcs,
            ChannelDomain::Domain3 => &mut self.dynamic_domain_3_reader_funcs,
        }
    }

    /// Append `fid` as a dynamic-key reader on `domain`.
    #[inline]
    pub fn push_dynamic_reader(&mut self, domain: ChannelDomain, fid: FuncId) {
        self.dynamic_reader_funcs_mut(domain).push(fid);
    }

    /// Record an unshadowed `new ScopedChannelHandle(...)` constructor call on `domain`.
    #[inline]
    pub fn insert_scoped_handle_new(&mut self, domain: ChannelDomain, iid: InstId) {
        match domain {
            ChannelDomain::Domain1 => {
                self.domain_1_handle_new_calls.insert(iid);
            }
            ChannelDomain::Domain3 => {
                self.domain_3_handle_new_calls.insert(iid);
            }
            ChannelDomain::Domain0 | ChannelDomain::Domain2 => {
                self.scoped_handle_new_calls.insert(iid);
            }
        }
    }

    /// Whether `call` is an unshadowed scoped channel-handle `new` constructor call.
    #[must_use]
    #[inline]
    pub fn is_scoped_handle_new_call(&self, call: InstId) -> bool {
        self.domain_1_handle_new_calls.contains(&call)
            || self.domain_3_handle_new_calls.contains(&call)
            || self.scoped_handle_new_calls.contains(&call)
    }

    /// Borrow all reactive accessor peer symbols bridged to `prop`.
    #[must_use]
    #[inline]
    pub fn bridged_peers_of(&self, prop: Sym) -> &[Sym] {
        self.bridged_peers.get(&prop).map_or(&[], Vec::as_slice)
    }

    #[inline]
    pub(crate) fn wrapper_init_arg(&self, call: InstId) -> Option<ValueId> {
        self.wrapper_init_args.get(&call).copied()
    }

    #[inline]
    pub(crate) fn wrapper_set_call(&self, call: InstId) -> Option<(ValueId, ValueId)> {
        self.wrapper_set_calls.get(&call).copied()
    }

    #[inline]
    pub(crate) fn context_provider_links(&self) -> &[(InstId, InstId, ValueId)] {
        &self.context_provider_links
    }

    #[inline]
    pub(crate) fn synched_two_way_inits(&self) -> &[(InstId, ValueId)] {
        &self.synched_two_way_inits
    }

    #[inline]
    pub(crate) fn channel_value_operands(&self) -> &[(Sym, InstId, ValueId)] {
        &self.channel_value_operands
    }

    #[inline]
    pub(crate) fn channel_global_readers(&self) -> &[(Sym, FuncId)] {
        &self.channel_global_readers
    }

    #[inline]
    pub(crate) fn is_wrapper_val(&self, module: &Module, value: ValueId) -> bool {
        self.wrapper_val_sites.contains(&peel_movs(module, value))
    }

    #[inline]
    pub(crate) fn writable_channel_props_of(&self, fid: FuncId, cid: ClassId, prop: Sym) -> &[Sym] {
        self.writable_channel_props
            .get(&(cid, self.func_class_site(fid), prop))
            .map_or(&[], Vec::as_slice)
    }

    #[inline]
    pub(crate) fn synched_two_way_props_of(
        &self,
        fid: FuncId,
        cid: ClassId,
        prop: Sym,
    ) -> &[(InstId, ValueId)] {
        self.synched_two_way_props
            .get(&(cid, self.func_class_site(fid), prop))
            .map_or(&[], Vec::as_slice)
    }

    #[inline]
    pub(crate) fn channel_write_calls_at(&self, call: InstId) -> &[(Sym, ValueId)] {
        self.channel_write_calls
            .get(&call)
            .map_or(&[], Vec::as_slice)
    }

    #[inline]
    pub(crate) fn writable_wrapper_vals_of(&self, recv_w: ValueId) -> &[Sym] {
        self.writable_wrapper_vals
            .get(&recv_w)
            .map_or(&[], Vec::as_slice)
    }

    #[inline]
    pub(crate) fn synched_two_way_init_of(&self, w_site: InstId) -> Option<ValueId> {
        self.synched_two_way_by_site.get(&w_site).copied()
    }

    #[inline]
    pub(crate) fn wrapper_owner_props_of(
        &self,
        w_site: InstId,
    ) -> Option<&[(InstId, ValueId, Sym)]> {
        self.wrapper_owner_props.get(&w_site).map(Vec::as_slice)
    }

    #[inline]
    pub(crate) fn lazy_create_at(&self, call: InstId) -> Option<&LazyIterCreateInfo> {
        self.lazy_creates.get(&call)
    }

    #[inline]
    pub(crate) fn lazy_pop_at(&self, call: InstId) -> Option<&LazyIterPopInfo> {
        self.lazy_pops.get(&call)
    }

    #[inline]
    pub(crate) fn is_animate_to_call(&self, call: InstId) -> bool {
        self.animate_to_calls.contains_key(&call)
    }

    #[inline]
    pub(crate) fn animate_to_callbacks(&self, call: InstId) -> Option<&[FuncId]> {
        self.animate_to_calls.get(&call).map(Vec::as_slice)
    }

    #[inline]
    pub(crate) fn is_view_create_call(&self, call: InstId) -> bool {
        self.view_create_calls.contains(&call)
    }

    #[inline]
    pub(crate) fn lazy_pop_uses(&self) -> &HashMap<InstId, Vec<ValueId>> {
        &self.lazy_pop_uses
    }

    #[inline]
    pub(crate) fn synthetic_bridge_pop(&self, v: ValueId) -> Option<InstId> {
        self.synthetic_lazy_bridge_end.get(&v).copied()
    }

    #[inline]
    pub(crate) fn handle_get_sites_at(&self, call: InstId) -> Option<&[InstId]> {
        self.handle_get_calls.get(&call).map(Vec::as_slice)
    }

    #[inline]
    pub(crate) fn handle_set_call(&self, call: InstId) -> Option<(&[InstId], ValueId)> {
        self.handle_set_calls
            .get(&call)
            .map(|(hs, v)| (hs.as_slice(), *v))
    }

    #[inline]
    pub(crate) fn channel_handle_info(&self, hs: InstId) -> Option<ChannelHandleInfo> {
        self.channel_handles.get(&hs).copied()
    }

    #[inline]
    pub(crate) fn is_channel_handle_site(&self, iid: InstId) -> bool {
        self.channel_handles.contains_key(&iid)
    }

    #[inline]
    pub(crate) fn handle_prop_stores(&self) -> &[HandlePropStore] {
        &self.handle_prop_stores
    }

    #[inline]
    pub(crate) fn handle_new_init_at(&self, call: InstId) -> Option<(ChannelDomain, ValueId)> {
        self.handle_new_inits.get(&call).copied()
    }

    #[inline]
    pub(crate) fn sdk_super_ctor_this(&self, call: InstId) -> Option<ValueId> {
        self.sdk_super_ctor_calls.get(&call).copied().flatten()
    }

    #[inline]
    pub(crate) fn channel_read_sym_at(&self, call: InstId) -> Option<Sym> {
        self.channel_read_calls
            .get(&call)
            .copied()
            .filter(|_| !self.channel_handles.contains_key(&call))
    }

    #[inline]
    pub(crate) fn has_custom_call_flow(&self, call: InstId) -> bool {
        self.lazy_creates.contains_key(&call)
            || self.lazy_pops.contains_key(&call)
            || self.animate_to_calls.contains_key(&call)
            || self.declare_watch_calls.contains_key(&call)
            || self.render_closure_calls.contains_key(&call)
            || self.foreach_update_calls.contains_key(&call)
    }

    #[inline]
    pub(crate) fn suppresses_native_identity(&self, call: InstId) -> bool {
        self.is_modeled_reactive_call(call)
            || self.bookkeeping_noop_calls.contains(&call)
            || self.pruned_thin_channel_inner_calls.contains(&call)
    }

    #[inline]
    pub(crate) fn is_non_storing_view_call(&self, call: InstId) -> bool {
        self.has_custom_call_flow(call)
            || self.view_create_calls.contains(&call)
            || self.bookkeeping_noop_calls.contains(&call)
    }

    #[inline]
    pub(crate) fn is_non_escaping_view_call(&self, call: InstId) -> bool {
        self.is_non_storing_view_call(call) || self.param_sync_calls.contains_key(&call)
    }

    #[inline]
    pub(crate) fn is_non_host_escaping_call(&self, call: InstId) -> bool {
        self.is_non_escaping_view_call(call)
            || self.is_modeled_reactive_call(call)
            || self.is_scoped_handle_new_call(call)
            || self.pruned_thin_channel_inner_calls.contains(&call)
    }

    #[inline]
    pub(crate) fn declare_watch_at(&self, call: InstId) -> Option<&DeclareWatchInfo> {
        self.declare_watch_calls.get(&call)
    }

    #[inline]
    pub(crate) fn render_closure_at(&self, call: InstId) -> Option<&RenderClosureInfo> {
        self.render_closure_calls.get(&call)
    }

    #[inline]
    pub(crate) fn foreach_update_at(&self, call: InstId) -> Option<&ForEachUpdateInfo> {
        self.foreach_update_calls.get(&call)
    }

    #[inline]
    pub(crate) fn param_sync_call(&self, call: InstId) -> Option<ParamSyncCallInfo> {
        self.param_sync_calls.get(&call).copied()
    }

    #[inline]
    pub(crate) fn is_bookkeeping_noop_call(&self, call: InstId) -> bool {
        self.bookkeeping_noop_calls.contains(&call)
    }

    pub(crate) fn record_prop_touch_at_call(
        &self,
        iid: InstId,
        fid: FuncId,
        by_prop: &mut HashMap<Sym, Vec<FuncId>>,
        writers_by_prop: &mut HashMap<Sym, Vec<FuncId>>,
        has_dyn: &mut bool,
    ) {
        if let Some(ps) = self.param_sync_calls.get(&iid) {
            match ps.key {
                FieldKey::Named(sym) => {
                    let b = by_prop.entry(sym).or_default();
                    if b.last() != Some(&fid) {
                        b.push(fid);
                    }
                    let w = writers_by_prop.entry(sym).or_default();
                    if w.last() != Some(&fid) {
                        w.push(fid);
                    }
                }
                FieldKey::AnyDynamic | FieldKey::AnyIndex => {
                    *has_dyn = true;
                }
            }
        }
    }

    pub(crate) fn readers_of_channel(&self, csym: Sym) -> Vec<FuncId> {
        let mut out: BTreeSet<FuncId> = BTreeSet::new();
        if let Some(dom) = channel_domain_of_sym(csym) {
            let any = channel_any_sym(dom);
            if csym == any {
                for &(sym, fid) in &self.channel_global_readers {
                    if is_domain_sym(dom, sym) {
                        out.insert(fid);
                    }
                }
            } else {
                for &(sym, fid) in &self.channel_global_readers {
                    if sym == csym {
                        out.insert(fid);
                    }
                }
            }
            for &fid in self.dynamic_reader_funcs(dom) {
                out.insert(fid);
            }
        } else if csym == CONTEXT_ANY_SYM {
            for &(sym, fid) in &self.channel_global_readers {
                if is_context_sym(sym) {
                    out.insert(fid);
                }
            }
            for &fid in &self.dynamic_context_reader_funcs {
                out.insert(fid);
            }
        } else if is_context_sym(csym) {
            for &(sym, fid) in &self.channel_global_readers {
                if sym == csym {
                    out.insert(fid);
                }
            }
            for &fid in &self.dynamic_context_reader_funcs {
                out.insert(fid);
            }
        }
        out.into_iter().collect()
    }

    pub(crate) fn replay_operand_pairs(&self) -> Vec<(InstId, ValueId)> {
        let mut out: Vec<(InstId, ValueId)> = Vec::new();
        for &(_, iid, val) in &self.channel_value_operands {
            out.push((iid, val));
        }
        for (&iid, list) in &self.channel_write_calls {
            for &(_, val) in list {
                out.push((iid, val));
            }
        }
        for (&iid, &val) in &self.wrapper_init_args {
            out.push((iid, val));
        }
        for (&iid, &(recv_w, val_v)) in &self.wrapper_set_calls {
            out.push((iid, recv_w));
            out.push((iid, val_v));
        }
        for (&iid, &recv_w) in &self.wrapper_get_calls {
            out.push((iid, recv_w));
        }
        for (&iid, &arg) in &self.get_raw_object_calls {
            out.push((iid, arg));
        }
        for (&iid, &(_, val_v)) in &self.handle_set_calls {
            out.push((iid, val_v));
        }
        for (&iid, &(_, init_v)) in &self.handle_new_inits {
            out.push((iid, init_v));
        }
        for (&iid, &own_this) in &self.sdk_super_ctor_calls {
            if let Some(tv) = own_this {
                out.push((iid, tv));
            }
        }
        for (&w_site, &init_v) in &self.synched_two_way_by_site {
            out.push((w_site, init_v));
        }
        for owners in self.wrapper_owner_props.values() {
            for &(store_iid, parent_obj, _) in owners {
                out.push((store_iid, parent_obj));
            }
        }
        for (&iid, ps) in &self.param_sync_calls {
            out.push((iid, ps.recv_this));
            out.push((iid, ps.val));
        }
        out.sort_unstable();
        out.dedup();
        out
    }

    /// Recompute packed `ctr_call_bits` and `modeled_call_bits` over `0..n_insts`.
    pub(crate) fn rebuild_call_bits(&mut self, n_insts: usize) {
        let mut ctr_bits = FuncBitSet::new(n_insts);
        let mark = |bits: &mut FuncBitSet, iter: &mut dyn Iterator<Item = InstId>| {
            for iid in iter {
                if iid.index() < n_insts {
                    let _ = bits.set(iid.index());
                }
            }
        };
        mark(
            &mut ctr_bits,
            &mut self
                .sdk_super_ctor_calls
                .iter()
                .filter_map(|(&iid, opt)| opt.map(|_| iid)),
        );
        mark(&mut ctr_bits, &mut self.handle_new_inits.keys().copied());
        mark(&mut ctr_bits, &mut self.handle_get_calls.keys().copied());
        mark(&mut ctr_bits, &mut self.handle_set_calls.keys().copied());
        mark(&mut ctr_bits, &mut self.wrapper_init_args.keys().copied());
        mark(
            &mut ctr_bits,
            &mut self.get_raw_object_calls.keys().copied(),
        );
        mark(&mut ctr_bits, &mut self.wrapper_get_calls.keys().copied());
        mark(&mut ctr_bits, &mut self.channel_read_calls.keys().copied());
        mark(&mut ctr_bits, &mut self.channel_write_calls.keys().copied());
        mark(&mut ctr_bits, &mut self.wrapper_set_calls.keys().copied());
        mark(&mut ctr_bits, &mut self.param_sync_calls.keys().copied());

        let mut bits = ctr_bits.clone();
        mark(
            &mut bits,
            &mut self.specialized_thin_channel_calls.iter().copied(),
        );
        mark(&mut bits, &mut self.sdk_super_ctor_calls.keys().copied());
        mark(&mut bits, &mut self.declare_watch_calls.keys().copied());
        mark(&mut bits, &mut self.render_closure_calls.keys().copied());
        mark(&mut bits, &mut self.foreach_update_calls.keys().copied());
        mark(&mut bits, &mut self.animate_to_calls.keys().copied());
        mark(&mut bits, &mut self.lazy_creates.keys().copied());
        mark(&mut bits, &mut self.lazy_pops.keys().copied());
        mark(&mut bits, &mut self.view_create_calls.iter().copied());
        self.ctr_call_bits = ctr_bits;
        self.modeled_call_bits = bits;
    }

    #[inline]
    pub(crate) fn is_specialized_thin_channel_call(&self, call: InstId) -> bool {
        self.specialized_thin_channel_calls.contains(&call)
    }

    #[cfg(debug_assertions)]
    pub(crate) fn is_modeled_reactive_call_slow(&self, call: InstId) -> bool {
        self.channel_write_calls.contains_key(&call)
            || self.channel_read_calls.contains_key(&call)
            || self.specialized_thin_channel_calls.contains(&call)
            || self.wrapper_set_calls.contains_key(&call)
            || self.wrapper_get_calls.contains_key(&call)
            || self.handle_get_calls.contains_key(&call)
            || self.handle_set_calls.contains_key(&call)
            || self.handle_new_inits.contains_key(&call)
            || self.sdk_super_ctor_calls.contains_key(&call)
            || self.wrapper_init_args.contains_key(&call)
            || self.get_raw_object_calls.contains_key(&call)
            || self.has_custom_call_flow(call)
            || self.view_create_calls.contains(&call)
            || self.param_sync_calls.contains_key(&call)
    }

    /// Whether `call` has any modeled reactive transfer rule in [`Self`].
    #[must_use]
    #[inline]
    pub fn is_modeled_reactive_call(&self, call: InstId) -> bool {
        let ans = self.modeled_call_bits.get(call.index());
        #[cfg(debug_assertions)]
        {
            debug_assert_eq!(ans, self.is_modeled_reactive_call_slow(call));
        }
        ans
    }

    #[cfg(debug_assertions)]
    pub(crate) fn is_modeled_reactive_ctr_call_slow(&self, call: InstId) -> bool {
        self.sdk_super_ctor_calls
            .get(&call)
            .is_some_and(Option::is_some)
            || self.handle_new_inits.contains_key(&call)
            || self.handle_get_calls.contains_key(&call)
            || self.handle_set_calls.contains_key(&call)
            || self.wrapper_init_args.contains_key(&call)
            || self.get_raw_object_calls.contains_key(&call)
            || self.wrapper_get_calls.contains_key(&call)
            || self.channel_read_calls.contains_key(&call)
            || self.channel_write_calls.contains_key(&call)
            || self.wrapper_set_calls.contains_key(&call)
            || self.param_sync_calls.contains_key(&call)
    }

    /// Whether `call` has a modeled reactive call-to-return (`CTR`) transfer rule in [`Self`].
    #[must_use]
    #[inline]
    pub fn is_modeled_reactive_ctr_call(&self, call: InstId) -> bool {
        let ans = self.ctr_call_bits.get(call.index());
        #[cfg(debug_assertions)]
        {
            debug_assert_eq!(ans, self.is_modeled_reactive_ctr_call_slow(call));
        }
        ans
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn four_channel_domain_bit_layout_is_disjoint_and_preserves_sparse_sentinels() {
        assert_eq!(DOMAIN_0_SYM_TAG, 0xE000_0000);
        assert_eq!(DOMAIN_1_SYM_TAG, 0xE800_0000);
        assert_eq!(DOMAIN_2_SYM_TAG, 0xF000_0000);
        assert_eq!(DOMAIN_3_SYM_TAG, 0xF800_0000);
        assert_eq!(DOMAIN_0_ANY_SYM.raw(), 0xE7FF_FFFF);
        assert_eq!(DOMAIN_1_ANY_SYM.raw(), 0xEFFF_FFFF);
        assert_eq!(DOMAIN_2_ANY_SYM.raw(), 0xF7FF_FFFF);
        assert_eq!(DOMAIN_3_ANY_SYM.raw(), 0xFFFF_FFFB);

        let k0 = Sym::new(0);
        let k7 = Sym::new(7);
        let k_huge = Sym::new(0x7FFF_FFFF);

        for dom in ChannelDomain::ALL {
            let s0 = channel_sym(dom, k0);
            let s7 = channel_sym(dom, k7);
            let s_clamped = channel_sym(dom, k_huge);
            let s_any = channel_any_sym(dom);

            assert!(s0.raw() < 0xFFFF_FFFC);
            assert!(s7.raw() < 0xFFFF_FFFC);
            assert!(s_clamped.raw() < 0xFFFF_FFFC);
            assert!(s_any.raw() < 0xFFFF_FFFC);
            assert_ne!(
                s_clamped, s_any,
                "clamped named key must never collide with ANY"
            );

            for sym in [s0, s7, s_clamped, s_any] {
                assert!(is_storage_channel_sym(sym));
                assert!(!is_context_sym(sym));
                assert_eq!(channel_domain_of_sym(sym), Some(dom));
                assert!(is_domain_sym(dom, sym));
                assert_eq!(is_domain_0_sym(sym), dom == ChannelDomain::Domain0);
                assert_eq!(is_domain_1_sym(sym), dom == ChannelDomain::Domain1);
                assert_eq!(is_domain_2_sym(sym), dom == ChannelDomain::Domain2);
                assert_eq!(is_domain_3_sym(sym), dom == ChannelDomain::Domain3);
                for other in ChannelDomain::ALL {
                    if other != dom {
                        assert!(!is_domain_sym(other, sym));
                        assert!(!matches_channel_sym(channel_sym(other, k7), sym));
                        assert!(!matches_channel_sym(channel_any_sym(other), sym));
                    }
                }
            }

            assert!(matches_channel_sym(s7, s7));
            assert!(matches_channel_sym(s7, s_any));
            assert!(matches_channel_sym(s_any, s7));
            assert!(matches_channel_sym(s_any, s_any));
            assert!(!matches_channel_sym(s0, s7));
        }

        // Sparse field sentinels `0xFFFF_FFFC..=0xFFFF_FFFF` and `DYN_GLOBAL_ANY_SYM` (`0xDFFF_FFFF`)
        // must never be misclassified as storage channel symbols.
        for sentinel in [
            0xDFFF_FFFFu32,
            0xFFFF_FFFC,
            0xFFFF_FFFD,
            0xFFFF_FFFE,
            0xFFFF_FFFF,
        ] {
            let sym = Sym::new(sentinel);
            assert!(!is_storage_channel_sym(sym));
            assert_eq!(channel_domain_of_sym(sym), None);
            assert!(!is_domain_0_sym(sym));
            assert!(!is_domain_1_sym(sym));
            assert!(!is_domain_2_sym(sym));
            assert!(!is_domain_3_sym(sym));
            for dom in ChannelDomain::ALL {
                assert!(!is_domain_sym(dom, sym));
                assert!(!matches_channel_sym(channel_any_sym(dom), sym));
                assert!(!matches_channel_sym(sym, channel_any_sym(dom)));
            }
        }
    }
}
