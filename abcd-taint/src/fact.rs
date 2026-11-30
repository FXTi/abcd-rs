//! The taint fact model (`design/analysis.md`): access-path discipline
//! over `abcd-analysis`'s heap and environment keys.
//!
//! A taint fact is an **access path**: a *base* plus a k-capped
//! [`FieldChain`] below it. Bases come in five kinds:
//!
//! - [`TaintBase::Local`] — an SSA value (the value *is* the taint
//!   key, e.g. `x.f.g` rooted at local SSA value `x`).
//! - [`TaintBase::Heap`] — an atomic [`HeapKey`] (`Unknown` or a single
//!   abstract allocation site `Site { site, weak }`): taint written through
//!   `obj.f = tainted` is re-keyed onto each site of `obj`, so a store
//!   through `x` and a load through `y` meet iff the def chains of `x`/`y`
//!   share a site. Heap facts are function-global state: monotone atoms
//!   route over the global state channel, while `D5`-killable concrete
//!   singletons (`weak == false`) execute flow-sensitive strong updates.
//! - [`TaintBase::Global`] — a named global binding (`StoreGlobal` /
//!   `TryGetGlobal`). Globals are mutable across scripts, so global
//!   facts are NEVER killed (always weak).
//! - [`TaintBase::ModuleVar`] — a module-variable slot
//!   (`StoreModuleVar` / `LoadModuleVar`).
//! - [`TaintBase::LexVar`] — a lexical-environment slot keyed by
//!   `(level, slot)` only, deliberately NOT by function: closure bodies
//!   read outer slots through shifted levels, so a per-function key
//!   would break capture propagation. At rung 2, precise accesses refine
//!   this to `NewLexEnv` allocation sites (`design/analysis.md`).
//!
//! ## Weak updates
//!
//! Stores never remove taint from the *solver state* — propagation is a
//! monotone set union, so "killing" is expressible only as a flow
//! function dropping the incoming fact. A store performs a **strong**
//! kill of a matching heap/local-field fact only when
//! [`abcd_analysis::dataflow::heap::update_kind`] says `Strong` (single
//! site, no phi, no unknown in the base's def chain — the SSA substitute
//! for a must-alias proof). Everything else is a weak update: the old
//! fact survives alongside the new one.
//!
//! ## The zero fact
//!
//! [`Fact::Zero`] is the IFDS `Λ` placeholder representing unconditional
//! reachability ("rest of the program state"). It is distinct from every
//! real taint fact by construction and auto-propagated by the solver.

use abcd_analysis::dataflow::heap::{AllocSiteSet, FieldChain, FieldKey};
use abcd_ir::{ClassId, InstId, Sym, ValueId};

/// Sentinel [`ValueId`] used in `TaintBase::Local(UNCAUGHT_EXCEPTION_VALUE)`
/// to represent an in-flight uncaught exception value escaping across call
/// frames without changing the [`TaintBase`] or [`Fact`] enum variants.
pub const UNCAUGHT_EXCEPTION_VALUE: ValueId = ValueId::new(u32::MAX);

/// Canonical atomic heap base key (`#98`, `#99`): eliminates set-valued
/// `AllocSiteSet` subset multiplicity while preserving `D5` concrete-singleton
/// strong-update soundness via `weak`.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum HeapKey {
    /// Unknown-receiver conservative floor (equivalent to legacy empty `AllocSiteSet`).
    #[default]
    Unknown,
    /// Single abstract allocation site; `weak == true` marks an atom projected
    /// from a multi-site (`len > 1`), non-singleton, or partly-unknown receiver
    /// so `D5` concrete-singleton overwrites never strong-kill it.
    Site {
        /// Allocation-site instruction (`Alloc*`, `NewLexEnv`, `CallKind::New`, etc.).
        site: InstId,
        /// `true` when non-killable by `D5` strong updates.
        weak: bool,
    },
}

impl HeapKey {
    /// Construct [`Self::Unknown`] (conservative unknown-receiver floor).
    #[must_use]
    #[inline]
    pub const fn unknown() -> Self {
        Self::Unknown
    }

    /// Construct a `D5`-killable concrete-singleton atom (`weak == false`).
    #[must_use]
    #[inline]
    pub const fn strong(site: InstId) -> Self {
        Self::Site { site, weak: false }
    }

    /// Construct a non-killable weak heap atom (`weak == true`).
    #[must_use]
    #[inline]
    pub const fn weak(site: InstId) -> Self {
        Self::Site { site, weak: true }
    }

    /// Return the single concrete allocation site, or `None` for [`Self::Unknown`].
    #[must_use]
    #[inline]
    pub const fn site(self) -> Option<InstId> {
        match self {
            Self::Unknown => None,
            Self::Site { site, .. } => Some(site),
        }
    }

    /// Whether this key cannot be strong-killed by `D5` overwrites (`Unknown` or `weak == true`).
    #[must_use]
    #[inline]
    pub const fn is_weak(self) -> bool {
        matches!(self, Self::Unknown | Self::Site { weak: true, .. })
    }

    /// Whether this key is [`Self::Unknown`] (`0` concrete sites).
    #[must_use]
    #[inline]
    pub const fn is_empty(self) -> bool {
        matches!(self, Self::Unknown)
    }

    /// Number of concrete allocation sites (`0` for [`Self::Unknown`], `1` for [`Self::Site`]).
    #[must_use]
    #[inline]
    pub const fn len(self) -> usize {
        match self {
            Self::Unknown => 0,
            Self::Site { .. } => 1,
        }
    }

    /// Whether this key denotes concrete allocation site `q`.
    #[must_use]
    #[inline]
    pub const fn contains(self, q: InstId) -> bool {
        match self {
            Self::Unknown => false,
            Self::Site { site, .. } => site.raw() == q.raw(),
        }
    }

    /// Iterate over the `0` or `1` concrete allocation site in this key.
    #[inline]
    pub fn iter(self) -> std::option::IntoIter<InstId> {
        self.site().into_iter()
    }

    /// Whether this key shares a concrete allocation site with `set`.
    #[must_use]
    #[inline]
    pub fn intersects(self, set: &AllocSiteSet) -> bool {
        match self {
            Self::Unknown => false,
            Self::Site { site, .. } => set.contains(site),
        }
    }

    /// Materialize this key as an inline 0-heap-allocation [`AllocSiteSet`].
    #[must_use]
    #[inline]
    pub fn as_alloc_site_set(self) -> AllocSiteSet {
        match self {
            Self::Unknown => AllocSiteSet::new(),
            Self::Site { site, .. } => AllocSiteSet::one(site),
        }
    }
}

/// The base of an access path (see module docs).
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TaintBase {
    /// An SSA value.
    Local(ValueId),
    /// Atomic heap allocation site (`Unknown` or single concrete `Site`).
    Heap(HeapKey),
    /// A named global binding.
    Global(Sym),
    /// A per-record module-variable slot `(record ClassId, local_slot)`.
    ModuleVar(ClassId, u32),
    /// A lexical-environment slot `(env_id, slot)` — function-agnostic
    /// (see module docs).
    LexVar(u32, u16),
}

/// A taint fact: `base` + k-capped field chain (access path).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TaintFact {
    /// The access-path base.
    pub base: TaintBase,
    /// The field chain below the base (empty = the base value itself).
    pub fields: FieldChain,
}

impl TaintFact {
    /// A fact on a bare SSA value (empty chain).
    pub fn local(value: ValueId) -> Self {
        TaintFact {
            base: TaintBase::Local(value),
            fields: FieldChain::new(),
        }
    }

    /// This fact with one more field step, k-capped.
    pub fn pushed(&self, key: FieldKey, cap: usize) -> Self {
        TaintFact {
            base: self.base,
            fields: self.fields.pushed(key, cap),
        }
    }

    /// This fact re-based onto `base`, keeping the field chain intact.
    pub fn rebased(&self, base: TaintBase) -> Self {
        TaintFact {
            base,
            fields: self.fields.clone(),
        }
    }

    /// This fact with the field chain replaced (call/return mapping).
    pub fn with_fields(&self, fields: FieldChain) -> Self {
        TaintFact {
            base: self.base,
            fields,
        }
    }

    /// The base SSA value, iff this is a local-based fact.
    pub fn local_base(&self) -> Option<ValueId> {
        match &self.base {
            TaintBase::Local(v) => Some(*v),
            _ => None,
        }
    }

    /// Whether the base is function-global state (heap/global/module/
    /// lexical): such facts pass through call and return edges
    /// unchanged, unlike SSA locals which die at function boundaries.
    pub fn is_state_base(&self) -> bool {
        !matches!(self.base, TaintBase::Local(_))
    }
}

/// The IFDS fact: Λ or a taint access path.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Fact {
    /// The zero (`Λ`) fact — unconditional reachability anchor.
    Zero,
    /// A real taint fact.
    Taint(TaintFact),
}

impl Fact {
    /// The taint fact inside, if any.
    pub fn taint(&self) -> Option<&TaintFact> {
        match self {
            Fact::Zero => None,
            Fact::Taint(t) => Some(t),
        }
    }

    /// Wrap a taint fact.
    pub fn of(taint: TaintFact) -> Self {
        Fact::Taint(taint)
    }
}
