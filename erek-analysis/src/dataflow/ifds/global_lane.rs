//! Opt-in monotone global state-channel lane for [`super::IfdsSolver`] (`#99`, `N20`).
//!
//! Routes monotone weak-update state facts directly from publisher instructions
//! to registered reader/observer instructions (`Zero`-anchored, marking reader
//! functions `seeded_or_unbalanced`), bypassing intraprocedural conduit walks,
//! `CallSiteId` `register_call_d3` registration, and `ExitVId` summary creation
//! while recording deterministic first-publication [`GlobalOrigin`] provenance.

use std::collections::VecDeque;
use std::collections::hash_map::Entry;

use erek_ir::{InstId, Module};

use super::solver::{DetHashMap, DetHashSet};
use super::{FactId, IfdsProblem};

/// Provenance record for the first publication of a monotone channel fact (`#99`).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct GlobalOrigin {
    /// Instruction where the channel fact was first published (`sp` when seeded from `initial_seeds`).
    pub publisher: InstId,
    /// Incoming fact ID at `publisher` that produced this fact (`zero_id` when minted from `Zero` or `initial_seeds`).
    pub pred_fact_id: u32,
    /// `true` iff published directly from [`IfdsProblem::initial_seeds`] at function start `publisher`.
    pub is_initial_seed: bool,
}

#[inline]
fn bit_is_set(words: &[u64], id: u32) -> bool {
    let wi = (id as usize) >> 6;
    words.get(wi).is_some_and(|&w| ((w >> (id & 63)) & 1) != 0)
}

#[inline]
fn set_bit(words: &mut Vec<u64>, id: u32) {
    let wi = (id as usize) >> 6;
    if wi >= words.len() {
        words.resize(wi + 1, 0);
    }
    words[wi] |= 1u64 << (id & 63);
}

#[inline]
fn clear_bit(words: &mut [u64], id: u32) {
    let wi = (id as usize) >> 6;
    if let Some(slot) = words.get_mut(wi) {
        *slot &= !(1u64 << (id & 63));
    }
}

/// Finalized monotone global-lane provenance tables (`#99`).
pub(super) struct SettledGlobalLane {
    pub(super) origins: Box<[(u32, GlobalOrigin)]>,
    pub(super) lookup: DetHashMap<u32, GlobalOrigin>,
    pub(super) unreached_count: usize,
}

/// Monotone global channel state and pending publication worklist (`#99`, `N20`).
pub(super) struct GlobalLane {
    enabled: bool,
    fact_is_global_bits: Vec<u64>,
    origin_lookup: DetHashMap<u32, GlobalOrigin>,
    origins_ordered: Vec<(u32, GlobalOrigin)>,
    published_scopes: DetHashSet<(u32, u32)>,
    pending: VecDeque<(u32, InstId, u32)>,
    reader_scratch: Vec<InstId>,
}

impl GlobalLane {
    pub(super) fn new(enabled: bool) -> Self {
        Self {
            enabled,
            fact_is_global_bits: Vec::new(),
            origin_lookup: DetHashMap::default(),
            origins_ordered: Vec::new(),
            published_scopes: DetHashSet::default(),
            pending: VecDeque::new(),
            reader_scratch: Vec::new(),
        }
    }

    #[inline(always)]
    pub(super) const fn is_enabled(&self) -> bool {
        self.enabled
    }

    #[inline(always)]
    pub(super) fn has_work(&self) -> bool {
        !self.pending.is_empty()
    }

    #[inline]
    pub(super) fn set_fact_global(&mut self, id: u32, is_global: bool) {
        if is_global {
            set_bit(&mut self.fact_is_global_bits, id);
        } else {
            clear_bit(&mut self.fact_is_global_bits, id);
        }
    }

    #[inline(always)]
    pub(super) fn is_global(&self, id: u32) -> bool {
        bit_is_set(&self.fact_is_global_bits, id)
    }

    #[inline]
    fn record_first_origin(
        &mut self,
        fact_id: u32,
        publisher: InstId,
        pred_fact_id: u32,
        is_initial_seed: bool,
    ) {
        if let Entry::Vacant(e) = self.origin_lookup.entry(fact_id) {
            let origin = GlobalOrigin {
                publisher,
                pred_fact_id,
                is_initial_seed,
            };
            e.insert(origin);
            self.origins_ordered.push((fact_id, origin));
        }
    }

    /// Record first-publication provenance and enqueue `(fact_id, publisher, scope_key)`
    /// when `classify_global_publication` yields a novel `(fact_id, scope_key)` pair,
    /// returning `Some(scope_key)` iff newly published.
    #[expect(
        clippy::too_many_arguments,
        reason = "borrows disjoint solver tables without cloning client facts"
    )]
    pub(super) fn publish<P: IfdsProblem>(
        &mut self,
        module: &Module,
        problem: &P,
        facts: &[P::Fact],
        fact_id: u32,
        publisher: InstId,
        pred_fact_id: u32,
        is_initial_seed: bool,
    ) -> Option<u32> {
        self.record_first_origin(fact_id, publisher, pred_fact_id, is_initial_seed);
        let scope_key = problem.classify_global_publication(
            module,
            publisher,
            FactId(fact_id),
            &facts[fact_id as usize],
        )?;
        let is_new = self.published_scopes.insert((fact_id, scope_key));
        if is_new {
            self.pending.push_back((fact_id, publisher, scope_key));
        }
        is_new.then_some(scope_key)
    }

    /// Co-publish a projected global channel fact at a pre-computed `scope_key`,
    /// recording first-publication [`GlobalOrigin`] provenance (`#99`).
    pub(super) fn publish_with_scope(
        &mut self,
        fact_id: u32,
        publisher: InstId,
        pred_fact_id: u32,
        is_initial_seed: bool,
        scope_key: u32,
    ) {
        self.record_first_origin(fact_id, publisher, pred_fact_id, is_initial_seed);
        if self.published_scopes.insert((fact_id, scope_key)) {
            self.pending.push_back((fact_id, publisher, scope_key));
        }
    }

    /// Pop one pending `(fact_id, publisher, scope_key)` publication, collect its
    /// reader instructions, sort + deduplicate (`N20`), and return `(fact_id, reader_count)`.
    pub(super) fn pop_and_collect_readers<P: IfdsProblem>(
        &mut self,
        module: &Module,
        problem: &P,
        facts: &[P::Fact],
    ) -> Option<(u32, usize)> {
        let (fact_id, publisher, scope_key) = self.pending.pop_front()?;
        self.reader_scratch.clear();
        problem.collect_global_fact_readers(
            module,
            publisher,
            scope_key,
            FactId(fact_id),
            &facts[fact_id as usize],
            &mut self.reader_scratch,
        );
        if self.reader_scratch.len() > 1 {
            self.reader_scratch.sort_unstable();
            self.reader_scratch.dedup();
        }
        Some((fact_id, self.reader_scratch.len()))
    }

    #[inline(always)]
    pub(super) fn reader_at(&self, idx: usize) -> InstId {
        self.reader_scratch[idx]
    }

    /// Finalize provenance tables and count published global facts that never
    /// appeared in `node_facts` (keeping `total_path_edges` exact for `ensure_ordered_edges`).
    pub(super) fn into_settled(self, node_facts: &[(InstId, u32)]) -> SettledGlobalLane {
        if self.origins_ordered.is_empty() {
            return SettledGlobalLane {
                origins: Box::new([]),
                lookup: self.origin_lookup,
                unreached_count: 0,
            };
        }
        let mut seen_bits = vec![0u64; self.fact_is_global_bits.len()];
        for &(_, dst_id) in node_facts {
            if bit_is_set(&self.fact_is_global_bits, dst_id) {
                set_bit(&mut seen_bits, dst_id);
            }
        }
        let unreached_count = self
            .origins_ordered
            .iter()
            .filter(|&&(fid, _)| !bit_is_set(&seen_bits, fid))
            .count();
        SettledGlobalLane {
            origins: self.origins_ordered.into_boxed_slice(),
            lookup: self.origin_lookup,
            unreached_count,
        }
    }
}
