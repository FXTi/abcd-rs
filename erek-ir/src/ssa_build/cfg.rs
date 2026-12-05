//! Frontend-generic basic-block leader partitioning, multi-target switch
//! wiring, throwing-aware `try` boundary splitting (`R2-C2`), and
//! handler-liveness-guided pre-write block splitting (`R2-C1`, `R3-M3`, `#103`).

use std::collections::{BTreeSet, HashMap, HashSet};

/// Identifies a virtual frame location in a register or accumulator+register VM.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RegOrAcc {
    /// The implicit accumulator slot.
    Acc,
    /// A numbered virtual register.
    Reg(u16),
}

/// Frontend-neutral alias for [`RegOrAcc`].
pub type SlotOrAcc = RegOrAcc;

/// Control-flow transfer behavior of a single decoded bytecode instruction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InsnControl {
    /// Normal non-branching instruction that falls through to `pc + 1`
    /// ([`CfgError::FallthroughOutOfBounds`] if `pc + 1 >= len`).
    Fallthrough,
    /// Unconditional (`conditional: false`) or conditional (`conditional: true`,
    /// falling through to `pc + 1`) jump to instruction index `target`.
    Jump {
        /// Target instruction index.
        target: usize,
        /// Whether control also falls through to `pc + 1` when not taken.
        conditional: bool,
    },
    /// Multi-way switch terminator targeting `case_targets` and `default_target`.
    ///
    /// Validates `default_target < len` and every `t < len` in `case_targets`,
    /// deduplicating successor block indices in encounter order so
    /// [`RawBlock::succs`] never contains duplicates.
    Switch {
        /// Default target instruction index when no case matches.
        default_target: usize,
        /// Case-arm target instruction indices in table order.
        case_targets: Vec<usize>,
    },
    /// Non-branching terminal instruction (`return`, `throw`, `unreachable`)
    /// with neither fall-through nor jump targets.
    Terminal,
}

/// Monomorphic bytecode-instruction trait queried by [`build_raw_cfg`].
pub trait CfgInsn {
    /// Control-flow transfer behavior of this instruction at index `pc`.
    fn control(&self, pc: usize) -> InsnControl;

    /// Returns `true` if translating this instruction can emit any [`crate::Op`]
    /// whose [`crate::Op::effects`] has `may_throw == true`.
    fn may_throw_ir(&self) -> bool;

    /// Invoke `f` for every virtual location read by this instruction.
    fn for_each_loc_read<F: FnMut(RegOrAcc)>(&self, f: F);

    /// Invoke `f` for every virtual location written by this instruction.
    fn for_each_loc_write<F: FnMut(RegOrAcc)>(&self, f: F);

    /// Returns `true` if this instruction is a handler-entry exception seed
    /// instruction (e.g. an explicit `Catch { dst }` instruction that binds the
    /// caught exception to `dst` at handler entry prior to any throwing side
    /// effect). Defaults to `false` (VMs that seed [`RegOrAcc::Acc`] implicitly
    /// upon exception dispatch).
    #[inline]
    fn is_handler_exc_seed_write(&self) -> bool {
        false
    }
}

/// Frontend-neutral catch handler descriptor attached to a [`RawTryBlock`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawCatch {
    /// Handler entry instruction index.
    pub handler: u32,
    /// Optional handler instruction count (`Some(len)` validates
    /// `handler + len <= bytecode_len`; `None` validates `handler < bytecode_len`
    /// for containers whose exception tables encode target offsets without
    /// handler lengths).
    pub len: Option<u32>,
}

/// Frontend-neutral protected `[start, start + len)` instruction range and its
/// ordered catch handlers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawTryBlock {
    /// Start instruction index of the protected region.
    pub start: u32,
    /// Number of instructions in the protected region.
    pub len: u32,
    /// Ordered catch handlers covering `[start, start + len)`.
    pub catches: Vec<RawCatch>,
}

/// Validation errors returned by [`build_raw_cfg`] on malformed bytecode bounds
/// (`R3-M3`).
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum CfgError {
    /// The instruction slice is empty.
    #[error("empty bytecode")]
    EmptyBytecode,
    /// A jump or switch target points outside `0..len`.
    #[error("jump at instruction {pc} targets out-of-bounds instruction {target} (len {len})")]
    JumpTargetOutOfBounds {
        /// Instruction index of the jump or switch.
        pc: usize,
        /// Out-of-bounds target instruction index.
        target: usize,
        /// Total instruction count.
        len: usize,
    },
    /// Control falls through past the end of the instruction slice.
    #[error("instruction {pc} falls through past end of bytecode stream (len {len})")]
    FallthroughOutOfBounds {
        /// Instruction index of the falling-through instruction.
        pc: usize,
        /// Total instruction count.
        len: usize,
    },
    /// A [`RawTryBlock`] `[start..start + len)` range exceeds `bytecode_len`.
    #[error("try block [{start}..{start}+{len}) exceeds bytecode length {bytecode_len}")]
    TryRangeOutOfBounds {
        /// Start instruction index.
        start: u32,
        /// Protected instruction count.
        len: u32,
        /// Total instruction count.
        bytecode_len: usize,
    },
    /// A [`RawCatch`] handler entry or `[handler..handler + len)` range exceeds
    /// `bytecode_len`.
    #[error(
        "catch handler {} exceeds bytecode length {bytecode_len}",
        match .len {
            Some(l) => format!("[{handler}..{handler}+{l})"),
            None => format!("@{handler}"),
        }
    )]
    CatchRangeOutOfBounds {
        /// Handler entry instruction index.
        handler: u32,
        /// Optional handler instruction count.
        len: Option<u32>,
        /// Total instruction count.
        bytecode_len: usize,
    },
}

/// A raw basic block (`[start..end)`) before SSA construction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawBlock {
    /// Instruction index of the first instruction in this block.
    pub start: usize,
    /// Instruction index one past the last instruction in this block (exclusive).
    pub end: usize,
    /// Deduplicated normal control-flow successor block indices in encounter order.
    pub succs: Vec<usize>,
    /// Deduplicated exception-handler block indices from covering [`RawTryBlock`]s.
    pub catch_succs: Vec<usize>,
}

/// Result of raw CFG construction: ordered basic blocks plus leader lookup.
#[derive(Clone, Debug)]
pub struct RawCfg {
    /// Basic blocks in strictly ascending `(start, end)` leader order.
    pub blocks: Vec<RawBlock>,
    /// Maps each block's leader instruction index (`start`) to its index in `blocks`.
    pub leader_to_block: HashMap<usize, usize>,
}

/// Build a [`RawCfg`] from decoded `insns` and `try_blocks`, enforcing bounds
/// (`R3-M3`), throwing-aware `try_start`/`try_end` boundary splitting (`R2-C2`),
/// and handler-liveness-guided pre-write block splitting (`R2-C1`).
pub fn build_raw_cfg<I: CfgInsn>(
    insns: &[I],
    try_blocks: &[RawTryBlock],
) -> Result<RawCfg, CfgError> {
    if insns.is_empty() {
        return Err(CfgError::EmptyBytecode);
    }

    let n = insns.len();

    // Phase 1a: Validate control-flow bounds (R3-M3) and collect natural leaders
    // (entry, jump/switch targets, post-branch/terminator fall-throughs, and
    // catch handler entries).
    let mut natural_leaders = BTreeSet::new();
    natural_leaders.insert(0);

    for (idx, insn) in insns.iter().enumerate() {
        match insn.control(idx) {
            InsnControl::Fallthrough => {
                if idx + 1 >= n {
                    return Err(CfgError::FallthroughOutOfBounds { pc: idx, len: n });
                }
            }
            InsnControl::Jump {
                target,
                conditional,
            } => {
                if target >= n {
                    return Err(CfgError::JumpTargetOutOfBounds {
                        pc: idx,
                        target,
                        len: n,
                    });
                }
                natural_leaders.insert(target);
                if conditional && idx + 1 >= n {
                    return Err(CfgError::FallthroughOutOfBounds { pc: idx, len: n });
                }
                if idx + 1 < n {
                    natural_leaders.insert(idx + 1);
                }
            }
            InsnControl::Switch {
                default_target,
                case_targets,
            } => {
                if default_target >= n {
                    return Err(CfgError::JumpTargetOutOfBounds {
                        pc: idx,
                        target: default_target,
                        len: n,
                    });
                }
                natural_leaders.insert(default_target);
                for &t in &case_targets {
                    if t >= n {
                        return Err(CfgError::JumpTargetOutOfBounds {
                            pc: idx,
                            target: t,
                            len: n,
                        });
                    }
                    natural_leaders.insert(t);
                }
                if idx + 1 < n {
                    natural_leaders.insert(idx + 1);
                }
            }
            InsnControl::Terminal => {
                if idx + 1 < n {
                    natural_leaders.insert(idx + 1);
                }
            }
        }
    }

    for try_block in try_blocks {
        let Some(_try_end) = (try_block.start as usize)
            .checked_add(try_block.len as usize)
            .filter(|&end| end <= n)
        else {
            return Err(CfgError::TryRangeOutOfBounds {
                start: try_block.start,
                len: try_block.len,
                bytecode_len: n,
            });
        };
        for catch in &try_block.catches {
            let handler = catch.handler as usize;
            let out_of_bounds = match catch.len {
                Some(catch_len) => {
                    handler >= n
                        || handler
                            .checked_add(catch_len as usize)
                            .is_none_or(|end| end > n)
                }
                None => handler >= n,
            };
            if out_of_bounds {
                return Err(CfgError::CatchRangeOutOfBounds {
                    handler: catch.handler,
                    len: catch.len,
                    bytecode_len: n,
                });
            }
            natural_leaders.insert(handler);
        }
    }

    if try_blocks.is_empty() {
        return Ok(partition_and_wire(insns, try_blocks, &natural_leaders));
    }

    // Phase 1b: Throwing-aware `try_start` / `try_end` leaders (R2-C2).
    let mut leaders = natural_leaders.clone();
    let mut nat_vec: Vec<usize> = natural_leaders.iter().copied().collect();
    nat_vec.push(n);

    for try_block in try_blocks {
        let try_start = (try_block.start as usize).min(n);
        let try_end = (try_block.start as usize)
            .saturating_add(try_block.len as usize)
            .min(n);
        if 0 < try_start && try_start < n && !natural_leaders.contains(&try_start) {
            let upper = nat_vec.partition_point(|&x| x <= try_start);
            let seg_start = nat_vec[upper - 1];
            if insns[seg_start..try_start]
                .iter()
                .any(CfgInsn::may_throw_ir)
            {
                leaders.insert(try_start);
            }
        }
        if 0 < try_end && try_end < n && !natural_leaders.contains(&try_end) {
            let upper = nat_vec.partition_point(|&x| x <= try_end);
            let seg_end = nat_vec[upper];
            if insns[try_end..seg_end].iter().any(CfgInsn::may_throw_ir) {
                leaders.insert(try_end);
            }
        }
    }

    // Phase 1c: Handler-liveness-guided pre-write block splitting (R2-C1).
    let pre_cfg = partition_and_wire(insns, try_blocks, &leaders);
    if split_protected_live_writes(insns, &pre_cfg, &mut leaders) {
        Ok(partition_and_wire(insns, try_blocks, &leaders))
    } else {
        Ok(pre_cfg)
    }
}

#[inline]
fn push_unique_succ(
    succs: &mut Vec<usize>,
    seen_large: &mut Option<HashSet<usize>>,
    target_bi: usize,
) {
    let is_new = if let Some(set) = seen_large {
        set.insert(target_bi)
    } else if succs.len() < 32 {
        !succs.contains(&target_bi)
    } else {
        let mut set: HashSet<usize> = succs.iter().copied().collect();
        let inserted = set.insert(target_bi);
        *seen_large = Some(set);
        inserted
    };
    if is_new {
        succs.push(target_bi);
    }
}

/// Partition `insns` at `leaders` and wire deduplicated normal + catch edges.
fn partition_and_wire<I: CfgInsn>(
    insns: &[I],
    try_blocks: &[RawTryBlock],
    leaders: &BTreeSet<usize>,
) -> RawCfg {
    let sorted_leaders: Vec<usize> = leaders.iter().copied().collect();
    let mut leader_to_block: HashMap<usize, usize> = HashMap::with_capacity(sorted_leaders.len());
    let mut blocks: Vec<RawBlock> = Vec::with_capacity(sorted_leaders.len());

    for (bi, &leader) in sorted_leaders.iter().enumerate() {
        let end = if bi + 1 < sorted_leaders.len() {
            sorted_leaders[bi + 1]
        } else {
            insns.len()
        };
        leader_to_block.insert(leader, bi);
        blocks.push(RawBlock {
            start: leader,
            end,
            succs: Vec::new(),
            catch_succs: Vec::new(),
        });
    }

    for block in &mut blocks {
        let block_end = block.end;
        if block_end == 0 {
            continue;
        }
        let last_pc = block_end - 1;
        match insns[last_pc].control(last_pc) {
            InsnControl::Fallthrough => {
                if block_end < insns.len()
                    && let Some(&fall_bi) = leader_to_block.get(&block_end)
                {
                    block.succs.push(fall_bi);
                }
            }
            InsnControl::Jump {
                target,
                conditional,
            } => {
                let mut seen_large = None;
                if let Some(&target_bi) = leader_to_block.get(&target) {
                    push_unique_succ(&mut block.succs, &mut seen_large, target_bi);
                }
                if conditional
                    && block_end < insns.len()
                    && let Some(&fall_bi) = leader_to_block.get(&block_end)
                {
                    push_unique_succ(&mut block.succs, &mut seen_large, fall_bi);
                }
            }
            InsnControl::Switch {
                default_target,
                case_targets,
            } => {
                let mut seen_large = None;
                for target in case_targets
                    .into_iter()
                    .chain(std::iter::once(default_target))
                {
                    if let Some(&target_bi) = leader_to_block.get(&target) {
                        push_unique_succ(&mut block.succs, &mut seen_large, target_bi);
                    }
                }
            }
            InsnControl::Terminal => {}
        }
    }

    for try_block in try_blocks {
        let try_start = try_block.start as usize;
        let try_end = try_start.saturating_add(try_block.len as usize);
        let catch_targets: Vec<usize> = try_block
            .catches
            .iter()
            .filter_map(|c| leader_to_block.get(&(c.handler as usize)).copied())
            .collect();
        if catch_targets.is_empty() {
            continue;
        }

        // `blocks` partitions `[0, insns.len())` in strictly ascending
        // `(start, end)` order, so `[first_bi..end_bi)` is the exact contiguous
        // slice satisfying `block.start < try_end && block.end > try_start` (`#103`).
        let first_bi = blocks.partition_point(|b| b.end <= try_start);
        let end_bi = blocks.partition_point(|b| b.start < try_end);
        if first_bi < end_bi {
            for block in &mut blocks[first_bi..end_bi] {
                for &ct in &catch_targets {
                    if !block.catch_succs.contains(&ct) {
                        block.catch_succs.push(ct);
                    }
                }
            }
        }
    }

    RawCfg {
        blocks,
        leader_to_block,
    }
}

/// Dense bitset over [`RegOrAcc`] (`Acc` -> bit `0`, `Reg(r)` -> bit `r + 1`).
#[derive(Clone, Default)]
struct LocBitSet {
    words: Vec<u64>,
}

impl LocBitSet {
    fn with_words(num_words: usize) -> Self {
        Self {
            words: vec![0; num_words],
        }
    }

    #[inline]
    fn bit_of(loc: RegOrAcc) -> usize {
        match loc {
            RegOrAcc::Acc => 0,
            RegOrAcc::Reg(r) => (r as usize) + 1,
        }
    }

    #[inline]
    fn insert(&mut self, loc: RegOrAcc) {
        let bit = Self::bit_of(loc);
        let w = bit >> 6;
        if w >= self.words.len() {
            self.words.resize(w + 1, 0);
        }
        self.words[w] |= 1u64 << (bit & 63);
    }

    #[inline]
    fn contains(&self, loc: RegOrAcc) -> bool {
        let bit = Self::bit_of(loc);
        let w = bit >> 6;
        self.words
            .get(w)
            .is_some_and(|&bits| (bits & (1u64 << (bit & 63))) != 0)
    }

    #[inline]
    fn clear_acc(&mut self) {
        if let Some(w0) = self.words.first_mut() {
            *w0 &= !1u64;
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.words.iter().all(|&w| w == 0)
    }

    fn union_with(&mut self, other: &Self) {
        for (dst, &src) in self.words.iter_mut().zip(&other.words) {
            *dst |= src;
        }
    }
}

/// Compute backward frame-location liveness over `pre_cfg` (`succs ∪ catch_succs`)
/// and insert pre-write split leaders into `leaders` ONLY when a written
/// location is live-in across at least one covering catch handler (`R2-C1`).
///
/// Exception-seed handling (`N13`):
/// - In accumulator VMs, exception dispatch overwrites [`RegOrAcc::Acc`] on
///   every exceptional edge, so bit `0` (`Acc`) is cleared from exceptional
///   edge flow (`exc_out` and `handler_live`) while remaining intact on normal
///   edges (`norm_out`).
/// - In register VMs with an explicit handler-entry `Catch { dst }` instruction
///   ([`CfgInsn::is_handler_exc_seed_write`]), `dst` is killed in both `kill`
///   and `pre_throw_kill` at handler entry prior to any throwing instruction.
fn split_protected_live_writes<I: CfgInsn>(
    insns: &[I],
    pre_cfg: &RawCfg,
    leaders: &mut BTreeSet<usize>,
) -> bool {
    let num_blocks = pre_cfg.blocks.len();
    if !pre_cfg.blocks.iter().any(|b| !b.catch_succs.is_empty()) {
        return false;
    }

    let mut use_gen = vec![LocBitSet::default(); num_blocks];
    let mut kill = vec![LocBitSet::default(); num_blocks];
    let mut pre_throw_kill = vec![LocBitSet::default(); num_blocks];

    for (bi, pb) in pre_cfg.blocks.iter().enumerate() {
        let mut seen_throw = false;
        for insn in &insns[pb.start..pb.end] {
            if insn.is_handler_exc_seed_write() {
                insn.for_each_loc_write(|w| {
                    kill[bi].insert(w);
                    if !seen_throw {
                        pre_throw_kill[bi].insert(w);
                    }
                });
                continue;
            }
            insn.for_each_loc_read(|r| {
                if !kill[bi].contains(r) {
                    use_gen[bi].insert(r);
                }
            });
            if insn.may_throw_ir() {
                seen_throw = true;
            }
            insn.for_each_loc_write(|w| {
                kill[bi].insert(w);
                if !seen_throw {
                    pre_throw_kill[bi].insert(w);
                }
            });
        }
    }

    let num_words = use_gen
        .iter()
        .chain(&kill)
        .map(|s| s.words.len())
        .max()
        .unwrap_or(0);
    if num_words == 0 {
        return false;
    }
    for s in use_gen
        .iter_mut()
        .chain(&mut kill)
        .chain(&mut pre_throw_kill)
    {
        s.words.resize(num_words, 0);
    }

    let mut live_in = vec![LocBitSet::with_words(num_words); num_blocks];
    let mut norm_out = vec![0u64; num_words];
    let mut exc_out = vec![0u64; num_words];
    let mut changed = true;
    while changed {
        changed = false;
        for b in (0..num_blocks).rev() {
            norm_out.fill(0);
            for &s in &pre_cfg.blocks[b].succs {
                for (dst, &src) in norm_out.iter_mut().zip(&live_in[s].words) {
                    *dst |= src;
                }
            }
            exc_out.fill(0);
            for &c in &pre_cfg.blocks[b].catch_succs {
                for (dst, &src) in exc_out.iter_mut().zip(&live_in[c].words) {
                    *dst |= src;
                }
            }
            // `RegOrAcc::Acc` (bit 0) is overwritten by `ExceptionParam` on
            // exceptional edges (`N13`).
            exc_out[0] &= !1u64;

            let gen_w = &use_gen[b].words;
            let kill_w = &kill[b].words;
            let pre_kill_w = &pre_throw_kill[b].words;
            let li_w = &mut live_in[b].words;
            for w in 0..num_words {
                let next = gen_w[w] | (norm_out[w] & !kill_w[w]) | (exc_out[w] & !pre_kill_w[w]);
                if next != li_w[w] {
                    li_w[w] = next;
                    changed = true;
                }
            }
        }
    }

    let mut added_any = false;
    let mut handler_live = LocBitSet::with_words(num_words);
    for pb in &pre_cfg.blocks {
        if pb.catch_succs.is_empty() {
            continue;
        }
        handler_live.words.fill(0);
        for &h in &pb.catch_succs {
            handler_live.union_with(&live_in[h]);
        }
        handler_live.clear_acc();
        if handler_live.is_empty() {
            continue;
        }
        let mut seen_may_throw = false;
        for (idx, insn) in insns[pb.start..pb.end]
            .iter()
            .enumerate()
            .map(|(off, insn)| (pb.start + off, insn))
        {
            if insn.is_handler_exc_seed_write() {
                continue;
            }
            let mut writes_handler_live = false;
            insn.for_each_loc_write(|w| {
                if handler_live.contains(w) {
                    writes_handler_live = true;
                }
            });
            if writes_handler_live && seen_may_throw {
                if leaders.insert(idx) {
                    added_any = true;
                }
                seen_may_throw = false;
            }
            if insn.may_throw_ir() {
                seen_may_throw = true;
            }
        }
    }
    added_any
}
