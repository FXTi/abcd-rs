//! Three-tier deterministic `u32` bitset (`HybridBitSet`: inline `[u32; 4]`,
//! sparse `64`-bit `(word_idx, mask)` blocks when `<= 32` blocks or `< 25%` word
//! occupancy, and flat `Vec<u64>` dense bitset once `> 32` blocks at `>= 25%`
//! word occupancy) plus `O(1)` dirty-word accumulator `WordAcc` (`N20`).

/// Maximum number of `(word_idx, mask)` entries in [`HybridRepr::Spilled`]
/// before auto-upgrading to a flat `0`-indexed [`HybridRepr::Dense`] `Vec<u64>`
/// when word occupancy is at least `25%` (`(max_w + 1) <= blocks.len() * 4`).
const SPILLED_MAX_BLOCKS: usize = 32;

#[derive(Clone, Debug)]
enum HybridRepr {
    Inline {
        len: u8,
        vals: [u32; 4],
    },
    Spilled {
        len: u32,
        blocks: Vec<(u32, u64)>,
    },
    /// Flat `0`-indexed `64`-bit word vector (`words[(id >> 6) as usize]` holds
    /// `1u64 << (id & 63)`).
    ///
    /// Canonical invariant: `words.last() != Some(&0)` (`len == 0` iff
    /// `words.is_empty()`), while `words.capacity()` retains peak allocation
    /// across [`DeltaScratch::drain_from`].
    Dense {
        len: u32,
        words: Vec<u64>,
    },
}

impl Default for HybridRepr {
    #[inline]
    fn default() -> Self {
        Self::Inline {
            len: 0,
            vals: [0; 4],
        }
    }
}

/// Deterministic compact `u32` set (`N20`):
/// - Inline sorted `[u32; 4]` for `len <= 4` (zero heap allocation),
/// - Sorted sparse `64`-bit word blocks `Vec<(word_idx, mask)>` for `5..` items
///   spanning `<= 32` non-zero `64`-bit words (or sparse `> 32` words with `< 25%`
///   word occupancy),
/// - Flat `0`-indexed `Vec<u64>` dense word bitset once spanning `> 32` words
///   with `>= 25%` word occupancy (`(max_w + 1) <= blocks.len() * 4`).
#[derive(Clone, Debug)]
pub struct HybridBitSet {
    repr: HybridRepr,
}

/// Representation-preserving zero-copy scratch pool for draining transient
/// [`HybridBitSet`] deltas:
/// - Moves `src`'s `Inline` / `Spilled` / `Dense` representation directly into
///   `self.set` with **zero element copying**, while resetting `src` to zero-heap
///   `Inline`,
/// - Recycles any previously active `Spilled` or `Dense` buffer on `self.set`
///   into spare buffers for reuse by [`WordAcc::drain_into_scratch`].
#[derive(Clone, Debug, Default)]
pub struct DeltaScratch {
    /// Active drained set materialized by [`Self::drain_from`] or
    /// [`WordAcc::drain_into_scratch`].
    pub set: HybridBitSet,
    spare_spilled: Vec<(u32, u64)>,
    spare_dense: Vec<u64>,
}

impl DeltaScratch {
    /// Construct an empty [`DeltaScratch`] with zero heap allocations.
    #[must_use]
    #[inline]
    pub const fn new() -> Self {
        Self {
            set: HybridBitSet::new(),
            spare_spilled: Vec::new(),
            spare_dense: Vec::new(),
        }
    }

    #[inline]
    fn recycle_active_repr(&mut self) {
        match core::mem::take(&mut self.set.repr) {
            HybridRepr::Inline { .. } => {}
            HybridRepr::Spilled { mut blocks, .. } => {
                blocks.clear();
                if blocks.capacity() > self.spare_spilled.capacity() {
                    self.spare_spilled = blocks;
                }
            }
            HybridRepr::Dense { mut words, .. } => {
                words.clear();
                if words.capacity() > self.spare_dense.capacity() {
                    self.spare_dense = words;
                }
            }
        }
    }

    /// Move `src` into `self.set` without copying elements, resetting `src` to
    /// zero-heap `Inline` and recycling any previous heap buffer on `self.set`.
    pub fn drain_from(&mut self, src: &mut HybridBitSet) {
        self.recycle_active_repr();

        match core::mem::take(src).repr {
            HybridRepr::Inline { len, vals } => {
                self.set.repr = HybridRepr::Inline { len, vals };
            }
            HybridRepr::Spilled { len, mut blocks } => {
                if len == 0 {
                    blocks.clear();
                    if blocks.capacity() > self.spare_spilled.capacity() {
                        self.spare_spilled = blocks;
                    }
                } else {
                    self.set.repr = HybridRepr::Spilled { len, blocks };
                }
            }
            HybridRepr::Dense { len, mut words } => {
                if len == 0 {
                    words.clear();
                    if words.capacity() > self.spare_dense.capacity() {
                        self.spare_dense = words;
                    }
                } else {
                    self.set.repr = HybridRepr::Dense { len, words };
                }
            }
        }
    }

    /// Return `(max_spilled_block_capacity, max_dense_word_capacity)` across
    /// active and recycled buffers.
    #[must_use]
    pub fn active_or_spare_caps(&self) -> (usize, usize) {
        let sp = match &self.set.repr {
            HybridRepr::Spilled { blocks, .. } => {
                blocks.capacity().max(self.spare_spilled.capacity())
            }
            _ => self.spare_spilled.capacity(),
        };
        let dn = match &self.set.repr {
            HybridRepr::Dense { words, .. } => words.capacity().max(self.spare_dense.capacity()),
            _ => self.spare_dense.capacity(),
        };
        (sp, dn)
    }
}

/// Reusable `O(1)` dirty-word accumulator for multi-set [`HybridBitSet`] unions (`N20`).
///
/// **Dense-ID requirement**: `WordAcc` sizes its backing `words: Vec<u64>` buffer to
/// `O(max_id / 64)` (`(max_id >> 6) + 1` words) and **must only be used over dense
/// `u32` arena indices** (never arbitrary sparse or hashed `u32` keys).
///
/// Invariant: `words[wi] == 0` for every `wi` not listed in `dirty`, every `w` in
/// `dirty` has `words[w as usize] != 0`, and each `w` appears in `dirty` at most once.
#[derive(Clone, Debug, Default)]
pub struct WordAcc {
    words: Vec<u64>,
    dirty: Vec<u32>,
}

impl WordAcc {
    /// Construct a new empty accumulator with zero heap allocations.
    #[must_use]
    #[inline]
    pub const fn new() -> Self {
        Self {
            words: Vec::new(),
            dirty: Vec::new(),
        }
    }

    /// Zero all dirty word slots in `O(|dirty|)` while retaining buffer capacities.
    #[inline]
    pub fn clear(&mut self) {
        for &w in &self.dirty {
            self.words[w as usize] = 0;
        }
        self.dirty.clear();
    }

    /// Return `true` iff no non-zero words have been accumulated.
    #[must_use]
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.dirty.is_empty()
    }

    /// Union all elements of `src` into this accumulator.
    pub fn or_bitset(&mut self, src: &HybridBitSet) {
        match &src.repr {
            HybridRepr::Inline { len, vals } => {
                for &id in &vals[..*len as usize] {
                    let wi = (id >> 6) as usize;
                    let mask = 1u64 << (id & 63);
                    if wi >= self.words.len() {
                        self.words.resize(wi + 1, 0);
                    }
                    if self.words[wi] == 0 {
                        self.dirty.push(wi as u32);
                    }
                    self.words[wi] |= mask;
                }
            }
            HybridRepr::Spilled { blocks, .. } => {
                if let Some(&(max_w, _)) = blocks.last() {
                    let needed = max_w as usize + 1;
                    if needed > self.words.len() {
                        self.words.resize(needed, 0);
                    }
                }
                for &(w, m) in blocks {
                    if m != 0 {
                        let wi = w as usize;
                        if self.words[wi] == 0 {
                            self.dirty.push(w);
                        }
                        self.words[wi] |= m;
                    }
                }
            }
            HybridRepr::Dense { words, .. } => {
                if words.len() > self.words.len() {
                    self.words.resize(words.len(), 0);
                }
                for (wi, &m) in words.iter().enumerate() {
                    if m != 0 {
                        if self.words[wi] == 0 {
                            self.dirty.push(wi as u32);
                        }
                        self.words[wi] |= m;
                    }
                }
            }
        }
    }

    /// Drain accumulated bits into `dst.set` (picking the canonical `Inline`,
    /// `Spilled`, or `Dense` tier and reusing `dst`'s spare buffers) while
    /// resetting `self` to clean all-zero words in `O(|dirty| log |dirty|)`.
    pub fn drain_into_scratch(&mut self, dst: &mut DeltaScratch) {
        dst.recycle_active_repr();
        if self.is_empty() {
            return;
        }
        self.dirty.sort_unstable();
        let mut total_len = 0u32;
        for &w in &self.dirty {
            total_len += self.words[w as usize].count_ones();
        }
        if total_len <= 4 {
            let mut vals = [0u32; 4];
            let mut out_idx = 0usize;
            for &w in &self.dirty {
                let slot = &mut self.words[w as usize];
                let mut m = *slot;
                *slot = 0;
                let base = w << 6;
                while m != 0 {
                    let tz = m.trailing_zeros();
                    m &= m - 1;
                    vals[out_idx] = base | tz;
                    out_idx += 1;
                }
            }
            self.dirty.clear();
            dst.set.repr = HybridRepr::Inline {
                len: out_idx as u8,
                vals,
            };
            return;
        }
        let Some(&last_w) = self.dirty.last() else {
            return;
        };
        let max_w = last_w as usize;
        if should_upgrade_to_dense_dims(self.dirty.len(), max_w) {
            let mut words = core::mem::take(&mut dst.spare_dense);
            words.clear();
            words.resize(max_w + 1, 0);
            for &w in &self.dirty {
                let wi = w as usize;
                words[wi] = self.words[wi];
                self.words[wi] = 0;
            }
            self.dirty.clear();
            dst.set.repr = HybridRepr::Dense {
                len: total_len,
                words,
            };
        } else {
            let mut blocks = core::mem::take(&mut dst.spare_spilled);
            blocks.clear();
            blocks.reserve(self.dirty.len());
            for &w in &self.dirty {
                let wi = w as usize;
                blocks.push((w, self.words[wi]));
                self.words[wi] = 0;
            }
            self.dirty.clear();
            dst.set.repr = HybridRepr::Spilled {
                len: total_len,
                blocks,
            };
        }
    }

    /// Return `true` iff every underlying 64-bit word slot is `0`.
    #[must_use]
    pub fn all_words_zero(&self) -> bool {
        self.words.iter().all(|&m| m == 0)
    }

    /// Return `(words_capacity, dirty_capacity)` of the internal scratch vectors.
    #[must_use]
    pub fn capacities(&self) -> (usize, usize) {
        (self.words.capacity(), self.dirty.capacity())
    }
}

impl Default for HybridBitSet {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl PartialEq for HybridBitSet {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len() && self.is_subset_of(other)
    }
}

impl Eq for HybridBitSet {}

#[inline]
fn should_upgrade_to_dense_dims(num_blocks: usize, max_w: usize) -> bool {
    num_blocks > SPILLED_MAX_BLOCKS && max_w.saturating_add(1) <= num_blocks.saturating_mul(4)
}

#[inline]
fn should_upgrade_to_dense(blocks: &[(u32, u64)]) -> bool {
    let max_w = blocks.last().map_or(0, |&(w, _)| w as usize);
    should_upgrade_to_dense_dims(blocks.len(), max_w)
}

fn spilled_to_dense(len: u32, blocks: &[(u32, u64)]) -> HybridRepr {
    let word_len = blocks.last().map_or(0, |&(w, _)| w as usize + 1);
    let mut words = vec![0u64; word_len];
    for &(w, m) in blocks {
        words[w as usize] = m;
    }
    HybridRepr::Dense { len, words }
}

#[inline(always)]
fn trim_trailing_zero_words(words: &mut Vec<u64>) {
    while words.last() == Some(&0) {
        words.pop();
    }
}

#[inline(always)]
fn find_word_block(blocks: &[(u32, u64)], w: u32) -> Result<usize, usize> {
    if blocks.len() <= 8 {
        for (i, &(bw, _)) in blocks.iter().enumerate() {
            if bw == w {
                return Ok(i);
            }
            if bw > w {
                return Err(i);
            }
        }
        Err(blocks.len())
    } else {
        blocks.binary_search_by_key(&w, |&(bw, _)| bw)
    }
}

#[inline(always)]
fn mask_at_word(blocks: &[(u32, u64)], idx: &mut usize, w: u32) -> u64 {
    let rem = &blocks[*idx..];
    if rem.is_empty() {
        return 0;
    }
    if rem[0].0 < w {
        if rem.len() <= 8 || (rem.len() > 1 && rem[1].0 >= w) {
            while *idx < blocks.len() && blocks[*idx].0 < w {
                *idx += 1;
            }
        } else {
            *idx += rem.partition_point(|&(bw, _)| bw < w);
        }
    }
    if *idx < blocks.len() && blocks[*idx].0 == w {
        blocks[*idx].1
    } else {
        0
    }
}

fn spill_from_sorted_5(sorted5: [u32; 5]) -> HybridRepr {
    let mut blocks: Vec<(u32, u64)> = Vec::with_capacity(5);
    for id in sorted5 {
        let w = id >> 6;
        let bit = 1u64 << (id & 63);
        if let Some(last) = blocks.last_mut()
            && last.0 == w
        {
            last.1 |= bit;
        } else {
            blocks.push((w, bit));
        }
    }
    HybridRepr::Spilled { len: 5, blocks }
}

fn merge_spilled_blocks(a: &[(u32, u64)], b: &[(u32, u64)]) -> (u32, Vec<(u32, u64)>) {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let mut ia = 0usize;
    let mut ib = 0usize;
    let mut total_len = 0u32;
    while ia < a.len() && ib < b.len() {
        let (wa, ma) = a[ia];
        let (wb, mb) = b[ib];
        if wa < wb {
            total_len += ma.count_ones();
            out.push((wa, ma));
            ia += 1;
        } else if wb < wa {
            total_len += mb.count_ones();
            out.push((wb, mb));
            ib += 1;
        } else {
            let m = ma | mb;
            total_len += m.count_ones();
            out.push((wa, m));
            ia += 1;
            ib += 1;
        }
    }
    for &(wa, ma) in &a[ia..] {
        total_len += ma.count_ones();
        out.push((wa, ma));
    }
    for &(wb, mb) in &b[ib..] {
        total_len += mb.count_ones();
        out.push((wb, mb));
    }
    (total_len, out)
}

impl HybridBitSet {
    /// Construct an empty inline [`HybridBitSet`] (`0` heap allocations).
    #[must_use]
    #[inline]
    pub const fn new() -> Self {
        Self {
            repr: HybridRepr::Inline {
                len: 0,
                vals: [0; 4],
            },
        }
    }

    /// Number of `u32` elements currently stored in the set.
    #[must_use]
    #[inline(always)]
    pub const fn len(&self) -> usize {
        match &self.repr {
            HybridRepr::Inline { len, .. } => *len as usize,
            HybridRepr::Spilled { len, .. } | HybridRepr::Dense { len, .. } => *len as usize,
        }
    }

    /// Return `true` iff the set contains zero elements.
    #[must_use]
    #[inline(always)]
    pub const fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Clear all elements while retaining any spilled or dense heap capacity.
    #[inline]
    pub fn clear(&mut self) {
        match &mut self.repr {
            HybridRepr::Inline { len, .. } => *len = 0,
            HybridRepr::Spilled { len, blocks } => {
                *len = 0;
                blocks.clear();
            }
            HybridRepr::Dense { len, words } => {
                *len = 0;
                words.clear();
            }
        }
    }

    /// Move all elements of `self` into `dst` while resetting `self` to zero-heap
    /// `Inline` and preserving `self`'s active representation tier.
    pub fn drain_into(&mut self, dst: &mut Self) {
        match &mut self.repr {
            HybridRepr::Inline { .. } => {
                *dst = core::mem::take(self);
            }
            HybridRepr::Spilled {
                len: s_len,
                blocks: s_blocks,
            } => {
                if *s_len == 0 {
                    *dst = Self::new();
                    *self = Self::new();
                    return;
                }
                if let HybridRepr::Spilled {
                    len: d_len,
                    blocks: d_blocks,
                } = &mut dst.repr
                    && d_blocks.capacity() >= s_blocks.len()
                {
                    d_blocks.clear();
                    d_blocks.extend_from_slice(s_blocks);
                    *d_len = *s_len;
                    *self = Self::new();
                } else {
                    *dst = core::mem::take(self);
                }
            }
            HybridRepr::Dense {
                len: s_len,
                words: s_words,
            } => {
                if *s_len == 0 {
                    *dst = Self::new();
                    *self = Self::new();
                    return;
                }
                if let HybridRepr::Dense {
                    len: d_len,
                    words: d_words,
                } = &mut dst.repr
                    && d_words.capacity() >= s_words.len()
                {
                    d_words.clear();
                    d_words.extend_from_slice(s_words);
                    *d_len = *s_len;
                    *self = Self::new();
                } else {
                    *dst = core::mem::take(self);
                }
            }
        }
    }

    /// `O(1)` check for sentinel elements `0` or `1` (e.g. `UNKNOWN` or `GLOBAL_THIS`).
    #[must_use]
    #[inline(always)]
    pub fn contains_unknown_or_global(&self) -> bool {
        match &self.repr {
            HybridRepr::Inline { len, vals } => *len > 0 && vals[0] <= 1,
            HybridRepr::Spilled { blocks, .. } => blocks
                .first()
                .is_some_and(|&(w, m)| w == 0 && (m & 0b11) != 0),
            HybridRepr::Dense { words, .. } => words.first().is_some_and(|&m| (m & 0b11) != 0),
        }
    }

    /// Return `true` iff `id` is present in the set.
    #[must_use]
    #[inline]
    pub fn contains(&self, id: u32) -> bool {
        match &self.repr {
            HybridRepr::Inline { len, vals } => vals[..*len as usize].contains(&id),
            HybridRepr::Spilled { blocks, .. } => {
                let w = id >> 6;
                let bit = 1u64 << (id & 63);
                find_word_block(blocks, w).is_ok_and(|idx| (blocks[idx].1 & bit) != 0)
            }
            HybridRepr::Dense { words, .. } => {
                let wi = (id >> 6) as usize;
                words
                    .get(wi)
                    .is_some_and(|&m| (m & (1u64 << (id & 63))) != 0)
            }
        }
    }

    /// Insert `id` into the set, returning `true` iff `id` was newly added.
    pub fn insert(&mut self, id: u32) -> bool {
        match &mut self.repr {
            HybridRepr::Inline { len, vals } => {
                let n = *len as usize;
                let mut pos = 0usize;
                while pos < n && vals[pos] < id {
                    pos += 1;
                }
                if pos < n && vals[pos] == id {
                    return false;
                }
                if n < 4 {
                    let mut i = n;
                    while i > pos {
                        vals[i] = vals[i - 1];
                        i -= 1;
                    }
                    vals[pos] = id;
                    *len += 1;
                    return true;
                }
                let mut sorted5 = [0u32; 5];
                sorted5[..pos].copy_from_slice(&vals[..pos]);
                sorted5[pos] = id;
                sorted5[pos + 1..].copy_from_slice(&vals[pos..4]);
                self.repr = spill_from_sorted_5(sorted5);
                true
            }
            HybridRepr::Spilled { len, blocks } => {
                let w = id >> 6;
                let bit = 1u64 << (id & 63);
                match find_word_block(blocks, w) {
                    Ok(idx) => {
                        if (blocks[idx].1 & bit) != 0 {
                            return false;
                        }
                        blocks[idx].1 |= bit;
                        *len += 1;
                        true
                    }
                    Err(idx) => {
                        blocks.insert(idx, (w, bit));
                        *len += 1;
                        if should_upgrade_to_dense(blocks) {
                            self.repr = spilled_to_dense(*len, blocks);
                        }
                        true
                    }
                }
            }
            HybridRepr::Dense { len, words } => {
                let wi = (id >> 6) as usize;
                let bit = 1u64 << (id & 63);
                if wi >= words.len() {
                    words.resize(wi + 1, 0);
                    words[wi] = bit;
                    *len += 1;
                    return true;
                }
                if (words[wi] & bit) != 0 {
                    return false;
                }
                words[wi] |= bit;
                *len += 1;
                true
            }
        }
    }

    /// Remove `id` from the set, returning `true` iff `id` was present.
    pub fn remove(&mut self, id: u32) -> bool {
        match &mut self.repr {
            HybridRepr::Inline { len, vals } => {
                let n = *len as usize;
                let Some(pos) = vals[..n].iter().position(|&v| v == id) else {
                    return false;
                };
                for i in pos..(n - 1) {
                    vals[i] = vals[i + 1];
                }
                vals[n - 1] = 0;
                *len -= 1;
                true
            }
            HybridRepr::Spilled { len, blocks } => {
                let w = id >> 6;
                let bit = 1u64 << (id & 63);
                let Ok(idx) = find_word_block(blocks, w) else {
                    return false;
                };
                if (blocks[idx].1 & bit) == 0 {
                    return false;
                }
                blocks[idx].1 &= !bit;
                *len -= 1;
                if blocks[idx].1 == 0 {
                    blocks.remove(idx);
                }
                true
            }
            HybridRepr::Dense { len, words } => {
                let wi = (id >> 6) as usize;
                let bit = 1u64 << (id & 63);
                let Some(slot) = words.get_mut(wi) else {
                    return false;
                };
                if (*slot & bit) == 0 {
                    return false;
                }
                *slot &= !bit;
                let became_zero = *slot == 0;
                *len -= 1;
                if became_zero && wi + 1 == words.len() {
                    trim_trailing_zero_words(words);
                }
                true
            }
        }
    }

    /// Pop and return the smallest `u32` element in ascending order (`None` if empty).
    pub fn pop_first(&mut self) -> Option<u32> {
        match &mut self.repr {
            HybridRepr::Inline { len, vals } => {
                let n = *len as usize;
                if n == 0 {
                    return None;
                }
                let first = vals[0];
                for i in 0..(n - 1) {
                    vals[i] = vals[i + 1];
                }
                vals[n - 1] = 0;
                *len -= 1;
                Some(first)
            }
            HybridRepr::Spilled { len, blocks } => {
                let &(w, m) = blocks.first()?;
                let tz = m.trailing_zeros();
                let id = (w << 6) | tz;
                let new_m = m & (m - 1);
                *len -= 1;
                if new_m == 0 {
                    blocks.remove(0);
                } else {
                    blocks[0].1 = new_m;
                }
                Some(id)
            }
            HybridRepr::Dense { len, words } => {
                let (wi, slot) = words.iter_mut().enumerate().find(|&(_, &mut m)| m != 0)?;
                let tz = slot.trailing_zeros();
                *slot &= *slot - 1;
                let became_zero = *slot == 0;
                *len -= 1;
                if became_zero && wi + 1 == words.len() {
                    trim_trailing_zero_words(words);
                }
                Some(((wi as u32) << 6) | tz)
            }
        }
    }

    /// Union all elements of `other` into `self`, returning the number of newly added IDs.
    pub fn union_with(&mut self, other: &Self) -> usize {
        if other.is_empty() {
            return 0;
        }
        if let HybridRepr::Inline { len, vals } = &other.repr {
            let mut added = 0usize;
            for &id in &vals[..*len as usize] {
                if self.insert(id) {
                    added += 1;
                }
            }
            return added;
        }
        if self.is_empty() {
            match (&mut self.repr, &other.repr) {
                (
                    HybridRepr::Dense {
                        len: s_len,
                        words: s_words,
                    },
                    HybridRepr::Dense {
                        len: o_len,
                        words: o_words,
                    },
                ) => {
                    s_words.clear();
                    s_words.extend_from_slice(o_words);
                    *s_len = *o_len;
                    return *o_len as usize;
                }
                (
                    HybridRepr::Dense {
                        len: s_len,
                        words: s_words,
                    },
                    HybridRepr::Spilled {
                        len: o_len,
                        blocks: o_blocks,
                    },
                ) if should_upgrade_to_dense(o_blocks) => {
                    let needed = o_blocks.last().map_or(0, |&(w, _)| w as usize + 1);
                    if s_words.capacity() >= needed {
                        s_words.clear();
                        s_words.resize(needed, 0);
                        for &(w, m) in o_blocks {
                            s_words[w as usize] = m;
                        }
                        *s_len = *o_len;
                        return *o_len as usize;
                    }
                }
                (
                    HybridRepr::Spilled {
                        len: s_len,
                        blocks: s_blocks,
                    },
                    HybridRepr::Spilled {
                        len: o_len,
                        blocks: o_blocks,
                    },
                ) => {
                    s_blocks.clear();
                    s_blocks.extend_from_slice(o_blocks);
                    *s_len = *o_len;
                    if should_upgrade_to_dense(s_blocks) {
                        self.repr = spilled_to_dense(*s_len, s_blocks);
                    }
                    return *o_len as usize;
                }
                _ => {}
            }
            *self = other.clone();
            return other.len();
        }

        match (&mut self.repr, &other.repr) {
            (_, HybridRepr::Inline { len, vals }) => {
                let mut added = 0usize;
                for &id in &vals[..*len as usize] {
                    if self.insert(id) {
                        added += 1;
                    }
                }
                added
            }
            (
                HybridRepr::Dense {
                    len: s_len,
                    words: s_words,
                },
                HybridRepr::Dense { words: o_words, .. },
            ) => {
                if o_words.len() > s_words.len() {
                    s_words.resize(o_words.len(), 0);
                }
                let mut added = 0u32;
                for (sw, &ow) in s_words.iter_mut().zip(o_words.iter()) {
                    let newly = ow & !*sw;
                    if newly != 0 {
                        *sw |= ow;
                        added += newly.count_ones();
                    }
                }
                *s_len += added;
                added as usize
            }
            (
                HybridRepr::Dense {
                    len: s_len,
                    words: s_words,
                },
                HybridRepr::Spilled {
                    blocks: o_blocks, ..
                },
            ) => {
                let needed = o_blocks.last().map_or(0, |&(w, _)| w as usize + 1);
                if needed > s_words.len() {
                    s_words.resize(needed, 0);
                }
                let mut added = 0u32;
                for &(ow, om) in o_blocks {
                    let sw = &mut s_words[ow as usize];
                    let newly = om & !*sw;
                    if newly != 0 {
                        *sw |= om;
                        added += newly.count_ones();
                    }
                }
                *s_len += added;
                added as usize
            }
            (
                HybridRepr::Inline {
                    len: s_len,
                    vals: s_vals,
                },
                HybridRepr::Dense {
                    len: o_len,
                    words: o_words,
                },
            ) => {
                let inline_n = *s_len as usize;
                let saved = *s_vals;
                self.repr = HybridRepr::Dense {
                    len: *o_len,
                    words: o_words.clone(),
                };
                for &v in &saved[..inline_n] {
                    self.insert(v);
                }
                self.len() - inline_n
            }
            (
                HybridRepr::Spilled {
                    len: s_len,
                    blocks: s_blocks,
                },
                HybridRepr::Dense {
                    len: o_len,
                    words: o_words,
                },
            ) => {
                let prev_len = *s_len as usize;
                let s_needed = s_blocks.last().map_or(0, |&(w, _)| w as usize + 1);
                let word_len = o_words.len().max(s_needed);
                let mut words = Vec::with_capacity(word_len);
                words.extend_from_slice(o_words);
                if word_len > words.len() {
                    words.resize(word_len, 0);
                }
                let mut total_len = *o_len;
                for &(sw, sm) in s_blocks.iter() {
                    let slot = &mut words[sw as usize];
                    total_len += (sm & !*slot).count_ones();
                    *slot |= sm;
                }
                self.repr = HybridRepr::Dense {
                    len: total_len,
                    words,
                };
                (total_len as usize) - prev_len
            }
            (
                HybridRepr::Spilled {
                    len: s_len,
                    blocks: s_blocks,
                },
                HybridRepr::Spilled {
                    blocks: o_blocks, ..
                },
            ) => {
                let mut is = 0usize;
                let mut added_bits = 0u32;
                let mut new_words = 0usize;
                for &(ow, om) in o_blocks {
                    while is < s_blocks.len() && s_blocks[is].0 < ow {
                        is += 1;
                    }
                    if is < s_blocks.len() && s_blocks[is].0 == ow {
                        added_bits += (om & !s_blocks[is].1).count_ones();
                        is += 1;
                    } else {
                        added_bits += om.count_ones();
                        new_words += 1;
                    }
                }
                if added_bits == 0 {
                    return 0;
                }
                if new_words == 0 {
                    let mut is = 0usize;
                    for &(ow, om) in o_blocks {
                        while s_blocks[is].0 < ow {
                            is += 1;
                        }
                        s_blocks[is].1 |= om;
                        is += 1;
                    }
                    *s_len += added_bits;
                    return added_bits as usize;
                }
                let old_s_len = s_blocks.len();
                let new_s_len = old_s_len + new_words;
                let max_w = s_blocks
                    .last()
                    .map_or(0, |&(w, _)| w)
                    .max(o_blocks.last().map_or(0, |&(w, _)| w))
                    as usize;
                if should_upgrade_to_dense_dims(new_s_len, max_w) {
                    let mut words = vec![0u64; max_w + 1];
                    for &(w, m) in s_blocks.iter() {
                        words[w as usize] = m;
                    }
                    for &(w, m) in o_blocks {
                        words[w as usize] |= m;
                    }
                    let new_total = *s_len + added_bits;
                    self.repr = HybridRepr::Dense {
                        len: new_total,
                        words,
                    };
                    return added_bits as usize;
                }
                s_blocks.resize(new_s_len, (0, 0));
                let mut ia = old_s_len;
                let mut ib = o_blocks.len();
                let mut out = new_s_len;
                while ia > 0 && ib > 0 {
                    let (wa, ma) = s_blocks[ia - 1];
                    let (wb, mb) = o_blocks[ib - 1];
                    out -= 1;
                    if wa > wb {
                        s_blocks[out] = (wa, ma);
                        ia -= 1;
                    } else if wb > wa {
                        s_blocks[out] = (wb, mb);
                        ib -= 1;
                    } else {
                        s_blocks[out] = (wa, ma | mb);
                        ia -= 1;
                        ib -= 1;
                    }
                }
                while ib > 0 {
                    out -= 1;
                    ib -= 1;
                    s_blocks[out] = o_blocks[ib];
                }
                debug_assert_eq!(out, ia);
                *s_len += added_bits;
                added_bits as usize
            }
            (
                HybridRepr::Inline {
                    len: s_len,
                    vals: s_vals,
                },
                HybridRepr::Spilled {
                    len: o_len,
                    blocks: o_blocks,
                },
            ) => {
                let inline_n = *s_len as usize;
                let saved = *s_vals;
                let mut blocks = Vec::with_capacity(o_blocks.len() + inline_n);
                blocks.extend_from_slice(o_blocks);
                self.repr = HybridRepr::Spilled {
                    len: *o_len,
                    blocks,
                };
                for &v in &saved[..inline_n] {
                    self.insert(v);
                }
                if let HybridRepr::Spilled { len, blocks } = &self.repr
                    && should_upgrade_to_dense(blocks)
                {
                    self.repr = spilled_to_dense(*len, blocks);
                }
                self.len() - inline_n
            }
        }
    }

    /// Propagate `src` into `(anchors, delta)` (`anchors' = anchors ∪ src`,
    /// `delta' = delta ∪ (src \ anchors)`) in a single pass without allocating
    /// a temporary diff set, returning `|src \ anchors|`.
    pub fn propagate_into(src: &Self, anchors: &mut Self, delta: &mut Self) -> usize {
        if src.is_empty() {
            return 0;
        }
        if let HybridRepr::Inline { len, vals } = &src.repr {
            let mut added = 0usize;
            for &id in &vals[..*len as usize] {
                if anchors.insert(id) {
                    delta.insert(id);
                    added += 1;
                }
            }
            return added;
        }
        if anchors.is_empty() {
            let added = anchors.union_with(src);
            delta.union_with(src);
            return added;
        }

        match (&mut anchors.repr, &src.repr) {
            (
                HybridRepr::Dense {
                    len: a_len,
                    words: a_words,
                },
                HybridRepr::Spilled {
                    blocks: s_blocks, ..
                },
            ) => {
                let max_w = s_blocks.last().map_or(0, |&(w, _)| w as usize);
                let hint_cap = s_blocks.len();
                let mut added = 0u32;
                let mut del_idx = 0usize;
                let mut extra_blocks: Vec<(u32, u64)> = Vec::new();
                for &(w, sm) in s_blocks {
                    let wi = w as usize;
                    let cur_aw = a_words.get(wi).copied().unwrap_or(0);
                    let newly = sm & !cur_aw;
                    if newly != 0 {
                        if max_w >= a_words.len() {
                            a_words.resize(max_w + 1, 0);
                        }
                        a_words[wi] |= newly;
                        added += newly.count_ones();
                        delta.apply_diff_word(w, newly, hint_cap, &mut del_idx, &mut extra_blocks);
                    }
                }
                if added != 0 {
                    trim_trailing_zero_words(a_words);
                    *a_len += added;
                    delta.finish_extra_blocks(&extra_blocks);
                }
                added as usize
            }
            (
                HybridRepr::Dense {
                    len: a_len,
                    words: a_words,
                },
                HybridRepr::Dense { words: s_words, .. },
            ) => {
                let max_len = s_words.len();
                let hint_cap = max_len.min(SPILLED_MAX_BLOCKS + 1);
                let mut added = 0u32;
                let mut del_idx = 0usize;
                let mut extra_blocks: Vec<(u32, u64)> = Vec::new();
                for (wi, &sw) in s_words.iter().enumerate() {
                    if sw == 0 {
                        continue;
                    }
                    let cur_aw = a_words.get(wi).copied().unwrap_or(0);
                    let newly = sw & !cur_aw;
                    if newly != 0 {
                        if max_len > a_words.len() {
                            a_words.resize(max_len, 0);
                        }
                        a_words[wi] |= newly;
                        added += newly.count_ones();
                        delta.apply_diff_word(
                            wi as u32,
                            newly,
                            hint_cap,
                            &mut del_idx,
                            &mut extra_blocks,
                        );
                    }
                }
                if added != 0 {
                    trim_trailing_zero_words(a_words);
                    *a_len += added;
                    delta.finish_extra_blocks(&extra_blocks);
                }
                added as usize
            }
            (
                HybridRepr::Spilled {
                    len: a_len,
                    blocks: a_blocks,
                },
                HybridRepr::Spilled {
                    blocks: s_blocks, ..
                },
            ) => {
                let mut ia = 0usize;
                let mut added_bits = 0u32;
                let mut new_words = 0usize;
                let mut del_idx = 0usize;
                let mut extra_blocks: Vec<(u32, u64)> = Vec::new();
                let hint_cap = s_blocks.len();
                for &(sw, sm) in s_blocks {
                    while ia < a_blocks.len() && a_blocks[ia].0 < sw {
                        ia += 1;
                    }
                    let newly = if ia < a_blocks.len() && a_blocks[ia].0 == sw {
                        let diff = sm & !a_blocks[ia].1;
                        ia += 1;
                        diff
                    } else {
                        new_words += 1;
                        sm
                    };
                    if newly != 0 {
                        added_bits += newly.count_ones();
                        delta.apply_diff_word(sw, newly, hint_cap, &mut del_idx, &mut extra_blocks);
                    }
                }
                if added_bits == 0 {
                    return 0;
                }
                delta.finish_extra_blocks(&extra_blocks);
                if new_words == 0 {
                    let mut ia = 0usize;
                    for &(sw, sm) in s_blocks {
                        while a_blocks[ia].0 < sw {
                            ia += 1;
                        }
                        a_blocks[ia].1 |= sm;
                        ia += 1;
                    }
                    *a_len += added_bits;
                    return added_bits as usize;
                }
                let old_a_len = a_blocks.len();
                let new_a_len = old_a_len + new_words;
                let max_w = a_blocks
                    .last()
                    .map_or(0, |&(w, _)| w)
                    .max(s_blocks.last().map_or(0, |&(w, _)| w))
                    as usize;
                if should_upgrade_to_dense_dims(new_a_len, max_w) {
                    let mut words = vec![0u64; max_w + 1];
                    for &(w, m) in a_blocks.iter() {
                        words[w as usize] = m;
                    }
                    for &(w, m) in s_blocks {
                        words[w as usize] |= m;
                    }
                    let new_total = *a_len + added_bits;
                    anchors.repr = HybridRepr::Dense {
                        len: new_total,
                        words,
                    };
                    return added_bits as usize;
                }
                a_blocks.resize(new_a_len, (0, 0));
                let mut ja = old_a_len;
                let mut jb = s_blocks.len();
                let mut out = new_a_len;
                while ja > 0 && jb > 0 {
                    let (wa, ma) = a_blocks[ja - 1];
                    let (wb, mb) = s_blocks[jb - 1];
                    out -= 1;
                    if wa > wb {
                        a_blocks[out] = (wa, ma);
                        ja -= 1;
                    } else if wb > wa {
                        a_blocks[out] = (wb, mb);
                        jb -= 1;
                    } else {
                        a_blocks[out] = (wa, ma | mb);
                        ja -= 1;
                        jb -= 1;
                    }
                }
                while jb > 0 {
                    out -= 1;
                    jb -= 1;
                    a_blocks[out] = s_blocks[jb];
                }
                debug_assert_eq!(out, ja);
                *a_len += added_bits;
                added_bits as usize
            }
            _ => {
                let mut a_idx = 0usize;
                let mut del_idx = 0usize;
                let mut extra_blocks: Vec<(u32, u64)> = Vec::new();
                let mut added_bits = 0u32;
                match &src.repr {
                    HybridRepr::Inline { .. } => unreachable!(),
                    HybridRepr::Spilled {
                        blocks: s_blocks, ..
                    } => {
                        let hint_cap = s_blocks.len();
                        for &(w, sm) in s_blocks {
                            let newly = sm & !anchors.settled_mask_at(&mut a_idx, w);
                            if newly != 0 {
                                added_bits += newly.count_ones();
                                delta.apply_diff_word(
                                    w,
                                    newly,
                                    hint_cap,
                                    &mut del_idx,
                                    &mut extra_blocks,
                                );
                            }
                        }
                    }
                    HybridRepr::Dense { words: s_words, .. } => {
                        let hint_cap = s_words.len().min(SPILLED_MAX_BLOCKS + 1);
                        for (wi, &sw) in s_words.iter().enumerate() {
                            if sw == 0 {
                                continue;
                            }
                            let w = wi as u32;
                            let newly = sw & !anchors.settled_mask_at(&mut a_idx, w);
                            if newly != 0 {
                                added_bits += newly.count_ones();
                                delta.apply_diff_word(
                                    w,
                                    newly,
                                    hint_cap,
                                    &mut del_idx,
                                    &mut extra_blocks,
                                );
                            }
                        }
                    }
                }
                if added_bits == 0 {
                    return 0;
                }
                delta.finish_extra_blocks(&extra_blocks);
                anchors.union_with(src);
                added_bits as usize
            }
        }
    }

    /// Return `true` iff `self ∩ other` is non-empty (`O(min_words)` with zero allocation).
    #[must_use]
    pub fn intersects(&self, other: &Self) -> bool {
        if self.is_empty() || other.is_empty() {
            return false;
        }
        match (&self.repr, &other.repr) {
            (
                HybridRepr::Inline {
                    len: al,
                    vals: a_vals,
                },
                HybridRepr::Inline {
                    len: bl,
                    vals: b_vals,
                },
            ) => {
                let (mut i, mut j) = (0usize, 0usize);
                let (an, bn) = (*al as usize, *bl as usize);
                while i < an && j < bn {
                    if a_vals[i] == b_vals[j] {
                        return true;
                    } else if a_vals[i] < b_vals[j] {
                        i += 1;
                    } else {
                        j += 1;
                    }
                }
                false
            }
            (HybridRepr::Inline { len, vals }, _) => {
                vals[..*len as usize].iter().any(|&v| other.contains(v))
            }
            (_, HybridRepr::Inline { len, vals }) => {
                vals[..*len as usize].iter().any(|&v| self.contains(v))
            }
            (HybridRepr::Dense { words: aw, .. }, HybridRepr::Dense { words: bw, .. }) => {
                aw.iter().zip(bw.iter()).any(|(&a, &b)| (a & b) != 0)
            }
            (HybridRepr::Spilled { blocks, .. }, HybridRepr::Dense { words, .. })
            | (HybridRepr::Dense { words, .. }, HybridRepr::Spilled { blocks, .. }) => {
                for &(w, m) in blocks {
                    let Some(&dw) = words.get(w as usize) else {
                        break;
                    };
                    if (m & dw) != 0 {
                        return true;
                    }
                }
                false
            }
            (HybridRepr::Spilled { blocks: ab, .. }, HybridRepr::Spilled { blocks: bb, .. }) => {
                let (small, large) = if ab.len() <= bb.len() {
                    (ab.as_slice(), bb.as_slice())
                } else {
                    (bb.as_slice(), ab.as_slice())
                };
                let mut l_idx = 0usize;
                for &(sw, sm) in small {
                    if l_idx >= large.len() {
                        break;
                    }
                    if (sm & mask_at_word(large, &mut l_idx, sw)) != 0 {
                        return true;
                    }
                }
                false
            }
        }
    }

    /// Return `true` iff `(self ∩ other) \ {excl}` is non-empty (`O(min_words)` with zero allocation).
    #[must_use]
    pub fn intersects_except(&self, other: &Self, excl: u32) -> bool {
        if self.is_empty() || other.is_empty() {
            return false;
        }
        match (&self.repr, &other.repr) {
            (HybridRepr::Inline { len, vals }, _) => vals[..*len as usize]
                .iter()
                .any(|&v| v != excl && other.contains(v)),
            (_, HybridRepr::Inline { len, vals }) => vals[..*len as usize]
                .iter()
                .any(|&v| v != excl && self.contains(v)),
            (HybridRepr::Dense { words: aw, .. }, HybridRepr::Dense { words: bw, .. }) => {
                let excl_wi = (excl >> 6) as usize;
                let excl_bit = 1u64 << (excl & 63);
                for (wi, (&a, &b)) in aw.iter().zip(bw.iter()).enumerate() {
                    let mut m = a & b;
                    if wi == excl_wi {
                        m &= !excl_bit;
                    }
                    if m != 0 {
                        return true;
                    }
                }
                false
            }
            (HybridRepr::Spilled { blocks, .. }, HybridRepr::Dense { words, .. })
            | (HybridRepr::Dense { words, .. }, HybridRepr::Spilled { blocks, .. }) => {
                let excl_w = excl >> 6;
                let excl_bit = 1u64 << (excl & 63);
                for &(w, sm) in blocks {
                    let Some(&dw) = words.get(w as usize) else {
                        break;
                    };
                    let mut m = sm & dw;
                    if w == excl_w {
                        m &= !excl_bit;
                    }
                    if m != 0 {
                        return true;
                    }
                }
                false
            }
            (HybridRepr::Spilled { blocks: ab, .. }, HybridRepr::Spilled { blocks: bb, .. }) => {
                let (small, large) = if ab.len() <= bb.len() {
                    (ab.as_slice(), bb.as_slice())
                } else {
                    (bb.as_slice(), ab.as_slice())
                };
                let excl_w = excl >> 6;
                let excl_bit = 1u64 << (excl & 63);
                let mut l_idx = 0usize;
                for &(sw, sm) in small {
                    if l_idx >= large.len() {
                        break;
                    }
                    let mut m = sm & mask_at_word(large, &mut l_idx, sw);
                    if sw == excl_w {
                        m &= !excl_bit;
                    }
                    if m != 0 {
                        return true;
                    }
                }
                false
            }
        }
    }

    /// Return `true` iff `self ⊆ superset` (`O(self_words)` with zero allocation).
    #[must_use]
    pub fn is_subset_of(&self, superset: &Self) -> bool {
        if self.len() > superset.len() {
            return false;
        }
        if self.is_empty() {
            return true;
        }
        match (&self.repr, &superset.repr) {
            (HybridRepr::Inline { len, vals }, _) => {
                vals[..*len as usize].iter().all(|&v| superset.contains(v))
            }
            (_, HybridRepr::Inline { .. }) => self.iter().all(|v| superset.contains(v)),
            (HybridRepr::Dense { words: sw, .. }, HybridRepr::Dense { words: sup_w, .. }) => {
                if sw.len() > sup_w.len() {
                    return false;
                }
                sw.iter().zip(sup_w.iter()).all(|(&a, &b)| (a & !b) == 0)
            }
            (HybridRepr::Spilled { blocks: sb, .. }, HybridRepr::Dense { words: sup_w, .. }) => {
                if sb.last().is_some_and(|&(lw, _)| lw as usize >= sup_w.len()) {
                    return false;
                }
                sb.iter().all(|&(w, m)| (m & !sup_w[w as usize]) == 0)
            }
            (HybridRepr::Dense { words: sw, .. }, HybridRepr::Spilled { blocks: sup_b, .. }) => {
                let mut sup_idx = 0usize;
                for (wi, &m) in sw.iter().enumerate() {
                    if m == 0 {
                        continue;
                    }
                    if sup_idx >= sup_b.len() {
                        return false;
                    }
                    let sup_m = mask_at_word(sup_b, &mut sup_idx, wi as u32);
                    if (m & !sup_m) != 0 {
                        return false;
                    }
                }
                true
            }
            (HybridRepr::Spilled { blocks: sb, .. }, HybridRepr::Spilled { blocks: sup_b, .. }) => {
                if sb.len() > sup_b.len() {
                    return false;
                }
                let mut sup_idx = 0usize;
                for &(sw, sm) in sb {
                    if sup_idx >= sup_b.len() {
                        return false;
                    }
                    let sup_m = mask_at_word(sup_b, &mut sup_idx, sw);
                    if (sm & !sup_m) != 0 {
                        return false;
                    }
                }
                true
            }
        }
    }

    /// Visit every `id ∈ self ∩ other` in strictly ascending `u32` order with
    /// zero heap allocation, stopping immediately and returning `true` as soon
    /// as `f(id)` returns `true` (`false` if exhausted; `N20`).
    pub fn for_each_intersection_until(
        &self,
        other: &Self,
        mut f: impl FnMut(u32) -> bool,
    ) -> bool {
        if self.is_empty() || other.is_empty() {
            return false;
        }
        match (&self.repr, &other.repr) {
            (
                HybridRepr::Inline {
                    len: al,
                    vals: a_vals,
                },
                HybridRepr::Inline {
                    len: bl,
                    vals: b_vals,
                },
            ) => {
                let (mut i, mut j) = (0usize, 0usize);
                let (an, bn) = (*al as usize, *bl as usize);
                while i < an && j < bn {
                    if a_vals[i] == b_vals[j] {
                        if f(a_vals[i]) {
                            return true;
                        }
                        i += 1;
                        j += 1;
                    } else if a_vals[i] < b_vals[j] {
                        i += 1;
                    } else {
                        j += 1;
                    }
                }
            }
            (HybridRepr::Inline { len, vals }, _) => {
                for &v in &vals[..*len as usize] {
                    if other.contains(v) && f(v) {
                        return true;
                    }
                }
            }
            (_, HybridRepr::Inline { len, vals }) => {
                for &v in &vals[..*len as usize] {
                    if self.contains(v) && f(v) {
                        return true;
                    }
                }
            }
            (HybridRepr::Dense { words: aw, .. }, HybridRepr::Dense { words: bw, .. }) => {
                for (wi, (&a, &b)) in aw.iter().zip(bw.iter()).enumerate() {
                    let mut m = a & b;
                    if m != 0 {
                        let base = (wi as u32) << 6;
                        while m != 0 {
                            let tz = m.trailing_zeros();
                            m &= m - 1;
                            if f(base | tz) {
                                return true;
                            }
                        }
                    }
                }
            }
            (HybridRepr::Spilled { blocks, .. }, HybridRepr::Dense { words, .. })
            | (HybridRepr::Dense { words, .. }, HybridRepr::Spilled { blocks, .. }) => {
                for &(w, sm) in blocks {
                    let Some(&dw) = words.get(w as usize) else {
                        break;
                    };
                    let mut m = sm & dw;
                    if m != 0 {
                        let base = w << 6;
                        while m != 0 {
                            let tz = m.trailing_zeros();
                            m &= m - 1;
                            if f(base | tz) {
                                return true;
                            }
                        }
                    }
                }
            }
            (HybridRepr::Spilled { blocks: ab, .. }, HybridRepr::Spilled { blocks: bb, .. }) => {
                let (small, large) = if ab.len() <= bb.len() {
                    (ab.as_slice(), bb.as_slice())
                } else {
                    (bb.as_slice(), ab.as_slice())
                };
                let mut l_idx = 0usize;
                for &(sw, sm) in small {
                    if l_idx >= large.len() {
                        break;
                    }
                    let mut m = sm & mask_at_word(large, &mut l_idx, sw);
                    if m != 0 {
                        let base = sw << 6;
                        while m != 0 {
                            let tz = m.trailing_zeros();
                            m &= m - 1;
                            if f(base | tz) {
                                return true;
                            }
                        }
                    }
                }
            }
        }
        false
    }

    /// Visit every `id ∈ self ∩ other` in strictly ascending `u32` order with
    /// zero heap allocation (`N20`).
    #[inline]
    pub fn for_each_intersection(&self, other: &Self, mut f: impl FnMut(u32)) {
        let _ = self.for_each_intersection_until(other, |v| {
            f(v);
            false
        });
    }

    #[inline(always)]
    fn settled_mask_at(&self, sp_idx: &mut usize, w: u32) -> u64 {
        match &self.repr {
            HybridRepr::Inline { len, vals } => {
                let mut sm = 0u64;
                for &v in &vals[..*len as usize] {
                    if (v >> 6) == w {
                        sm |= 1u64 << (v & 63);
                    }
                }
                sm
            }
            HybridRepr::Spilled { blocks, .. } => mask_at_word(blocks, sp_idx, w),
            HybridRepr::Dense { words, .. } => words.get(w as usize).copied().unwrap_or(0),
        }
    }

    fn apply_diff_word(
        &mut self,
        w: u32,
        mut cand: u64,
        src_hint_cap: usize,
        del_idx: &mut usize,
        extra_blocks: &mut Vec<(u32, u64)>,
    ) -> usize {
        match &mut self.repr {
            HybridRepr::Inline {
                len: d_len,
                vals: d_vals,
            } => {
                let dn = *d_len as usize;
                for &v in &d_vals[..dn] {
                    if (v >> 6) == w {
                        cand &= !(1u64 << (v & 63));
                    }
                }
                if cand == 0 {
                    return 0;
                }
                let c_ones = cand.count_ones() as usize;
                if dn + c_ones <= 4 {
                    let mut m = cand;
                    while m != 0 {
                        let tz = m.trailing_zeros();
                        m &= m - 1;
                        self.insert((w << 6) | tz);
                    }
                    c_ones
                } else {
                    let mut blocks: Vec<(u32, u64)> = Vec::with_capacity(src_hint_cap + dn);
                    for &v in &d_vals[..dn] {
                        let vw = v >> 6;
                        let vbit = 1u64 << (v & 63);
                        if let Some(last) = blocks.last_mut()
                            && last.0 == vw
                        {
                            last.1 |= vbit;
                        } else {
                            blocks.push((vw, vbit));
                        }
                    }
                    match find_word_block(&blocks, w) {
                        Ok(idx) => blocks[idx].1 |= cand,
                        Err(idx) => blocks.insert(idx, (w, cand)),
                    }
                    let new_total = (dn + c_ones) as u32;
                    if should_upgrade_to_dense(&blocks) {
                        self.repr = spilled_to_dense(new_total, &blocks);
                    } else {
                        self.repr = HybridRepr::Spilled {
                            len: new_total,
                            blocks,
                        };
                    }
                    c_ones
                }
            }
            HybridRepr::Spilled {
                len: d_len,
                blocks: d_blocks,
            } => {
                if d_blocks.last().is_none_or(|&(lw, _)| w > lw) {
                    let n_new = cand.count_ones();
                    d_blocks.push((w, cand));
                    *d_len += n_new;
                    *del_idx = d_blocks.len();
                    if extra_blocks.is_empty() && should_upgrade_to_dense(d_blocks) {
                        self.repr = spilled_to_dense(*d_len, d_blocks);
                    }
                    n_new as usize
                } else {
                    let cur_d_mask = mask_at_word(d_blocks, del_idx, w);
                    let truly_new = cand & !cur_d_mask;
                    if truly_new == 0 {
                        return 0;
                    }
                    let n_new = truly_new.count_ones();
                    if *del_idx < d_blocks.len() && d_blocks[*del_idx].0 == w {
                        d_blocks[*del_idx].1 |= truly_new;
                        *d_len += n_new;
                    } else if d_blocks.len() <= 16 {
                        d_blocks.insert(*del_idx, (w, truly_new));
                        *del_idx += 1;
                        *d_len += n_new;
                    } else {
                        extra_blocks.push((w, truly_new));
                    }
                    n_new as usize
                }
            }
            HybridRepr::Dense {
                len: d_len,
                words: d_words,
            } => {
                let wi = w as usize;
                let cur_dw = d_words.get(wi).copied().unwrap_or(0);
                let truly_new = cand & !cur_dw;
                if truly_new == 0 {
                    return 0;
                }
                if wi >= d_words.len() {
                    d_words.resize(wi + 1, 0);
                }
                let n_new = truly_new.count_ones();
                d_words[wi] |= truly_new;
                *d_len += n_new;
                n_new as usize
            }
        }
    }

    /// Bulk difference-union: inserts `src \ (settled ∪ delta)` into `delta` and
    /// returns the count of newly inserted IDs.
    pub fn union_diff_into(src: &Self, settled: &Self, delta: &mut Self) -> usize {
        if let (
            HybridRepr::Dense { words: s_words, .. },
            HybridRepr::Dense {
                words: set_words, ..
            },
            HybridRepr::Dense {
                len: d_len,
                words: d_words,
            },
        ) = (&src.repr, &settled.repr, &mut delta.repr)
        {
            let mut added = 0u32;
            for (wi, &sw) in s_words.iter().enumerate() {
                if sw == 0 {
                    continue;
                }
                let set_w = set_words.get(wi).copied().unwrap_or(0);
                let cand = sw & !set_w;
                if cand == 0 {
                    continue;
                }
                let cur_dw = d_words.get(wi).copied().unwrap_or(0);
                let truly_new = cand & !cur_dw;
                if truly_new != 0 {
                    if wi >= d_words.len() {
                        d_words.resize(wi + 1, 0);
                    }
                    d_words[wi] |= truly_new;
                    added += truly_new.count_ones();
                }
            }
            *d_len += added;
            return added as usize;
        }

        match &src.repr {
            HybridRepr::Inline { len, vals } => {
                let n = *len as usize;
                if n == 0 {
                    return 0;
                }
                if n == 1 {
                    let id = vals[0];
                    return usize::from(!settled.contains(id) && delta.insert(id));
                }
                let mut added = 0usize;
                for &id in &vals[..n] {
                    if !settled.contains(id) && delta.insert(id) {
                        added += 1;
                    }
                }
                added
            }
            HybridRepr::Spilled {
                blocks: src_blocks, ..
            } => {
                if src_blocks.is_empty() {
                    return 0;
                }
                let mut set_idx = 0usize;
                let mut del_idx = 0usize;
                let mut added = 0usize;
                let mut extra_blocks: Vec<(u32, u64)> = Vec::new();
                for &(w, s_mask) in src_blocks {
                    let cand = s_mask & !settled.settled_mask_at(&mut set_idx, w);
                    if cand == 0 {
                        continue;
                    }
                    added += delta.apply_diff_word(
                        w,
                        cand,
                        src_blocks.len(),
                        &mut del_idx,
                        &mut extra_blocks,
                    );
                }
                delta.finish_extra_blocks(&extra_blocks);
                added
            }
            HybridRepr::Dense {
                words: src_words, ..
            } => {
                if src_words.is_empty() {
                    return 0;
                }
                let mut set_idx = 0usize;
                let mut del_idx = 0usize;
                let mut added = 0usize;
                let mut extra_blocks: Vec<(u32, u64)> = Vec::new();
                let hint_cap = src_words.len().min(SPILLED_MAX_BLOCKS + 1);
                for (wi, &s_mask) in src_words.iter().enumerate() {
                    if s_mask == 0 {
                        continue;
                    }
                    let w = wi as u32;
                    let cand = s_mask & !settled.settled_mask_at(&mut set_idx, w);
                    if cand == 0 {
                        continue;
                    }
                    added +=
                        delta.apply_diff_word(w, cand, hint_cap, &mut del_idx, &mut extra_blocks);
                }
                delta.finish_extra_blocks(&extra_blocks);
                added
            }
        }
    }

    fn finish_extra_blocks(&mut self, extra_blocks: &[(u32, u64)]) {
        if extra_blocks.is_empty() {
            return;
        }
        match &mut self.repr {
            HybridRepr::Spilled { len, blocks } => {
                let (new_len, merged) = merge_spilled_blocks(blocks, extra_blocks);
                if should_upgrade_to_dense(&merged) {
                    self.repr = spilled_to_dense(new_len, &merged);
                } else {
                    *len = new_len;
                    *blocks = merged;
                }
            }
            HybridRepr::Dense { len, words } => {
                let needed = extra_blocks.last().map_or(0, |&(w, _)| w as usize + 1);
                if needed > words.len() {
                    words.resize(needed, 0);
                }
                let mut added = 0u32;
                for &(w, m) in extra_blocks {
                    let slot = &mut words[w as usize];
                    added += (m & !*slot).count_ones();
                    *slot |= m;
                }
                *len += added;
            }
            HybridRepr::Inline { .. } => {}
        }
    }

    /// Iterate all elements in strictly ascending `u32` order (`N20`).
    #[must_use]
    #[inline]
    pub fn iter(&self) -> HybridBitSetIter<'_> {
        let inner = match &self.repr {
            HybridRepr::Inline { len, vals } => {
                HybridBitSetIterInner::Inline(vals[..*len as usize].iter())
            }
            HybridRepr::Spilled { blocks, .. } => HybridBitSetIterInner::Spilled {
                blocks: blocks.iter(),
                cur_base: 0,
                cur_mask: 0,
            },
            HybridRepr::Dense { words, .. } => HybridBitSetIterInner::Dense {
                words: words.iter(),
                next_word_idx: 0,
                cur_base: 0,
                cur_mask: 0,
            },
        };
        HybridBitSetIter(inner)
    }

    /// Visit all elements in strictly descending `u32` order (`N20` LIFO stack push helper).
    #[inline]
    pub fn for_each_rev(&self, mut f: impl FnMut(u32)) {
        match &self.repr {
            HybridRepr::Inline { len, vals } => {
                for &v in vals[..*len as usize].iter().rev() {
                    f(v);
                }
            }
            HybridRepr::Spilled { blocks, .. } => {
                for &(w, mut m) in blocks.iter().rev() {
                    let base = w << 6;
                    while m != 0 {
                        let bit = 63 - m.leading_zeros();
                        m &= !(1u64 << bit);
                        f(base | bit);
                    }
                }
            }
            HybridRepr::Dense { words, .. } => {
                for (wi, &word) in words.iter().enumerate().rev() {
                    let mut m = word;
                    if m == 0 {
                        continue;
                    }
                    let base = (wi as u32) << 6;
                    while m != 0 {
                        let bit = 63 - m.leading_zeros();
                        m &= !(1u64 << bit);
                        f(base | bit);
                    }
                }
            }
        }
    }

    /// Return `true` iff this set currently occupies the zero-heap `Inline` tier.
    #[must_use]
    pub const fn is_inline_zero_cap(&self) -> bool {
        matches!(self.repr, HybridRepr::Inline { .. })
    }

    /// Return `true` iff this set currently occupies the flat `Dense` tier.
    #[must_use]
    pub const fn is_dense(&self) -> bool {
        matches!(self.repr, HybridRepr::Dense { .. })
    }
}

impl<'a> IntoIterator for &'a HybridBitSet {
    type Item = u32;
    type IntoIter = HybridBitSetIter<'a>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

#[derive(Clone, Debug)]
enum HybridBitSetIterInner<'a> {
    Inline(core::slice::Iter<'a, u32>),
    Spilled {
        blocks: core::slice::Iter<'a, (u32, u64)>,
        cur_base: u32,
        cur_mask: u64,
    },
    Dense {
        words: core::slice::Iter<'a, u64>,
        next_word_idx: u32,
        cur_base: u32,
        cur_mask: u64,
    },
}

/// Ascending `u32` iterator over a [`HybridBitSet`].
#[derive(Clone, Debug)]
pub struct HybridBitSetIter<'a>(HybridBitSetIterInner<'a>);

impl Iterator for HybridBitSetIter<'_> {
    type Item = u32;

    #[inline]
    fn next(&mut self) -> Option<u32> {
        match &mut self.0 {
            HybridBitSetIterInner::Inline(it) => it.next().copied(),
            HybridBitSetIterInner::Spilled {
                blocks,
                cur_base,
                cur_mask,
            } => {
                while *cur_mask == 0 {
                    let &(w, m) = blocks.next()?;
                    *cur_base = w << 6;
                    *cur_mask = m;
                }
                let tz = cur_mask.trailing_zeros();
                *cur_mask &= *cur_mask - 1;
                Some(*cur_base | tz)
            }
            HybridBitSetIterInner::Dense {
                words,
                next_word_idx,
                cur_base,
                cur_mask,
            } => {
                while *cur_mask == 0 {
                    let &m = words.next()?;
                    let w = *next_word_idx;
                    *next_word_idx = w + 1;
                    if m != 0 {
                        *cur_base = w << 6;
                        *cur_mask = m;
                    }
                }
                let tz = cur_mask.trailing_zeros();
                *cur_mask &= *cur_mask - 1;
                Some(*cur_base | tz)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hybrid_bitset_tier_transitions_delta_scratch_and_word_acc() {
        let mut s = HybridBitSet::new();
        assert!(s.is_inline_zero_cap());
        for id in [300u32, 1, 100, 50] {
            assert!(s.insert(id));
        }
        assert!(s.is_inline_zero_cap());
        assert!(s.contains_unknown_or_global());
        assert_eq!(s.iter().collect::<Vec<_>>(), vec![1, 50, 100, 300]);

        // 5th element spills to sparse blocks (`!is_inline_zero_cap && !is_dense`).
        assert!(s.insert(700));
        assert!(!s.is_inline_zero_cap());
        assert!(!s.is_dense());
        assert_eq!(s.len(), 5);

        // Populate > 32 contiguous word blocks (>= 25% occupancy) -> upgrades to Dense!
        let mut dense = HybridBitSet::new();
        for w in 0..40u32 {
            assert!(dense.insert(w * 64 + 3));
        }
        assert!(dense.is_dense());
        assert_eq!(dense.len(), 40);

        let mut rev = Vec::new();
        s.for_each_rev(|v| rev.push(v));
        assert_eq!(rev, vec![700, 300, 100, 50, 1]);

        let mut anchors = s.clone();
        let mut delta = HybridBitSet::new();
        let added = HybridBitSet::propagate_into(&dense, &mut anchors, &mut delta);
        assert_eq!(added, 40);
        assert!(dense.is_subset_of(&anchors));
        assert!(s.is_subset_of(&anchors));
        assert!(anchors.intersects(&dense));
        assert!(s.intersects_except(&anchors, 1));

        let mut acc = WordAcc::new();
        acc.or_bitset(&s);
        acc.or_bitset(&dense);
        let mut scratch = DeltaScratch::new();
        acc.drain_into_scratch(&mut scratch);
        assert!(acc.is_empty());
        assert!(acc.all_words_zero());
        assert_eq!(scratch.set, anchors);

        assert_eq!(scratch.set.pop_first(), Some(1));
        assert!(!scratch.set.contains(1));
        assert!(scratch.set.remove(700));
        assert!(!scratch.set.remove(700));
    }
}
