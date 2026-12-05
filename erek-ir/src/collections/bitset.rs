//! Dense growable `[u64]` bitset with deterministic ascending bit iteration (`N20`).

/// Dense `[u64]`-backed bitset supporting both fixed-width allocation and
/// automatic growth on [`Self::set`] / [`Self::union_with`].
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct BitSet {
    num_bits: usize,
    words: Vec<u64>,
}

impl BitSet {
    /// Allocate a zeroed bitset pre-sized for `num_bits` bit positions.
    #[must_use]
    pub fn new(num_bits: usize) -> Self {
        Self {
            num_bits,
            words: vec![0u64; num_bits.div_ceil(64)],
        }
    }

    /// Logical bit capacity currently tracked by this bitset.
    #[must_use]
    #[inline]
    pub const fn len_bits(&self) -> usize {
        self.num_bits
    }

    /// Resize the logical bit capacity to `new_num_bits`, zero-filling newly
    /// grown words or masking out bits `>= new_num_bits` when shrinking.
    pub fn resize(&mut self, new_num_bits: usize) {
        let new_words = new_num_bits.div_ceil(64);
        self.words.resize(new_words, 0);
        let rem = new_num_bits & 63;
        if rem != 0
            && let Some(last) = self.words.last_mut()
        {
            *last &= (1u64 << rem) - 1;
        }
        self.num_bits = new_num_bits;
    }

    /// Set bit `idx` to `1` (growing the bitset automatically if `idx >= self.len_bits()`),
    /// returning `true` iff the bit transitioned from `0` to `1`.
    #[inline]
    pub fn set(&mut self, idx: usize) -> bool {
        if idx >= self.num_bits {
            self.num_bits = idx + 1;
        }
        let wi = idx >> 6;
        if wi >= self.words.len() {
            self.words.resize(wi + 1, 0);
        }
        let mask = 1u64 << (idx & 63);
        let prev = self.words[wi];
        self.words[wi] = prev | mask;
        (prev & mask) == 0
    }

    /// Clear bit `idx` to `0`, returning `true` iff the bit was previously `1`.
    /// Out-of-range indices safely return `false` without panicking or growing.
    #[inline]
    pub fn clear(&mut self, idx: usize) -> bool {
        if idx >= self.num_bits {
            return false;
        }
        let Some(slot) = self.words.get_mut(idx >> 6) else {
            return false;
        };
        let mask = 1u64 << (idx & 63);
        let was_set = (*slot & mask) != 0;
        *slot &= !mask;
        was_set
    }

    /// Return `true` if bit `idx` is within bounds and set to `1`.
    #[must_use]
    #[inline]
    pub fn contains(&self, idx: usize) -> bool {
        if idx >= self.num_bits {
            return false;
        }
        self.words
            .get(idx >> 6)
            .is_some_and(|&w| (w & (1u64 << (idx & 63))) != 0)
    }

    /// Zero all bits while retaining the current `len_bits()` and word buffer capacity.
    #[inline]
    pub fn clear_all(&mut self) {
        self.words.fill(0);
    }

    /// Return `true` iff every bit in the set is `0`.
    #[must_use]
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.words.iter().all(|&w| w == 0)
    }

    /// Count the total number of `1` bits in the set.
    #[must_use]
    #[inline]
    pub fn count_ones(&self) -> usize {
        self.words.iter().map(|w| w.count_ones() as usize).sum()
    }

    /// In-place bitwise OR (`self |= other`), growing `self` if `other` is wider
    /// and returning `true` iff at least one bit in `self` changed from `0` to `1`.
    pub fn union_with(&mut self, other: &Self) -> bool {
        if other.num_bits > self.num_bits {
            self.num_bits = other.num_bits;
        }
        if other.words.len() > self.words.len() {
            self.words.resize(other.words.len(), 0);
        }
        let mut changed = false;
        for (dst, &src) in self.words.iter_mut().zip(other.words.iter()) {
            let next = *dst | src;
            if next != *dst {
                *dst = next;
                changed = true;
            }
        }
        changed
    }

    /// In-place bitwise AND (`self &= other`), clearing any trailing words beyond
    /// `other` and returning `true` iff at least one bit changed from `1` to `0`.
    pub fn intersect_with(&mut self, other: &Self) -> bool {
        let mut changed = false;
        let common = self.words.len().min(other.words.len());
        for (dst, &src) in self.words[..common].iter_mut().zip(&other.words[..common]) {
            let next = *dst & src;
            if next != *dst {
                *dst = next;
                changed = true;
            }
        }
        for dst in &mut self.words[common..] {
            if *dst != 0 {
                *dst = 0;
                changed = true;
            }
        }
        changed
    }

    /// In-place set difference (`self &= !other`), returning `true` iff at least
    /// one bit changed from `1` to `0`.
    pub fn difference_with(&mut self, other: &Self) -> bool {
        let mut changed = false;
        let common = self.words.len().min(other.words.len());
        for (dst, &src) in self.words[..common].iter_mut().zip(&other.words[..common]) {
            let next = *dst & !src;
            if next != *dst {
                *dst = next;
                changed = true;
            }
        }
        changed
    }

    /// Borrow the underlying 64-bit words slice.
    #[must_use]
    #[inline]
    pub fn words(&self) -> &[u64] {
        &self.words
    }

    /// Mutably borrow the underlying 64-bit words slice.
    #[must_use]
    #[inline]
    pub fn words_mut(&mut self) -> &mut [u64] {
        &mut self.words
    }

    /// Iterate all set bit indices in strictly ascending order (`N20`).
    #[must_use]
    #[inline]
    pub fn iter_ones(&self) -> BitSetOnesIter<'_> {
        BitSetOnesIter {
            words: self.words.iter(),
            num_bits: self.num_bits,
            next_word_idx: 0,
            cur_base: 0,
            cur_mask: 0,
        }
    }
}

/// Ascending iterator over `1`-bit positions in a [`BitSet`].
#[derive(Clone, Debug)]
pub struct BitSetOnesIter<'a> {
    words: core::slice::Iter<'a, u64>,
    num_bits: usize,
    next_word_idx: usize,
    cur_base: usize,
    cur_mask: u64,
}

impl Iterator for BitSetOnesIter<'_> {
    type Item = usize;

    #[inline]
    fn next(&mut self) -> Option<usize> {
        while self.cur_mask == 0 {
            let &w = self.words.next()?;
            let wi = self.next_word_idx;
            self.next_word_idx = wi + 1;
            if w != 0 {
                self.cur_base = wi << 6;
                self.cur_mask = w;
            }
        }
        let tz = self.cur_mask.trailing_zeros() as usize;
        self.cur_mask &= self.cur_mask - 1;
        let bit = self.cur_base + tz;
        (bit < self.num_bits).then_some(bit)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bitset_set_clear_algebra_and_iter_ones() {
        let mut a = BitSet::new(130);
        assert_eq!(a.len_bits(), 130);
        assert!(a.is_empty());
        assert_eq!(a.count_ones(), 0);

        assert!(a.set(0));
        assert!(!a.set(0));
        assert!(a.set(63));
        assert!(a.set(64));
        assert!(a.set(129));
        // Auto-grow past initial 130 bits:
        assert!(a.set(200));
        assert_eq!(a.len_bits(), 201);
        assert_eq!(a.count_ones(), 5);
        assert!(a.contains(200));
        assert!(!a.contains(201));
        assert!(!a.clear(999));

        let ones: Vec<usize> = a.iter_ones().collect();
        assert_eq!(ones, vec![0, 63, 64, 129, 200]);

        let mut b = BitSet::new(65);
        b.set(63);
        b.set(64);
        b.set(10);

        let mut u = b.clone();
        assert!(u.union_with(&a));
        assert!(!u.union_with(&a));
        assert_eq!(
            u.iter_ones().collect::<Vec<_>>(),
            vec![0, 10, 63, 64, 129, 200]
        );

        let mut inter = a.clone();
        assert!(inter.intersect_with(&b));
        assert!(!inter.intersect_with(&b));
        assert_eq!(inter.iter_ones().collect::<Vec<_>>(), vec![63, 64]);

        let mut diff = a.clone();
        assert!(diff.difference_with(&b));
        assert!(!diff.difference_with(&b));
        assert_eq!(diff.iter_ones().collect::<Vec<_>>(), vec![0, 129, 200]);

        diff.resize(129);
        assert_eq!(diff.iter_ones().collect::<Vec<_>>(), vec![0]);

        diff.clear_all();
        assert!(diff.is_empty());
        assert_eq!(diff.count_ones(), 0);
    }
}
