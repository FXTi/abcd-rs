//! Deterministic fixed-seed integer mixer (golden-ratio / Fx-style multiplicative
//! fold with a Murmur3 64-bit avalanche finalizer from seed `0`) and `hashbrown`
//! map/set aliases (`N20`).

use core::hash::{BuildHasherDefault, Hash, Hasher};

/// Fast deterministic 64-bit integer mixer initialized at fixed seed `0` (`N20`).
///
/// Combines an Fx-style golden-ratio multiply (`0x517c_c1b7_2722_0a95`) per word/byte
/// with a Murmur3 64-bit finalizer (`0xff51_afd7_ed55_8ccd`) in [`Hasher::finish`].
/// Designed for lookup-only compiler, dataflow, and graph tables where fixed
/// cross-platform hash probing and zero `RandomState` initialization overhead
/// are desired. Per project invariant `N20`, callers must still never iterate a
/// hash table directly to assign IDs or order output.
#[derive(Clone, Copy, Debug, Default)]
pub struct DetIntHasher(u64);

impl DetIntHasher {
    /// Construct a fresh deterministic integer hasher seeded at `0`.
    #[must_use]
    #[inline(always)]
    pub const fn new() -> Self {
        Self(0)
    }
}

impl Hasher for DetIntHasher {
    #[inline(always)]
    fn finish(&self) -> u64 {
        let mut h = self.0;
        h ^= h >> 33;
        h = h.wrapping_mul(0xff51_afd7_ed55_8ccd);
        h ^ (h >> 33)
    }

    #[inline(always)]
    fn write(&mut self, bytes: &[u8]) {
        let mut h = self.0;
        for &b in bytes {
            h = (h ^ u64::from(b)).wrapping_mul(0x517c_c1b7_2722_0a95);
        }
        self.0 = h;
    }

    #[inline(always)]
    fn write_u8(&mut self, i: u8) {
        self.0 = (self.0 ^ u64::from(i)).wrapping_mul(0x517c_c1b7_2722_0a95);
    }

    #[inline(always)]
    fn write_u16(&mut self, i: u16) {
        self.0 = (self.0 ^ u64::from(i)).wrapping_mul(0x517c_c1b7_2722_0a95);
    }

    #[inline(always)]
    fn write_u32(&mut self, i: u32) {
        self.0 = (self.0 ^ u64::from(i)).wrapping_mul(0x517c_c1b7_2722_0a95);
    }

    #[inline(always)]
    fn write_u64(&mut self, i: u64) {
        self.0 = (self.0 ^ i).wrapping_mul(0x517c_c1b7_2722_0a95);
    }

    #[inline(always)]
    fn write_u128(&mut self, i: u128) {
        self.write_u64(i as u64);
        self.write_u64((i >> 64) as u64);
    }

    #[inline(always)]
    fn write_usize(&mut self, i: usize) {
        self.write_u64(i as u64);
    }

    #[inline(always)]
    fn write_i8(&mut self, i: i8) {
        self.write_u8(i as u8);
    }

    #[inline(always)]
    fn write_i16(&mut self, i: i16) {
        self.write_u16(i as u16);
    }

    #[inline(always)]
    fn write_i32(&mut self, i: i32) {
        self.write_u32(i as u32);
    }

    #[inline(always)]
    fn write_i64(&mut self, i: i64) {
        self.write_u64(i as u64);
    }

    #[inline(always)]
    fn write_i128(&mut self, i: i128) {
        self.write_u128(i as u128);
    }

    #[inline(always)]
    fn write_isize(&mut self, i: isize) {
        self.write_u64(i as u64);
    }
}

/// Zero-sized deterministic [`core::hash::BuildHasher`] backed by [`DetIntHasher`].
pub type DetBuildHasher = BuildHasherDefault<DetIntHasher>;

/// Deterministic fixed-seed `hashbrown::HashMap` keyed via [`DetBuildHasher`].
pub type DetHashMap<K, V> = hashbrown::HashMap<K, V, DetBuildHasher>;

/// Deterministic fixed-seed `hashbrown::HashSet` keyed via [`DetBuildHasher`].
pub type DetHashSet<T> = hashbrown::HashSet<T, DetBuildHasher>;

/// Compute the deterministic 64-bit hash of `val` using [`DetIntHasher`].
#[must_use]
#[inline(always)]
pub fn det_hash<T: Hash + ?Sized>(val: &T) -> u64 {
    let mut h = DetIntHasher::new();
    val.hash(&mut h);
    h.finish()
}

/// Allocate an empty [`DetHashMap`] pre-sized for `capacity` entries.
#[must_use]
#[inline]
pub fn det_hash_map_with_capacity<K, V>(capacity: usize) -> DetHashMap<K, V> {
    DetHashMap::with_capacity_and_hasher(capacity, DetBuildHasher::default())
}

/// Allocate an empty [`DetHashSet`] pre-sized for `capacity` elements.
#[must_use]
#[inline]
pub fn det_hash_set_with_capacity<T>(capacity: usize) -> DetHashSet<T> {
    DetHashSet::with_capacity_and_hasher(capacity, DetBuildHasher::default())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn det_int_hasher_is_reproducible_and_distinct_on_nearby_keys() {
        let h1 = det_hash(&42u32);
        let h2 = det_hash(&42u32);
        let h3 = det_hash(&43u32);
        assert_eq!(h1, h2);
        assert_ne!(h1, h3);

        let tup_a = det_hash(&(1u32, 2u32));
        let tup_b = det_hash(&(2u32, 1u32));
        assert_ne!(tup_a, tup_b);

        let mut map: DetHashMap<u32, &str> = det_hash_map_with_capacity(8);
        map.insert(10, "ten");
        map.insert(20, "twenty");
        assert_eq!(map.get(&10), Some(&"ten"));
        assert_eq!(map.get(&20), Some(&"twenty"));
        assert_eq!(map.get(&30), None);

        let mut set: DetHashSet<(u16, i64)> = det_hash_set_with_capacity(4);
        assert!(set.insert((7, -99)));
        assert!(!set.insert((7, -99)));
        assert!(set.contains(&(7, -99)));
    }
}
