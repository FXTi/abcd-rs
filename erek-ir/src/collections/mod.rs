//! Deterministic fixed-seed integer hash tables, dense `[u64]` bitsets, and
//! adaptive three-tier `u32` sets (`HybridBitSet`, `DeltaScratch`, `WordAcc`)
//! shared across IR construction, optimization, dataflow, and lowering (`N20`).

pub mod bitset;
pub mod hash;
pub mod hybrid_bitset;

pub use bitset::{BitSet, BitSetOnesIter};
pub use hash::{
    DetBuildHasher, DetHashMap, DetHashSet, DetIntHasher, det_hash, det_hash_map_with_capacity,
    det_hash_set_with_capacity,
};
pub use hybrid_bitset::{DeltaScratch, HybridBitSet, HybridBitSetIter, WordAcc};
