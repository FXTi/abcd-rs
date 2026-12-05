//! Unit tests for `pta::graph`: `HybridBitSet` inline-to-spilled promotion,
//! `union_diff_into` word-level difference-union, `remove` / `pop_first`,
//! `for_each_rev`, and `PtaGraph` deterministic `PtrId`/`ObjId` propagation (`N20`).

use super::super::bitset::WordAcc;
use super::super::graph::{DeltaScratch, HybridBitSet, ObjId, PtaGraph};
use super::*;

#[inline]
fn is_spilled(s: &HybridBitSet) -> bool {
    !s.is_inline_zero_cap() && !s.is_dense()
}

fn spilled_cap(s: &mut HybridBitSet) -> Option<usize> {
    if !is_spilled(s) {
        return None;
    }
    let mut scratch = DeltaScratch::new();
    scratch.drain_from(s);
    let (sp, _) = scratch.active_or_spare_caps();
    *s = std::mem::take(&mut scratch.set);
    Some(sp)
}

fn dense_cap(s: &mut HybridBitSet) -> Option<usize> {
    if !s.is_dense() {
        return None;
    }
    let mut scratch = DeltaScratch::new();
    scratch.drain_from(s);
    let (_, dn) = scratch.active_or_spare_caps();
    *s = std::mem::take(&mut scratch.set);
    Some(dn)
}

#[test]
fn hybrid_bitset_inline_to_spilled_promotion_remove_and_ascending_order() {
    let mut s = HybridBitSet::new();
    assert!(s.is_empty());
    assert!(!s.contains_unknown_or_global());

    // Insert 4 out-of-order values -> stays inline, sorted ascending.
    for &v in &[300u32, 1, 64, 129] {
        assert!(s.insert(v));
        assert!(!s.insert(v), "duplicate insert must return false");
    }
    assert_eq!(s.len(), 4);
    assert!(s.contains_unknown_or_global(), "ObjId(1) = GlobalThis");
    assert_eq!(s.iter().collect::<Vec<_>>(), vec![1, 64, 129, 300]);

    let mut rev_inline = Vec::new();
    s.for_each_rev(|v| rev_inline.push(v));
    assert_eq!(rev_inline, vec![300, 129, 64, 1]);

    // 5th element spills to sorted `(word_idx, mask)` blocks.
    assert!(s.insert(10_000));
    assert_eq!(s.len(), 5);
    for &v in &[1u32, 64, 129, 300, 10_000] {
        assert!(s.contains(v));
    }
    assert!(!s.contains(0));
    assert!(!s.contains(2));
    assert_eq!(s.iter().collect::<Vec<_>>(), vec![1, 64, 129, 300, 10_000]);

    let mut rev_spilled = Vec::new();
    s.for_each_rev(|v| rev_spilled.push(v));
    assert_eq!(rev_spilled, vec![10_000, 300, 129, 64, 1]);

    // Remove `1` -> `contains_unknown_or_global` drops back to `false`!
    assert!(s.remove(1));
    assert!(!s.remove(1));
    assert!(!s.contains_unknown_or_global());
    assert_eq!(s.len(), 4);
    assert_eq!(s.iter().collect::<Vec<_>>(), vec![64, 129, 300, 10_000]);

    // Insert `0` (`ObjId::UNKNOWN`) -> `contains_unknown_or_global` becomes `true` again.
    assert!(s.insert(0));
    assert!(s.contains_unknown_or_global());
    assert_eq!(s.pop_first(), Some(0));
    assert!(!s.contains_unknown_or_global());
    assert_eq!(s.pop_first(), Some(64));
    assert_eq!(s.iter().collect::<Vec<_>>(), vec![129, 300, 10_000]);
}

#[test]
fn hybrid_bitset_union_diff_into_across_inline_and_spilled_combinations() {
    // 1. Spilled `src` (40 elements across multiple non-contiguous 64-bit words)
    //    against inline `settled` and inline -> spilled `delta`.
    let mut src = HybridBitSet::new();
    let expected_src: Vec<u32> = (0..40).map(|i| i * 37 + 3).collect();
    for &v in &expected_src {
        src.insert(v);
    }
    assert_eq!(src.len(), 40);

    let mut settled = HybridBitSet::new();
    settled.insert(expected_src[0]);
    settled.insert(expected_src[10]);
    settled.insert(expected_src[39]);

    let mut delta = HybridBitSet::new();
    delta.insert(expected_src[5]);
    delta.insert(999_999);

    let added = HybridBitSet::union_diff_into(&src, &settled, &mut delta);
    assert_eq!(added, 36);
    assert_eq!(delta.len(), 38);

    // Repeating `union_diff_into` with the same `src` must add 0 elements.
    assert_eq!(HybridBitSet::union_diff_into(&src, &settled, &mut delta), 0);

    // Out-of-order spilled merge (> 16 blocks already in `delta`, then earlier words arrive).
    let mut early_src = HybridBitSet::new();
    for v in [2u32, 4, 65, 130, 5000] {
        early_src.insert(v);
    }
    let added2 = HybridBitSet::union_diff_into(&early_src, &settled, &mut delta);
    assert_eq!(added2, 5);
    let collected: Vec<u32> = delta.iter().collect();
    let mut sorted_check = collected.clone();
    sorted_check.sort_unstable();
    sorted_check.dedup();
    assert_eq!(
        collected, sorted_check,
        "HybridBitSet must stay strictly sorted"
    );
}

#[test]
fn hybrid_bitset_in_place_union_and_bitwise_queries_zero_realloc_and_btreeset_equivalence() {
    use std::collections::BTreeSet;

    let build_set = |items: &[u32]| -> (HybridBitSet, BTreeSet<u32>) {
        let mut h = HybridBitSet::new();
        let mut b = BTreeSet::new();
        for &x in items {
            h.insert(x);
            b.insert(x);
        }
        (h, b)
    };

    // 1. Spilled in-place `union_with` fast paths: zero reallocation when words already exist!
    let base_items: Vec<u32> = (0..16).map(|w| w * 128 + 3).collect();
    let (mut dst, mut dst_ref) = build_set(&base_items);
    let cap0 = spilled_cap(&mut dst).expect("must be spilled");

    // 1a) `added_bits == 0` -> returns `0`, buffer capacity unchanged.
    let subset_items: Vec<u32> = base_items.iter().step_by(2).copied().collect();
    let (sub_hs, _) = build_set(&subset_items);
    assert_eq!(dst.union_with(&sub_hs), 0);
    assert_eq!(spilled_cap(&mut dst), Some(cap0));

    // 1b) `new_words == 0` (new bits strictly inside existing 64-bit word blocks) ->
    //     in-place mask OR with zero heap allocation (`cap0` unchanged)!
    let same_word_new: Vec<u32> = (0..16).map(|w| w * 128 + 41).collect();
    let (same_w_hs, same_w_ref) = build_set(&same_word_new);
    let added = dst.union_with(&same_w_hs);
    dst_ref.extend(same_w_ref);
    assert_eq!(added, 16);
    assert_eq!(dst.len(), dst_ref.len());
    assert_eq!(
        spilled_cap(&mut dst),
        Some(cap0),
        "in-place word OR must not reallocate Vec<(u32, u64)>"
    );
    assert_eq!(
        dst.iter().collect::<Vec<_>>(),
        dst_ref.iter().copied().collect::<Vec<_>>()
    );

    // 1c) `new_words > 0` (new earlier, interleaved, and trailing words): backward in-place merge!
    let interleaved: Vec<u32> = vec![0, 64, 192, 512 + 7, 4096, 8192 + 63];
    let (inter_hs, inter_ref) = build_set(&interleaved);
    let added_inter = dst.union_with(&inter_hs);
    let prev_len = dst_ref.len();
    dst_ref.extend(inter_ref);
    assert_eq!(added_inter, dst_ref.len() - prev_len);
    assert_eq!(
        dst.iter().collect::<Vec<_>>(),
        dst_ref.iter().copied().collect::<Vec<_>>()
    );

    // 1d) Inline (`<= 4` items) unioned with Spilled (`> 4` items).
    let (mut inl, mut inl_ref) = build_set(&[5, 128 + 3, 9999]);
    assert!(!is_spilled(&inl));
    let added_from_spilled = inl.union_with(&dst);
    let prev_inl = inl_ref.len();
    inl_ref.extend(&dst_ref);
    assert_eq!(added_from_spilled, inl_ref.len() - prev_inl);
    assert_eq!(
        inl.iter().collect::<Vec<_>>(),
        inl_ref.iter().copied().collect::<Vec<_>>()
    );

    // 2. Exhaustive `Inline` / `Spilled` / shrunk-`Spilled` matrix for `intersects`,
    //    `intersects_except`, `is_subset_of`, `for_each_intersection`, and `propagate_into`.
    let mut shrunk_spilled = HybridBitSet::new();
    for x in [10u32, 70, 140, 210, 280] {
        shrunk_spilled.insert(x);
    }
    shrunk_spilled.remove(140);
    shrunk_spilled.remove(280);
    assert!(is_spilled(&shrunk_spilled));
    assert_eq!(shrunk_spilled.len(), 3);
    let shrunk_ref: BTreeSet<u32> = [10u32, 70, 210].into_iter().collect();

    let cases: Vec<(HybridBitSet, BTreeSet<u32>)> = vec![
        build_set(&[]),
        build_set(&[10]),
        build_set(&[10, 70, 210]),
        build_set(&[11, 71, 211, 500]),
        (shrunk_spilled, shrunk_ref),
        build_set(&[0, 10, 63, 64, 70, 210, 1024, 2048, 32_000]),
        build_set(&[1, 10, 128, 256, 512, 1024, 4096, 16_384, 32_001]),
    ];

    for (a_hs, a_bt) in &cases {
        for (b_hs, b_bt) in &cases {
            let inter_bt: Vec<u32> = a_bt.intersection(b_bt).copied().collect();
            assert_eq!(a_hs.intersects(b_hs), !inter_bt.is_empty());
            assert_eq!(a_hs.is_subset_of(b_hs), a_bt.is_subset(b_bt));

            let mut got_inter = Vec::new();
            a_hs.for_each_intersection(b_hs, |v| got_inter.push(v));
            assert_eq!(got_inter, inter_bt);

            let mut got_until_all = Vec::new();
            let stopped_never = a_hs.for_each_intersection_until(b_hs, |v| {
                got_until_all.push(v);
                false
            });
            assert!(!stopped_never);
            assert_eq!(got_until_all, inter_bt);

            if !inter_bt.is_empty() {
                let first = inter_bt[0];
                let mut got_first = Vec::new();
                let stopped_first = a_hs.for_each_intersection_until(b_hs, |v| {
                    got_first.push(v);
                    v == first
                });
                assert!(stopped_first);
                assert_eq!(got_first, vec![first]);

                let mid_idx = inter_bt.len() / 2;
                let mid_val = inter_bt[mid_idx];
                let mut got_mid = Vec::new();
                let stopped_mid = a_hs.for_each_intersection_until(b_hs, |v| {
                    got_mid.push(v);
                    v == mid_val
                });
                assert!(stopped_mid);
                assert_eq!(got_mid.as_slice(), &inter_bt[..=mid_idx]);
            }

            for excl in [0u32, 10, 70, 1024, 32_000] {
                let expect_exc = inter_bt.iter().any(|&v| v != excl);
                assert_eq!(a_hs.intersects_except(b_hs, excl), expect_exc);
            }

            let mut anchors = b_hs.clone();
            let mut delta = HybridBitSet::new();
            let diff_bt: BTreeSet<u32> = a_bt.difference(b_bt).copied().collect();
            let prop_added = HybridBitSet::propagate_into(a_hs, &mut anchors, &mut delta);
            assert_eq!(prop_added, diff_bt.len());
            assert_eq!(
                delta.iter().collect::<BTreeSet<_>>(),
                diff_bt,
                "propagate_into delta mismatch"
            );
            let union_bt: BTreeSet<u32> = a_bt.union(b_bt).copied().collect();
            assert_eq!(
                anchors.iter().collect::<BTreeSet<_>>(),
                union_bt,
                "propagate_into anchors mismatch"
            );
        }
    }
}

#[test]
fn pta_graph_preinterns_unknown_and_globalthis_and_propagates_deltas() {
    let mut g = PtaGraph::new();
    assert_eq!(g.lookup_obj(&Obj::Unknown), Some(ObjId::UNKNOWN));
    assert_eq!(g.lookup_obj(&Obj::GlobalThis), Some(ObjId::GLOBAL_THIS));
    assert_eq!(ObjId::UNKNOWN.0, 0);
    assert_eq!(ObjId::GLOBAL_THIS.0, 1);

    g.enable_whole_module_local_cache(16);
    let p0 = Ptr::Local(ValueId::new(0), PackedCtx::NONE);
    let p1 = Ptr::Local(ValueId::new(1), PackedCtx::COLLAPSED);
    let p2 = Ptr::Local(ValueId::new(2), PackedCtx::NONE);

    assert!(g.add_edge(p0, p1));
    assert!(!g.add_edge(p0, p1), "duplicate edge must be deduplicated");
    assert!(g.add_edge(p1, p2));

    for i in 0..10u32 {
        g.add_fact(
            p0,
            Obj::Site {
                site: InstId::new(i),
                ctx: PackedCtx::NONE,
                callable: PackedFunc::NONE,
                keyed: true,
            },
        );
    }

    while let Some((pid, delta)) = g.pop_worklist() {
        g.propagate_delta_to_edges(pid, &delta);
        g.merge_into_settled_owned(pid, delta);
    }

    let v0 = g.pts_vec(p0);
    let v2 = g.pts_vec(p2);
    assert_eq!(v0.len(), 10);
    assert_eq!(v0, v2);
}

#[test]
fn hybrid_bitset_spilled_to_dense_upgrade_cross_repr_eq_and_zero_leak_drain_into() {
    use std::collections::BTreeSet;

    let build_set = |items: &[u32]| -> (HybridBitSet, BTreeSet<u32>) {
        let mut h = HybridBitSet::new();
        let mut b = BTreeSet::new();
        for &x in items {
            h.insert(x);
            b.insert(x);
        }
        (h, b)
    };

    // 1. `Inline -> Spilled (<= 32 blocks) -> Dense (> 32 blocks)` via `insert`.
    let mut s = HybridBitSet::new();
    assert!(s.is_inline_zero_cap());
    for w in 0..32u32 {
        assert!(s.insert(w * 64 + (w % 61)));
    }
    assert_eq!(s.len(), 32);
    assert!(is_spilled(&s));
    assert!(!s.is_dense());

    // 33rd distinct 64-bit word auto-upgrades `Spilled -> Dense`.
    assert!(s.insert(32 * 64 + 7));
    assert_eq!(s.len(), 33);
    assert!(s.is_dense());

    // Verify `contains_unknown_or_global`, `remove`, `pop_first`, `for_each_rev` on `Dense`.
    assert!(
        s.contains_unknown_or_global(),
        "0 = w*64 + 0 is ObjId::UNKNOWN"
    );
    assert!(s.remove(0));
    assert!(!s.contains_unknown_or_global());
    assert!(s.insert(1));
    assert!(s.contains_unknown_or_global());
    assert_eq!(s.pop_first(), Some(1));
    assert!(!s.contains_unknown_or_global());

    let asc: Vec<u32> = s.iter().collect();
    let mut desc = Vec::new();
    s.for_each_rev(|v| desc.push(v));
    desc.reverse();
    assert_eq!(asc, desc);

    // 2. Cross-representation `PartialEq` / `Eq`:
    //    Shrink a `Dense` set down to `<= 32` blocks (matches `Spilled`) and down to
    //    `<= 4` items (matches `Inline`).
    let mut dense_shrunk = HybridBitSet::new();
    for w in 0..40u32 {
        dense_shrunk.insert(w * 64 + 3);
    }
    assert!(dense_shrunk.is_dense());
    for w in 20..40u32 {
        assert!(dense_shrunk.remove(w * 64 + 3));
    }
    assert!(
        dense_shrunk.is_dense(),
        "removing bits keeps retained Dense repr"
    );
    let (spilled_20, _) = build_set(&(0..20u32).map(|w| w * 64 + 3).collect::<Vec<_>>());
    assert!(is_spilled(&spilled_20));
    assert_eq!(dense_shrunk, spilled_20);
    assert_eq!(spilled_20, dense_shrunk);

    for w in 3..20u32 {
        assert!(dense_shrunk.remove(w * 64 + 3));
    }
    let (inline_3, _) = build_set(&[3, 64 + 3, 128 + 3]);
    assert!(inline_3.is_inline_zero_cap());
    assert_eq!(dense_shrunk, inline_3);
    assert_eq!(inline_3, dense_shrunk);

    // 3. Representation-preserving zero-leak `drain_into`: `self` ALWAYS resets
    //    to `Inline` (`0` heap capacity), and `dst` preserves `self`'s tier
    //    (`Dense -> Spilled -> Inline` never inflates `Spilled` or `Inline` into `Dense`)!
    let mut dst_scratch = HybridBitSet::new();
    let (mut src_dense, src_dense_bt) =
        build_set(&(0..80u32).map(|w| w * 64 + (w % 53)).collect::<Vec<_>>());
    assert!(src_dense.is_dense());
    src_dense.drain_into(&mut dst_scratch);
    assert!(
        src_dense.is_inline_zero_cap() && src_dense.is_empty(),
        "drained Dense source must reset to zero-heap Inline"
    );
    assert!(dst_scratch.is_dense());
    let dense_cap0 = dense_cap(&mut dst_scratch).unwrap();
    assert_eq!(dst_scratch.iter().collect::<BTreeSet<_>>(), src_dense_bt);

    // Drain a smaller `Dense` set into `Dense` `dst_scratch`: retains `dense_cap0`.
    let (mut src_dense2, src_dense2_bt) =
        build_set(&(0..45u32).map(|w| w * 64 + 9).collect::<Vec<_>>());
    assert!(src_dense2.is_dense());
    src_dense2.drain_into(&mut dst_scratch);
    assert!(src_dense2.is_inline_zero_cap() && src_dense2.is_empty());
    assert!(dst_scratch.is_dense());
    assert!(dense_cap(&mut dst_scratch).unwrap() >= dense_cap0);
    assert_eq!(dst_scratch.iter().collect::<BTreeSet<_>>(), src_dense2_bt);

    // Drain a `Spilled` set (`12` blocks) into `dst_scratch`: `dst_scratch` becomes `Spilled`!
    let (mut src_spilled, src_spilled_bt) =
        build_set(&(0..12u32).map(|w| w * 64 + 11).collect::<Vec<_>>());
    assert!(is_spilled(&src_spilled));
    src_spilled.drain_into(&mut dst_scratch);
    assert!(src_spilled.is_inline_zero_cap() && src_spilled.is_empty());
    assert!(is_spilled(&dst_scratch));
    assert_eq!(dst_scratch.iter().collect::<BTreeSet<_>>(), src_spilled_bt);

    // Drain an `Inline` set into `dst_scratch`: `dst_scratch` becomes `Inline`!
    let (mut src_inline, src_inline_bt) = build_set(&[5, 70, 500]);
    src_inline.drain_into(&mut dst_scratch);
    assert!(src_inline.is_inline_zero_cap() && src_inline.is_empty());
    assert!(dst_scratch.is_inline_zero_cap());
    assert_eq!(dst_scratch.iter().collect::<BTreeSet<_>>(), src_inline_bt);

    // 4. Exhaustive `Inline` / `Spilled` / `Dense` / shrunk-`Dense` equivalence matrix
    //    against `BTreeSet<u32>` for `union_with`, `propagate_into`, `union_diff_into`,
    //    `intersects`, `intersects_except`, `is_subset_of`, and `for_each_intersection`.
    let dense_a_vec: Vec<u32> = (0..45u32).flat_map(|w| [w * 64 + 2, w * 64 + 31]).collect();
    let dense_b_vec: Vec<u32> = (10..55u32)
        .flat_map(|w| [w * 64 + 2, w * 64 + 63])
        .collect();
    let spilled_mid_vec: Vec<u32> = (0..20u32).map(|w| w * 128 + 2).collect();

    let cases: Vec<(HybridBitSet, BTreeSet<u32>)> = vec![
        build_set(&[]),
        build_set(&[2, 66]),
        (dense_shrunk, [3u32, 67, 131].into_iter().collect()),
        build_set(&spilled_mid_vec),
        build_set(&dense_a_vec),
        build_set(&dense_b_vec),
    ];
    assert!(cases[4].0.is_dense() && cases[5].0.is_dense());

    for (a_hs, a_bt) in &cases {
        for (b_hs, b_bt) in &cases {
            assert_eq!(a_hs == b_hs, a_bt == b_bt);
            let inter_bt: Vec<u32> = a_bt.intersection(b_bt).copied().collect();
            assert_eq!(a_hs.intersects(b_hs), !inter_bt.is_empty());
            assert_eq!(a_hs.is_subset_of(b_hs), a_bt.is_subset(b_bt));

            let mut got_inter = Vec::new();
            a_hs.for_each_intersection(b_hs, |v| got_inter.push(v));
            assert_eq!(got_inter, inter_bt);

            let mut got_until_all = Vec::new();
            let stopped_never = a_hs.for_each_intersection_until(b_hs, |v| {
                got_until_all.push(v);
                false
            });
            assert!(!stopped_never);
            assert_eq!(got_until_all, inter_bt);

            if !inter_bt.is_empty() {
                let first = inter_bt[0];
                let mut got_first = Vec::new();
                let stopped_first = a_hs.for_each_intersection_until(b_hs, |v| {
                    got_first.push(v);
                    v == first
                });
                assert!(stopped_first);
                assert_eq!(got_first, vec![first]);

                let mid_idx = inter_bt.len() / 2;
                let mid_val = inter_bt[mid_idx];
                let mut got_mid = Vec::new();
                let stopped_mid = a_hs.for_each_intersection_until(b_hs, |v| {
                    got_mid.push(v);
                    v == mid_val
                });
                assert!(stopped_mid);
                assert_eq!(got_mid.as_slice(), &inter_bt[..=mid_idx]);
            }

            for excl in [2u32, 3, 66, 640 + 2, 3000] {
                let expect_exc = inter_bt.iter().any(|&v| v != excl);
                assert_eq!(a_hs.intersects_except(b_hs, excl), expect_exc);
            }

            let mut u = a_hs.clone();
            let u_added = u.union_with(b_hs);
            let union_bt: BTreeSet<u32> = a_bt.union(b_bt).copied().collect();
            assert_eq!(u_added, union_bt.len() - a_bt.len());
            assert_eq!(u.iter().collect::<BTreeSet<_>>(), union_bt);

            let mut anchors = b_hs.clone();
            let mut delta = HybridBitSet::new();
            let diff_bt: BTreeSet<u32> = a_bt.difference(b_bt).copied().collect();
            let prop_added = HybridBitSet::propagate_into(a_hs, &mut anchors, &mut delta);
            assert_eq!(prop_added, diff_bt.len());
            assert_eq!(delta.iter().collect::<BTreeSet<_>>(), diff_bt);
            assert_eq!(anchors.iter().collect::<BTreeSet<_>>(), union_bt);
        }
    }
}

#[test]
fn wave21_delta_scratch_single_pass_propagate_and_density_gated_upgrade() {
    use std::collections::BTreeSet;

    let build_set = |items: &[u32]| -> (HybridBitSet, BTreeSet<u32>) {
        let mut h = HybridBitSet::new();
        let mut b = BTreeSet::new();
        for &x in items {
            h.insert(x);
            b.insert(x);
        }
        (h, b)
    };

    // 1. Density-gated `should_upgrade_to_dense`:
    //    - Sparse `35`-block set with `max_w = 500` (`501 > 35 * 4 = 140`) MUST stay `Spilled`!
    //    - Semi-dense `50`-block set with `max_w = 150` (`151 <= 50 * 4 = 200`) MUST upgrade to `Dense`!
    let mut sparse_35_vec: Vec<u32> = (0..34u32).map(|i| (i * 14) * 64 + 5).collect();
    sparse_35_vec.push(500 * 64 + 5);
    let (sparse_35, sparse_35_bt) = build_set(&sparse_35_vec);
    assert_eq!(sparse_35.len(), 35);
    assert!(
        is_spilled(&sparse_35),
        "35 blocks spanning word 500 (< 25% occupancy) must remain Spilled"
    );

    // Also verify `union_with` on two sparse `20`-block sets spanning `max_w = 500` stays `Spilled`!
    let (mut sp_half1, _) = build_set(&sparse_35_vec[..18]);
    let (sp_half2, _) = build_set(&sparse_35_vec[18..]);
    assert_eq!(sp_half1.union_with(&sp_half2), 17);
    assert!(is_spilled(&sp_half1));
    assert_eq!(sp_half1.iter().collect::<BTreeSet<_>>(), sparse_35_bt);

    let mut dense_50_vec: Vec<u32> = (0..49u32).map(|i| (i * 3) * 64 + 7).collect();
    dense_50_vec.push(150 * 64 + 7);
    let (dense_50, dense_50_bt) = build_set(&dense_50_vec);
    assert_eq!(dense_50.len(), 50);
    assert!(
        dense_50.is_dense(),
        "50 blocks spanning word 150 (>= 25% occupancy, 151 <= 200) must upgrade to Dense"
    );
    let (mut dn_half1, _) = build_set(&dense_50_vec[..25]);
    let (dn_half2, _) = build_set(&dense_50_vec[25..]);
    assert_eq!(dn_half1.union_with(&dn_half2), 25);
    assert!(dn_half1.is_dense());
    assert_eq!(dn_half1.iter().collect::<BTreeSet<_>>(), dense_50_bt);

    // 2. `DeltaScratch::drain_from`:
    //    Even after draining a large `Dense` set (`200` words) and a `Spilled` set (`24` blocks),
    //    subsequent `Inline`, `Spilled`, and `Dense` drains MUST preserve each set's exact
    //    representation while resetting `src` to zero-heap `Inline` and retaining peak
    //    `spare_spilled` and `spare_dense` capacities!
    let mut pool = DeltaScratch::new();
    let (mut big_dense, big_dense_bt) =
        build_set(&(0..200u32).map(|w| w * 64 + (w % 61)).collect::<Vec<_>>());
    assert!(big_dense.is_dense());
    pool.drain_from(&mut big_dense);
    assert!(big_dense.is_inline_zero_cap() && big_dense.is_empty());
    assert!(pool.set.is_dense());
    let (_, peak_dense_cap) = pool.active_or_spare_caps();
    assert!(peak_dense_cap >= 200);
    assert_eq!(pool.set.iter().collect::<BTreeSet<_>>(), big_dense_bt);

    let (mut big_spilled, big_spilled_bt) =
        build_set(&(0..24u32).map(|w| w * 64 + 13).collect::<Vec<_>>());
    assert!(is_spilled(&big_spilled));
    pool.drain_from(&mut big_spilled);
    assert!(big_spilled.is_inline_zero_cap() && big_spilled.is_empty());
    assert!(
        is_spilled(&pool.set),
        "draining Spilled after Dense must keep pool.set Spilled"
    );
    let (peak_spilled_cap, retained_dn) = pool.active_or_spare_caps();
    assert!(peak_spilled_cap >= 24);
    assert_eq!(retained_dn, peak_dense_cap);
    assert_eq!(pool.set.iter().collect::<BTreeSet<_>>(), big_spilled_bt);

    // Drain 1-element `Inline` after both `Dense` and `Spilled`: stays `Inline`!
    let (mut one_inl, one_inl_bt) = build_set(&[199 * 64 + 3]);
    pool.drain_from(&mut one_inl);
    assert!(one_inl.is_inline_zero_cap() && one_inl.is_empty());
    assert!(
        pool.set.is_inline_zero_cap(),
        "draining Inline after Dense must keep pool.set Inline (zero memset, zero zero-word scan)"
    );
    assert_eq!(
        pool.active_or_spare_caps(),
        (peak_spilled_cap, peak_dense_cap)
    );
    assert_eq!(pool.set.iter().collect::<BTreeSet<_>>(), one_inl_bt);

    // Drain smaller `Spilled` (`6` blocks) -> zero-copy pointer move, while `spare_spilled`
    // retains `peak_spilled_cap` for subsequent `WordAcc::drain_into_scratch` cycles!
    let (mut small_sp, small_sp_bt) =
        build_set(&(0..6u32).map(|w| w * 64 + 29).collect::<Vec<_>>());
    let orig_small_sp_cap = spilled_cap(&mut small_sp).unwrap();
    pool.drain_from(&mut small_sp);
    assert!(small_sp.is_inline_zero_cap() && small_sp.is_empty());
    assert_eq!(spilled_cap(&mut pool.set), Some(orig_small_sp_cap));
    assert_eq!(
        pool.active_or_spare_caps(),
        (peak_spilled_cap, peak_dense_cap)
    );
    assert_eq!(pool.set.iter().collect::<BTreeSet<_>>(), small_sp_bt);

    // Drain smaller `Dense` (`50` blocks) -> zero-copy pointer move, while `spare_dense`
    // retains `peak_dense_cap`!
    let mut small_dn = dense_50.clone();
    let orig_small_dn_cap = dense_cap(&mut small_dn).unwrap();
    pool.drain_from(&mut small_dn);
    assert!(small_dn.is_inline_zero_cap() && small_dn.is_empty());
    assert_eq!(dense_cap(&mut pool.set), Some(orig_small_dn_cap));
    assert_eq!(
        pool.active_or_spare_caps(),
        (peak_spilled_cap, peak_dense_cap)
    );
    assert_eq!(pool.set.iter().collect::<BTreeSet<_>>(), dense_50_bt);

    // 3. Exhaustive 3D single-pass `propagate_into(src, &mut anchors, &mut delta)` matrix:
    //    `(empty | Inline | Spilled | Dense) x (empty | Inline | Spilled | Dense)
    //     x (empty Inline | non-empty Inline | Spilled | Dense)`.
    let tiers: Vec<(HybridBitSet, BTreeSet<u32>)> = vec![
        build_set(&[]),
        build_set(&[7, 150 * 64 + 7, 500 * 64 + 5]),
        (sparse_35, sparse_35_bt),
        build_set(&(0..16u32).map(|w| (w * 3) * 64 + 7).collect::<Vec<_>>()),
        (dense_50, dense_50_bt),
        build_set(&(10..65u32).map(|w| (w * 2) * 64 + 7).collect::<Vec<_>>()),
    ];
    assert!(tiers[1].0.is_inline_zero_cap());
    assert!(is_spilled(&tiers[2].0));
    assert!(is_spilled(&tiers[3].0));
    assert!(tiers[4].0.is_dense());
    assert!(tiers[5].0.is_dense());

    let delta_seeds: Vec<(HybridBitSet, BTreeSet<u32>)> = vec![
        build_set(&[]),
        build_set(&[7, 999]),
        tiers[3].clone(),
        tiers[5].clone(),
    ];

    for (src_hs, src_bt) in &tiers {
        for (anc0_hs, anc0_bt) in &tiers {
            for (del0_hs, del0_bt) in &delta_seeds {
                let mut anchors = anc0_hs.clone();
                let mut delta = del0_hs.clone();
                let newly_bt: BTreeSet<u32> = src_bt.difference(anc0_bt).copied().collect();
                let exp_anchors: BTreeSet<u32> = anc0_bt.union(src_bt).copied().collect();
                let exp_delta: BTreeSet<u32> = del0_bt.union(&newly_bt).copied().collect();

                let added = HybridBitSet::propagate_into(src_hs, &mut anchors, &mut delta);
                assert_eq!(added, newly_bt.len());
                assert_eq!(anchors.len(), exp_anchors.len());
                assert_eq!(anchors.iter().collect::<BTreeSet<_>>(), exp_anchors);
                assert_eq!(delta.len(), exp_delta.len());
                assert_eq!(delta.iter().collect::<BTreeSet<_>>(), exp_delta);

                // Second call with the same `src` is 100% saturated (`added == 0`).
                assert_eq!(
                    HybridBitSet::propagate_into(src_hs, &mut anchors, &mut delta),
                    0
                );
                assert_eq!(anchors.len(), exp_anchors.len());
                assert_eq!(delta.len(), exp_delta.len());
            }
        }
    }
}

#[test]
fn wave23_density_guarded_upgrade_keeps_ultra_sparse_high_words_spilled() {
    use std::collections::BTreeSet;

    // Stride 9 words (`576` IDs apart): `129` blocks reach `max_w = 128 * 9 = 1152`,
    // which is `< 25%` word occupancy (`1153 > 129 * 4 = 516`), so both `128` and `129+`
    // ultra-sparse blocks MUST stay `Spilled` rather than allocating a zero-filled `Dense` Vec!
    let mut s = HybridBitSet::new();
    let mut expected = BTreeSet::new();
    for step in 0..128u32 {
        let b = (step * 37) & 127;
        let id = (b * 9) * 64 + (b % 61);
        assert!(s.insert(id));
        expected.insert(id);
    }
    assert_eq!(s.len(), 128);
    assert!(
        is_spilled(&s),
        "128 ultra-sparse blocks (max_w = 1143) must remain Spilled"
    );
    assert_eq!(s.iter().collect::<BTreeSet<_>>(), expected);

    let trigger_id = (128 * 9) * 64 + 19;
    assert!(s.insert(trigger_id));
    expected.insert(trigger_id);
    assert_eq!(s.len(), 129);
    assert!(
        is_spilled(&s),
        "129th ultra-sparse block (< 25% occupancy) must remain Spilled"
    );
    assert_eq!(s.iter().collect::<BTreeSet<_>>(), expected);

    // Two 70-block ultra-sparse sets (`stride 8` words, `140` blocks, `max_w = 1112`, `< 25%`
    // occupancy) stay `Spilled` across `union_with` and `propagate_into`, whereas `>= 25%`
    // occupancy (`stride 3` words, `140` blocks, `max_w = 417`, `418 <= 560`) upgrades to `Dense`.
    let mut half_a = HybridBitSet::new();
    let mut half_b = HybridBitSet::new();
    let mut exp_ab = BTreeSet::new();
    for k in 0..70u32 {
        let id_a = (k * 16) * 64 + 3;
        let id_b = (k * 16 + 8) * 64 + 41;
        half_a.insert(id_a);
        half_b.insert(id_b);
        exp_ab.insert(id_a);
        exp_ab.insert(id_b);
    }
    assert!(is_spilled(&half_a) && is_spilled(&half_b));

    let mut u_ab = half_a.clone();
    assert_eq!(u_ab.union_with(&half_b), 70);
    assert!(is_spilled(&u_ab));
    assert_eq!(u_ab.iter().collect::<BTreeSet<_>>(), exp_ab);

    let mut dense_a = HybridBitSet::new();
    let mut dense_b = HybridBitSet::new();
    let mut exp_dense = BTreeSet::new();
    for k in 0..70u32 {
        let id_a = (k * 6) * 64 + 3;
        let id_b = (k * 6 + 3) * 64 + 41;
        dense_a.insert(id_a);
        dense_b.insert(id_b);
        exp_dense.insert(id_a);
        exp_dense.insert(id_b);
    }
    let mut p_anc = dense_a;
    let mut p_del = HybridBitSet::new();
    assert_eq!(
        HybridBitSet::propagate_into(&dense_b, &mut p_anc, &mut p_del),
        70
    );
    assert!(p_anc.is_dense());
    assert_eq!(p_anc.iter().collect::<BTreeSet<_>>(), exp_dense);
    assert_eq!(p_del.len(), 70);
    let retained_dense_cap = dense_cap(&mut p_anc).unwrap();
    p_anc.clear();
    assert!(p_anc.is_empty());
    assert!(p_anc.is_dense());
    let mut cap_check = DeltaScratch::new();
    cap_check.drain_from(&mut p_anc);
    assert_eq!(cap_check.active_or_spare_caps().1, retained_dense_cap);
}

#[test]
fn wave23_word_acc_multi_tier_union_and_scratch_recycling_zero_residual_bits() {
    use std::collections::BTreeSet;

    let build_set = |items: &[u32]| -> (HybridBitSet, BTreeSet<u32>) {
        let mut h = HybridBitSet::new();
        let mut b = BTreeSet::new();
        for &x in items {
            h.insert(x);
            b.insert(x);
        }
        (h, b)
    };

    let mut acc = WordAcc::new();
    let mut scratch = DeltaScratch::new();
    assert!(acc.is_empty() && acc.all_words_zero());

    // 1. Empty `drain_into_scratch` leaves `scratch.set` as empty `Inline`.
    acc.drain_into_scratch(&mut scratch);
    assert!(scratch.set.is_inline_zero_cap() && scratch.set.is_empty());

    // 2. `<= 4` bits across out-of-order high words -> `Inline` sorted ascending, zero residual bits.
    let (inl_hi, bt_hi) = build_set(&[900 * 64 + 61, 450 * 64 + 2]);
    let (inl_lo, bt_lo) = build_set(&[3 * 64 + 7, 450 * 64 + 2, 900 * 64 + 5]);
    acc.or_bitset(&inl_hi);
    acc.or_bitset(&inl_lo);
    assert!(!acc.is_empty());
    acc.drain_into_scratch(&mut scratch);
    assert!(acc.is_empty() && acc.all_words_zero());
    assert!(scratch.set.is_inline_zero_cap());
    let exp_inline: Vec<u32> = bt_hi.union(&bt_lo).copied().collect();
    assert_eq!(exp_inline.len(), 4);
    assert_eq!(scratch.set.iter().collect::<Vec<_>>(), exp_inline);

    // 3. `clear()` mid-accumulation zeros only dirty words while retaining capacity.
    acc.or_bitset(&inl_hi);
    acc.clear();
    assert!(acc.is_empty() && acc.all_words_zero());
    assert!(acc.capacities().0 > 900);

    // 4. `Inline` + `Spilled` + shrunk-`Dense` union -> `Spilled` (`<= 128` sparse blocks).
    let (sp_a, sp_a_bt) = build_set(
        &(0..20u32)
            .map(|k| (400 - k * 15) * 64 + 11)
            .collect::<Vec<_>>(),
    );
    let mut shrunk_dn = HybridBitSet::new();
    let mut shrunk_dn_bt = BTreeSet::new();
    for w in 0..40u32 {
        shrunk_dn.insert(w * 64 + 23);
    }
    assert!(shrunk_dn.is_dense());
    for w in 5..40u32 {
        shrunk_dn.remove(w * 64 + 23);
    }
    for w in 0..5u32 {
        shrunk_dn_bt.insert(w * 64 + 23);
    }
    assert!(shrunk_dn.is_dense());

    acc.or_bitset(&sp_a);
    acc.or_bitset(&inl_hi);
    acc.or_bitset(&shrunk_dn);
    acc.drain_into_scratch(&mut scratch);
    assert!(acc.is_empty() && acc.all_words_zero());
    assert!(
        is_spilled(&scratch.set),
        "27 dirty words spanning max_w = 900 (< 25% occupancy, <= 128 blocks) must materialize Spilled"
    );
    let mut exp_spilled = sp_a_bt.clone();
    exp_spilled.extend(&bt_hi);
    exp_spilled.extend(&shrunk_dn_bt);
    assert_eq!(
        scratch.set.iter().collect::<Vec<_>>(),
        exp_spilled.iter().copied().collect::<Vec<_>>()
    );

    // 5. `>= 25%` occupancy (`240+` blocks spanning `max_w = 900`, `901 <= 241 * 4`)
    //    via `Inline` + `Spilled` + `Dense` -> materializes `Dense`!
    let (sp_hi1, bt_hi1) = build_set(&(0..120u32).map(|k| (k * 6) * 64 + 9).collect::<Vec<_>>());
    let (sp_hi2, bt_hi2) = build_set(
        &(0..120u32)
            .map(|k| (k * 6 + 3) * 64 + 51)
            .collect::<Vec<_>>(),
    );
    let (dn_low, bt_dn_low) = build_set(&(0..36u32).map(|w| w * 64 + 1).collect::<Vec<_>>());
    assert!(dn_low.is_dense());

    acc.or_bitset(&sp_hi2);
    acc.or_bitset(&dn_low);
    acc.or_bitset(&sp_hi1);
    acc.or_bitset(&inl_lo);
    acc.drain_into_scratch(&mut scratch);
    assert!(acc.is_empty() && acc.all_words_zero());
    assert!(scratch.set.is_dense());
    let (_, peak_dense_cap) = scratch.active_or_spare_caps();
    assert!(peak_dense_cap >= 901);
    let mut exp_dense = bt_hi1;
    exp_dense.extend(&bt_hi2);
    exp_dense.extend(&bt_dn_low);
    exp_dense.extend(&bt_lo);
    assert_eq!(scratch.set.iter().collect::<BTreeSet<_>>(), exp_dense);

    // 6. Subsequent `Spilled` and `Inline` drains on the SAME `acc` + `scratch` reuse
    //    `spare_spilled` / `spare_dense` with ZERO residual bits from the `1185`-word `Dense` run!
    acc.or_bitset(&sp_a);
    acc.drain_into_scratch(&mut scratch);
    assert!(acc.is_empty() && acc.all_words_zero());
    assert!(is_spilled(&scratch.set));
    assert_eq!(scratch.set.iter().collect::<BTreeSet<_>>(), sp_a_bt);

    acc.or_bitset(&inl_lo);
    acc.drain_into_scratch(&mut scratch);
    assert!(acc.is_empty() && acc.all_words_zero());
    assert!(scratch.set.is_inline_zero_cap());
    assert_eq!(scratch.set.iter().collect::<BTreeSet<_>>(), bt_lo);
    assert_eq!(scratch.active_or_spare_caps().1, peak_dense_cap);
}
