//! Nested literal arrays referenced from literal-array payloads.
//!
//! A `LITERALARRAY` slot inside a decoded literal array holds the target
//! array's FILE OFFSET. Sendable-class buffers can reference arrays that are
//! registered nowhere: not in the header literal-array table and not in any
//! method index region. Decode recovers nested arrays transitively (cycle-safe,
//! module/phase blob exclusions honored, deterministic table order); this test
//! pins that recovery when a nested target is absent from the index region.

use erek_abc_file::{Builder, LiteralValue, decode};
use std::collections::HashSet;

/// Valid table indices in `File::literal_arrays`.
fn registered_indices(file: &erek_abc_file::File) -> HashSet<u32> {
    (0..file.literal_arrays.len() as u32).collect()
}

/// Unit-level red: a nested array absent from the header literal-array index
/// region must still be decoded. Builds outer -> inner through the public
/// Builder, then patches the index region to drop the inner entry (replacing
/// it with a duplicate of the outer entry), leaving the inner reachable only
/// through the outer array's LITERALARRAY slot.
#[test]
fn nested_array_missing_from_index_region_is_recovered() {
    let mut b = Builder::new();
    b.set_api(12, "beta1");
    let cls = b.add_global_class();
    b.class_set_source_lang(cls, erek_abc_file::SourceLang::EcmaScript);
    let proto = b.create_proto(erek_abc_file::Type::Tagged, &[]);
    let m = b.class_add_method(
        cls,
        "func_main_0",
        proto,
        erek_abc_file::AccessFlags::PUBLIC,
        &[0x65],
        1,
        0,
    );
    b.method_set_source_lang(m, erek_abc_file::SourceLang::EcmaScript);

    let inner = b.add_literal_array("inner");
    b.literal_array_add_integer(inner, 5);
    let outer = b.add_literal_array("outer");
    b.literal_array_add_literalarray(outer, inner);

    let mut data = b.finalize().expect("finalize");

    // Locate the two arrays in the header index region (vendored Header:
    // num_literalarrays @0x2c, literalarray_idx_off @0x30).
    let num = u32::from_le_bytes(data[0x2c..0x30].try_into().unwrap()) as usize;
    let idx_off = u32::from_le_bytes(data[0x30..0x34].try_into().unwrap()) as usize;
    assert_eq!(num, 2, "builder must emit exactly two literal arrays");
    let entries: Vec<u32> = (0..num)
        .map(|i| {
            u32::from_le_bytes(
                data[idx_off + 4 * i..idx_off + 4 * i + 4]
                    .try_into()
                    .unwrap(),
            )
        })
        .collect();

    // Identify the inner array by decoding the unpatched file.
    let file = decode(&data).expect("decode unpatched");
    let inner_offset = file
        .literal_arrays
        .iter()
        .find(|la| la.values == vec![LiteralValue::Integer(5)])
        .and_then(|la| la.source_offset)
        .expect("inner array decoded");
    let outer_offset = *entries
        .iter()
        .find(|o| **o != inner_offset)
        .expect("outer array offset");

    // Drop the inner entry from the index region: overwrite it with the
    // outer offset (keeping the entry count, so no layout fixups).
    for i in 0..num {
        let at = idx_off + 4 * i;
        let entry = u32::from_le_bytes(data[at..at + 4].try_into().unwrap());
        if entry == inner_offset {
            data[at..at + 4].copy_from_slice(&outer_offset.to_le_bytes());
        }
    }

    let file = decode(&data).expect("decode patched");
    // The inner array must be recovered through the outer array's slot…
    let outer = file
        .literal_arrays
        .iter()
        .find(|la| {
            la.values
                .iter()
                .any(|v| matches!(v, LiteralValue::LiteralArray(_)))
        })
        .expect("outer array with a nested reference");
    match &outer.values[0] {
        LiteralValue::LiteralArray(idx) => {
            let registered = registered_indices(&file);
            assert!(
                registered.contains(&idx.0),
                "the nested reference must resolve to a table index, \
                 not stay a raw offset ({idx:#x?})"
            );
            assert_eq!(
                file.literal_arrays[idx.0 as usize].values,
                vec![LiteralValue::Integer(5)],
                "the recovered nested array must carry its content"
            );
        }
        other => panic!("expected nested LiteralArray, got {other:?}"),
    }
    // …and `literal_array_by_offset` must expose the dropped source offset.
    assert!(
        file.literal_array_by_offset(inner_offset).is_some(),
        "the recovered array's source offset must map to its table index"
    );
}
