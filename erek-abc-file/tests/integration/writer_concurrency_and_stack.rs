//! Lock-free multi-thread concurrency (`Builder: Send + Sync`) and `256 KiB`
//! small-stack zero-recursion regression gate on the pure Safe Rust `.abc`
//! container writer (`Builder`) and re-encoder (`encode_with_options`).

use erek_abc_file::{
    AccessFlags, AnnotationElemDef, AnnotationElemDefEx, AnnotationElemValue, Builder, CatchBlock,
    CatchBlockDef, ClassHandle, EncodeOptions, SourceLang, TryBlock, Type, Version, decode,
    encode_with_options, validate_checksum,
};

#[test]
fn pure_rust_writer_concurrent_threads_and_256k_small_stack() {
    // 1. Concurrent lock-free Pure-Rust `Builder` across 4 versions simultaneously.
    let versions = [
        Version::new(9, 0, 0, 0),
        Version::new(12, 0, 2, 0),
        Version::new(13, 0, 1, 0),
        Version::new(24, 0, 0, 0),
    ];
    let mut handles = Vec::new();
    for ver in versions {
        handles.push(std::thread::spawn(move || {
            let build_once = || {
                let mut b = Builder::new();
                b.set_file_version(ver).unwrap();
                let g = b.add_global_class();
                b.class_set_source_lang(g, SourceLang::EcmaScript);
                let p = b.create_proto(Type::Tagged, &[Type::I32]);
                let m = b.class_add_method(g, "entry", p, AccessFlags::PUBLIC, &[0x65], 1, 1);
                b.method_set_source_lang(m, SourceLang::EcmaScript);
                let la = b.add_literal_array("k0");
                b.literal_array_add_integer(la, u32::from(ver.major()));
                b.deduplicate();
                b.finalize().expect("concurrent finalize")
            };
            let first = build_once();
            let second = build_once();
            assert_eq!(first, second);
            assert_eq!(&first[12..16], ver.as_bytes());
            assert!(validate_checksum(&first));
        }));
    }
    for h in handles {
        h.join().expect("concurrent builder thread panicked");
    }

    // 2. 256 KiB small-stack thread building, decoding, and re-encoding a
    //    2,000-deep nested annotation + 2,000-deep nested literal-array graph.
    let small_stack = std::thread::Builder::new()
        .name("writer-256k-stack".to_owned())
        .stack_size(256 * 1024)
        .spawn(|| {
            const DEPTH: usize = 2_000;
            let mut b = Builder::new();
            b.set_api(12, "beta1");
            let g = b.add_global_class();
            b.class_set_source_lang(g, SourceLang::EcmaScript);
            let ann_cls: ClassHandle = b.add_class("LDeepAnn;");
            let key = b.add_string("next");

            let mut cur_ann = b.create_annotation(
                ann_cls,
                &[AnnotationElemDef {
                    name: key,
                    tag: b'6',
                    value: 1,
                }],
            );
            for i in 0..DEPTH {
                let tag = if i % 2 == 0 { b'G' } else { b'Z' };
                let val = if i % 2 == 0 {
                    AnnotationElemValue::EntityRef(cur_ann.as_raw())
                } else {
                    AnnotationElemValue::EntityArray(vec![cur_ann.as_raw()])
                };
                cur_ann = b.create_annotation_ex(
                    ann_cls,
                    &[AnnotationElemDefEx {
                        name: key,
                        tag,
                        value: val,
                    }],
                );
            }
            b.class_add_annotation(g, cur_ann);

            let mut cur_la = b.add_literal_array("la_leaf");
            b.literal_array_add_integer(cur_la, 42);
            for i in 0..DEPTH {
                let next_la = b.add_literal_array(&format!("la_{i}"));
                b.literal_array_add_literalarray(next_la, cur_la);
                cur_la = next_la;
            }
            let f = b.class_add_field(g, "typeSummaryOffset", Type::U32, AccessFlags::STATIC);
            b.field_set_value_literalarray(f, cur_la).unwrap();

            let p = b.create_proto(Type::Tagged, &[]);
            let m = b.class_add_method(g, "func_main_0", p, AccessFlags::PUBLIC, &[], 1, 0);
            let code_h = b.create_code(&[0x64, 0x65], 1, 0);
            b.code_add_try_block(
                code_h,
                0,
                1,
                &[CatchBlockDef {
                    type_class: None,
                    handler_pc: 1,
                    code_size: 1,
                }],
            );
            b.method_set_code(m, code_h);
            b.method_set_source_lang(m, SourceLang::EcmaScript);

            b.deduplicate();
            let bytes = b.finalize().expect("256k finalize");
            let mut decoded = decode(&bytes).expect("256k decode");
            let global_cls = decoded.class_by_str("L_GLOBAL;").expect("global class");
            assert_eq!(
                global_cls.methods[0].body.as_ref().unwrap().try_blocks,
                vec![TryBlock {
                    start: 0,
                    len: 1,
                    catches: vec![CatchBlock {
                        type_class: None,
                        handler: 1,
                        len: 1,
                    }],
                }]
            );
            let reencoded =
                encode_with_options(&decoded, EncodeOptions::default()).expect("256k re-encode");
            assert!(validate_checksum(&reencoded));
            decoded.strings.drop_index();
        })
        .expect("spawn 256k thread");

    small_stack.join().expect("256k stack thread panicked");
}
