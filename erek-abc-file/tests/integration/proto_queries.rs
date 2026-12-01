use erek_abc_file::{AccessFlags, Builder, Type, decode};

#[test]
fn proto_queries_preserve_arguments_in_any_order() {
    let mut builder = Builder::new();
    builder.set_api(9, "");
    let class = builder.add_global_class();
    let args = [Type::I32, Type::F64, Type::Bool, Type::I64, Type::U8];
    let proto = builder.create_proto(Type::Tagged, &args);
    let (code, _) = erek_abc_isa::encode(&[erek_abc_isa::Bytecode::Returnundefined]).unwrap();
    builder.class_add_method(
        class,
        "f",
        proto,
        AccessFlags::STATIC,
        &code,
        0,
        args.len() as u32,
    );
    let bytes = builder.finalize().unwrap();
    let file = decode(&bytes).unwrap();
    let method = file.all_methods().next().unwrap().1;
    assert_eq!(method.arg_types, args);
}
