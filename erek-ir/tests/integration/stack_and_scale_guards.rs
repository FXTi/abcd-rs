//! 256 KiB small-stack and deep-chain scale guards across CFG, ConstPool, Ty, Switch, and remap.

use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

use erek_ir::{
    BlockId, Const, DomTree, DynPrim, Edge, EdgeKind, EnvBase, ExceptionHandlerMap,
    FragmentRemapper, LexEnvKind, NormalSuccs, Op, SwitchData, Ty, ValueId,
    modules_structurally_eq, normal_succs, remap_module_body, verify_func, verify_module,
};

use crate::common::{
    add_block, add_exc_param, add_func, add_param, add_try, emit, emit_void, link, mk_module,
};

#[test]
fn scale_256kib_stack_cfg_const_and_ty_chains() {
    let handle = std::thread::Builder::new()
        .name("ir-scale-256k".into())
        .stack_size(256 * 1024)
        .spawn(|| {
            // 1. 10,000-block linear & reverse-numbered chain through DomTree + verify_func.
            let mut m = mk_module();
            let f = add_func(&mut m);
            let entry = m.func(f).unwrap().blocks[0];
            let n = 10_000usize;
            let mut blocks = Vec::with_capacity(n);
            blocks.push(entry);
            for _ in 1..n {
                blocks.push(add_block(&mut m, f));
            }
            // Reverse arena listing order for blocks[1..] to stress RPO + CHK intersect!
            m.func_mut(f).unwrap().blocks[1..].reverse();
            let ordered: Vec<BlockId> = blocks;
            let c0 = m.consts.intern(Const::number(1.0));
            let v0 = emit(
                &mut m,
                ordered[0],
                Op::LoadConst(c0),
                Ty::DynPrim(DynPrim::Number),
            );
            for i in 0..(n - 1) {
                emit_void(
                    &mut m,
                    ordered[i],
                    Op::Branch {
                        dest: ordered[i + 1],
                    },
                );
                link(&mut m, ordered[i], ordered[i + 1], EdgeKind::Normal);
            }
            emit_void(&mut m, ordered[n - 1], Op::Return { value: Some(v0) });

            let dt = DomTree::compute_normal(&m, f).unwrap();
            assert_eq!(dt.rpo().len(), n);
            assert!(dt.dominates(ordered[0], ordered[n - 1]));
            assert_eq!(dt.idom(ordered[n - 1]), Some(ordered[n - 2]));
            let r = verify_func(&m, f);
            assert!(r.is_ok(), "10k chain verify errors: {:?}", r.errors);

            // 2. Catch handler with 2,000 protected predecessors and 16 phis.
            let mut mh = mk_module();
            let fh = add_func(&mut mh);
            let eh = mh.func(fh).unwrap().blocks[0];
            let p_count = 2_000usize;
            let mut p_blocks = Vec::with_capacity(p_count);
            p_blocks.push(eh);
            for _ in 1..p_count {
                p_blocks.push(add_block(&mut mh, fh));
            }
            let handler = add_block(&mut mh, fh);
            let c_init = mh.consts.intern(Const::number(0.0));
            let v_init = emit(
                &mut mh,
                eh,
                Op::LoadConst(c_init),
                Ty::DynPrim(DynPrim::Number),
            );
            for i in 0..(p_count - 1) {
                emit_void(
                    &mut mh,
                    p_blocks[i],
                    Op::Branch {
                        dest: p_blocks[i + 1],
                    },
                );
                link(&mut mh, p_blocks[i], p_blocks[i + 1], EdgeKind::Normal);
            }
            emit_void(
                &mut mh,
                p_blocks[p_count - 1],
                Op::Return {
                    value: Some(v_init),
                },
            );
            let exc = add_exc_param(&mut mh, handler);
            add_try(&mut mh, fh, p_blocks.clone(), handler, exc);
            let phi_entries: Vec<(Edge, ValueId)> = p_blocks
                .iter()
                .map(|&pb| {
                    (
                        Edge {
                            from: pb,
                            kind: EdgeKind::Exceptional,
                        },
                        v_init,
                    )
                })
                .collect();
            let mut last_phi = v_init;
            for _ in 0..16 {
                last_phi = emit(
                    &mut mh,
                    handler,
                    Op::Phi {
                        entries: phi_entries.clone(),
                    },
                    Ty::Any,
                );
            }
            emit_void(
                &mut mh,
                handler,
                Op::Return {
                    value: Some(last_phi),
                },
            );
            let emap = ExceptionHandlerMap::build(&mh, fh).unwrap();
            assert_eq!(emap.handlers_of(eh), &[handler]);
            assert!(verify_func(&mh, fh).is_ok());

            // 3. 10,000-deep Const::ArrayLiteral chain through verify_module.
            let mut mc = mk_module();
            let fc = add_func(&mut mc);
            let ec = mc.func(fc).unwrap().blocks[0];
            emit_void(&mut mc, ec, Op::Return { value: None });
            let mut prev_cid = mc.consts.push(Const::Null);
            for _ in 0..10_000 {
                prev_cid = mc.consts.push_array(vec![prev_cid]);
            }
            assert!(verify_module(&mc).is_ok());

            // 4. 10,000-deep nested raw `Ty::Union` + canonical `Ty::union`:
            //    clone, ==, Hash, Debug, canonicalize, and Drop on 256 KiB stack.
            let mut deep_ty = Ty::DynPrim(DynPrim::Number);
            for _ in 0..10_000 {
                deep_ty = Ty::Union(Box::new([deep_ty]));
            }
            let cloned_ty = deep_ty.clone();
            assert_eq!(deep_ty, cloned_ty);
            let mut hasher1 = DefaultHasher::new();
            let mut hasher2 = DefaultHasher::new();
            deep_ty.hash(&mut hasher1);
            cloned_ty.hash(&mut hasher2);
            assert_eq!(hasher1.finish(), hasher2.finish());
            let dbg = format!("{deep_ty:?}");
            assert!(dbg.starts_with("Union([Union(["));
            assert_eq!(Ty::union([cloned_ty]), Ty::DynPrim(DynPrim::Number));
            drop(deep_ty);

            // 5. 1,024-case `Op::Switch` + 1,000-step `EnvBase::Value` chain through
            //    `normal_succs`, `DomTree`, `verify_module`, `remap_module_body`, and
            //    `modules_structurally_eq` on a 256 KiB stack.
            let mut ms = mk_module();
            let fs = add_func(&mut ms);
            let es = ms.func(fs).unwrap().blocks[0];
            let disc = add_param(&mut ms, fs, 0, Ty::Any);
            let mut env_chain = emit(
                &mut ms,
                es,
                Op::GetEnv {
                    env: EnvBase::Current,
                    level: 0,
                },
                Ty::Any,
            );
            for _ in 0..1_000 {
                env_chain = emit(
                    &mut ms,
                    es,
                    Op::NewLexEnv {
                        parent: EnvBase::Value(env_chain),
                        num_vars: 1,
                        kind: LexEnvKind::Plain,
                    },
                    Ty::Any,
                );
            }
            let case_count = 1_024usize;
            let mut cases = Vec::with_capacity(case_count);
            for idx in 0..case_count {
                let cid = ms.consts.intern(Const::Int64(idx as i64));
                let target = add_block(&mut ms, fs);
                link(&mut ms, es, target, EdgeKind::Normal);
                let loaded = emit(
                    &mut ms,
                    target,
                    Op::GetLexVar {
                        env: EnvBase::Value(env_chain),
                        level: 0,
                        slot: 0,
                        kind: LexEnvKind::Plain,
                    },
                    Ty::Any,
                );
                emit_void(
                    &mut ms,
                    target,
                    Op::Return {
                        value: Some(loaded),
                    },
                );
                cases.push((cid, target));
            }
            let default_dest = add_block(&mut ms, fs);
            link(&mut ms, es, default_dest, EdgeKind::Normal);
            emit_void(
                &mut ms,
                default_dest,
                Op::Return {
                    value: Some(env_chain),
                },
            );
            let sw_iid = emit_void(
                &mut ms,
                es,
                Op::Switch(Box::new(SwitchData {
                    discriminant: disc,
                    cases,
                    default_dest,
                })),
            );
            let succs = normal_succs(&ms.inst(sw_iid).unwrap().op);
            assert!(matches!(succs, NormalSuccs::Spill(_)));
            assert_eq!(succs.len(), case_count + 1);
            let dts = DomTree::compute_normal(&ms, fs).unwrap();
            assert_eq!(dts.idom(default_dest), Some(es));
            let rs = verify_module(&ms);
            assert!(
                rs.is_ok(),
                "switch+env scale verify errors: {:?}",
                rs.errors
            );
            let mut ms_copy = ms.clone();
            let mut id_remapper = FragmentRemapper::default();
            remap_module_body(&mut ms_copy, &mut id_remapper);
            assert_eq!(modules_structurally_eq(&ms, &ms_copy), Ok(()));
        })
        .unwrap();
    handle.join().unwrap();
}
