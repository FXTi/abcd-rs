use std::borrow::Cow;
use std::collections::BTreeMap;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use erek_ir::consts::Const;
use erek_ir::function::{Block, FunctionData, Inst, Value, ValueDef};
use erek_ir::id::{BlockId, ClassId, FuncId, InstId, ValueId};
use erek_ir::module::{
    ClassData, ClassRole, EsModule, FunctionKind, ImportDecl, Modifiers, Module, ModuleRecord,
    ModuleRecordKind, ModuleRequest,
};
use erek_ir::op::{CallKind, ModuleVarKind, Op};
use erek_ir::ty::Ty;

use super::{JsBridgeRegistrationSpec, PlatformNameRules, TaintPlatformModel};
use crate::driver::{SinkSpec, SourceSpec, TaintConfig, run_taint};
use crate::summary::{Endpoint, Summary};

#[derive(Debug)]
struct StubRules;

const BAG_PROPS: &[&str] = &["deviceId", "serialNo"];
const BRIDGE_SPECS: &[JsBridgeRegistrationSpec] = &[JsBridgeRegistrationSpec {
    leaf_name: "bindNativeBridge",
    canonical_callee: "HostWebView.bindNativeBridge",
    proxy_obj_arg: 0,
    method_list_arg: Some(2),
}];

impl PlatformNameRules for StubRules {
    fn normalize_specifier<'a>(&self, raw: &'a str) -> Cow<'a, str> {
        if let Some(rest) = raw.strip_prefix("@ext:") {
            Cow::Owned(format!("@ext.{rest}"))
        } else {
            Cow::Borrowed(raw)
        }
    }

    fn default_import_tainted_props(
        &self,
        canon_spec: &str,
        requested_import: Option<&str>,
        actual_binding: Option<&str>,
    ) -> Option<&'static [&'static str]> {
        if canon_spec == "@ext.deviceBag"
            && requested_import.is_none()
            && matches!(actual_binding, None | Some("default" | "*"))
        {
            Some(BAG_PROPS)
        } else {
            None
        }
    }

    fn is_non_escaping_call(&self, cand: &str, _arg_count: usize, _arg0_non_heap: bool) -> bool {
        cand == "@ext.telemetry.log"
    }

    fn returns_async_promise_unless_callback(&self, cand: &str) -> bool {
        cand == "@ext.asyncApi.fetchToken"
    }

    fn jsbridge_registrars(&self) -> &[JsBridgeRegistrationSpec] {
        BRIDGE_SPECS
    }

    fn is_channel_has_method_name(&self, method_name: &str) -> bool {
        matches!(method_name, "Has" | "hasProp" | "HasProp")
    }
}

#[derive(Debug)]
struct StubModel;

impl TaintPlatformModel for StubModel {
    fn name_rules(&self) -> &dyn PlatformNameRules {
        &StubRules
    }

    fn framework_summaries(&self) -> Vec<(&'static str, Option<usize>, Summary)> {
        vec![(
            "@ext.json.encode",
            Some(1),
            Summary::new("@ext.json.encode")
                .flow(Endpoint::Param(0), Endpoint::Return)
                .with_returns_primitive()
                .with_json_stringify_like(),
        )]
    }
}

#[test]
fn platform_name_rules_default_import_bag_and_json_stringify_like_summary() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lapp;");
    let mut cls = ClassData::new(d_rec, d_rec);
    cls.role = ClassRole::ModuleRecord;
    let cid = ClassId::new(0);
    m.classes.push(cls);

    let s_req = m.sym.intern("@ext:deviceBag");
    let s_def = m.sym.intern("default");
    let s_bag = m.sym.intern("bag");
    let s_dev_id = m.sym.intern("deviceId");
    let s_safe_ver = m.sym.intern("osVersion");
    let s_sink = m.sym.intern("sink");
    m.add_module_record(ModuleRecord {
        name: d_rec,
        owner_class: Some(cid),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule {
            module_requests: vec![ModuleRequest {
                specifier: s_req,
                lazy: false,
            }],
            imports: vec![ImportDecl::Regular {
                module_request: s_req,
                import_name: s_def,
                local_name: s_bag,
            }],
            exports: Vec::new(),
        }),
    });

    let fname = m.sym.intern("func_main_0");
    let fid = FuncId::new(0);
    let mut fd = FunctionData::new(cid, fname, FunctionKind::Function);
    fd.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
    let b = BlockId::new(0);
    m.blocks.push(Block::default());
    fd.blocks.push(b);
    for i in 0..3 {
        let pv = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::Param(i),
            ty: Ty::Any,
        });
        fd.params.push(pv);
    }
    m.functions.push(fd);
    m.classes[0].methods.push(fid);

    let push = |m: &mut Module, op: Op, has_res: bool| -> (InstId, ValueId) {
        let iid = InstId::new(m.insts.len() as u32);
        let rv = has_res.then(|| {
            let v = ValueId::new(m.values.len() as u32);
            m.values.push(Value {
                def: ValueDef::Inst(iid),
                ty: Ty::Any,
            });
            v
        });
        m.insts.push(Inst {
            op,
            result: rv,
            block: b,
            loc: None,
        });
        m.blocks[0].insts.push(iid);
        (iid, rv.unwrap_or(ValueId::new(0)))
    };

    let (_, v_bag) = push(
        &mut m,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
        true,
    );
    let (_, v_tainted) = push(
        &mut m,
        Op::LoadProp {
            object: v_bag,
            name: s_dev_id,
        },
        true,
    );
    let (_, v_clean) = push(
        &mut m,
        Op::LoadProp {
            object: v_bag,
            name: s_safe_ver,
        },
        true,
    );
    let (_, v_sink) = push(
        &mut m,
        Op::TryGetGlobal {
            name: s_sink,
            default: None,
        },
        true,
    );
    let (hit_iid, _) = push(
        &mut m,
        Op::Call {
            callee: v_sink,
            this: None,
            args: vec![v_tainted],
            kind: CallKind::Direct,
        },
        false,
    );
    let (clean_iid, _) = push(
        &mut m,
        Op::Call {
            callee: v_sink,
            this: None,
            args: vec![v_clean],
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push(&mut m, Op::Return { value: None }, false);
    let _ = Const::Undefined;

    let cfg = TaintConfig {
        sources: vec![SourceSpec::ModuleImport {
            specifier: "@ext.deviceBag".to_owned(),
            import_name: None,
        }],
        sinks: vec![SinkSpec::Call {
            name: "sink".to_owned(),
        }],
        platform_model: Some(Arc::new(StubModel)),
        ..TaintConfig::default()
    };
    let rep = run_taint(&m, &cfg);
    assert!(rep.hits.iter().any(|h| h.call == hit_iid));
    assert!(!rep.hits.iter().any(|h| h.call == clean_iid));
}

#[test]
fn jsbridge_registrars_async_promise_and_thin_channel_specialization() {
    use crate::reactive::{ChannelDomain, DOMAIN_0_ANY_SYM, ReactiveTaintIndex};
    use erek_ir::op::EnvBase;

    let mut m = Module::new();
    let d_rec = m.sym.intern("Lbridge_thin;");
    let mut cls = ClassData::new(d_rec, d_rec);
    cls.role = ClassRole::ModuleRecord;
    let cid = ClassId::new(0);
    m.classes.push(cls);

    let s_req = m.sym.intern("@ext.asyncApi");
    let s_fetch = m.sym.intern("fetchToken");
    m.add_module_record(ModuleRecord {
        name: d_rec,
        owner_class: Some(cid),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule {
            module_requests: vec![ModuleRequest {
                specifier: s_req,
                lazy: false,
            }],
            imports: vec![ImportDecl::Regular {
                module_request: s_req,
                import_name: s_fetch,
                local_name: s_fetch,
            }],
            exports: Vec::new(),
        }),
    });

    let add_fn =
        |m: &mut Module, name: &str, kind: FunctionKind, n_params: u16| -> (FuncId, BlockId) {
            let fn_sym = m.sym.intern(name);
            let fid = FuncId::new(m.functions.len() as u32);
            let mut fd = FunctionData::new(cid, fn_sym, kind);
            fd.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
            if name == "func_main_0" {
                fd.role = erek_ir::module::FuncRole::ModuleInit;
                if let Some(mrid) = m.classes[cid.index()].module_record
                    && let Some(rec) = m.module_record_mut(mrid)
                {
                    rec.entry_func = Some(fid);
                }
            }
            for i in 0..n_params {
                let pv = ValueId::new(m.values.len() as u32);
                m.values.push(Value {
                    def: ValueDef::Param(i),
                    ty: Ty::Any,
                });
                fd.params.push(pv);
            }
            let bid = BlockId::new(m.blocks.len() as u32);
            m.blocks.push(Block::default());
            fd.blocks.push(bid);
            m.functions.push(fd);
            m.classes[cid.index()].methods.push(fid);
            (fid, bid)
        };
    let push = |m: &mut Module, bid: BlockId, op: Op, has_res: bool| -> (InstId, ValueId) {
        let iid = InstId::new(m.insts.len() as u32);
        let rv = has_res.then(|| {
            let v = ValueId::new(m.values.len() as u32);
            m.values.push(Value {
                def: ValueDef::Inst(iid),
                ty: Ty::Any,
            });
            v
        });
        m.insts.push(Inst {
            op,
            result: rv,
            block: bid,
            loc: None,
        });
        m.blocks[bid.index()].insts.push(iid);
        (iid, rv.unwrap_or(ValueId::new(0)))
    };

    let s_sink = m.sym.intern("sink");
    let s_wv = m.sym.intern("HostWebView");
    let s_bind = m.sym.intern("bindNativeBridge");
    let s_exposed = m.sym.intern("onBridgePayload");
    let s_hidden = m.sym.intern("unlistedMethod");
    let s_store = m.sym.intern("GlobalStore");
    let s_set = m.sym.intern("set");
    let s_get = m.sym.intern("get");
    let s_has_prop = m.sym.intern("hasProp");
    let s_then = m.sym.intern("then");
    let s_k1 = m.sym.intern("chanK1");
    let s_k2 = m.sym.intern("chanK2");
    let c_shape = m.consts.push_object(Vec::new(), Vec::new());
    let c_bridge_name = m.consts.push(Const::String(s_bind));
    let c_exposed = m.consts.push(Const::String(s_exposed));
    let c_k1 = m.consts.push(Const::String(s_k1));
    let c_k2 = m.consts.push(Const::String(s_k2));
    let c_zero = m.consts.push(Const::Int32(0));

    // 1. JSBridge exposed method vs unlisted method:
    let (f_exposed, b_exp) = add_fn(&mut m, "onBridgePayload", FunctionKind::Function, 4);
    let p_exp_arg = m.functions[f_exposed.index()].params[3];
    let (_, v_sink_exp) = push(
        &mut m,
        b_exp,
        Op::TryGetGlobal {
            name: s_sink,
            default: None,
        },
        true,
    );
    let (bridge_hit_iid, _) = push(
        &mut m,
        b_exp,
        Op::Call {
            callee: v_sink_exp,
            this: None,
            args: vec![p_exp_arg],
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push(&mut m, b_exp, Op::Return { value: None }, false);

    let (f_hidden, b_hid) = add_fn(&mut m, "unlistedMethod", FunctionKind::Function, 4);
    let p_hid_arg = m.functions[f_hidden.index()].params[3];
    let (_, v_sink_hid) = push(
        &mut m,
        b_hid,
        Op::TryGetGlobal {
            name: s_sink,
            default: None,
        },
        true,
    );
    let (bridge_clean_iid, _) = push(
        &mut m,
        b_hid,
        Op::Call {
            callee: v_sink_hid,
            this: None,
            args: vec![p_hid_arg],
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push(&mut m, b_hid, Op::Return { value: None }, false);

    // 2. Thin channel writer/reader wrappers (including `GlobalStore.hasProp(k)` via `is_channel_has_method_name`):
    let (f_put, b_put) = add_fn(&mut m, "putHelper", FunctionKind::Function, 5);
    let p_put_k = m.functions[f_put.index()].params[3];
    let p_put_v = m.functions[f_put.index()].params[4];
    let (_, v_gs_w) = push(
        &mut m,
        b_put,
        Op::TryGetGlobal {
            name: s_store,
            default: None,
        },
        true,
    );
    let (_, fn_set) = push(
        &mut m,
        b_put,
        Op::LoadProp {
            object: v_gs_w,
            name: s_set,
        },
        true,
    );
    let (inner_write_iid, _) = push(
        &mut m,
        b_put,
        Op::Call {
            callee: fn_set,
            this: Some(v_gs_w),
            args: vec![p_put_k, p_put_v],
            kind: CallKind::Dynamic,
        },
        false,
    );
    let _ = push(&mut m, b_put, Op::Return { value: None }, false);

    let (f_get, b_get) = add_fn(&mut m, "getHelper", FunctionKind::Function, 4);
    let p_get_this = m.functions[f_get.index()].params[2];
    let p_get_k = m.functions[f_get.index()].params[3];
    let (_, v_gs_r) = push(
        &mut m,
        b_get,
        Op::LoadProp {
            object: p_get_this,
            name: s_store,
        },
        true,
    );
    let (_, fn_has_prop) = push(
        &mut m,
        b_get,
        Op::LoadProp {
            object: v_gs_r,
            name: s_has_prop,
        },
        true,
    );
    let _ = push(
        &mut m,
        b_get,
        Op::Call {
            callee: fn_has_prop,
            this: Some(v_gs_r),
            args: vec![p_get_k],
            kind: CallKind::Dynamic,
        },
        true,
    );
    let (_, fn_get) = push(
        &mut m,
        b_get,
        Op::LoadProp {
            object: v_gs_r,
            name: s_get,
        },
        true,
    );
    let (inner_read_iid, v_got) = push(
        &mut m,
        b_get,
        Op::Call {
            callee: fn_get,
            this: Some(v_gs_r),
            args: vec![p_get_k],
            kind: CallKind::Dynamic,
        },
        true,
    );
    let _ = push(&mut m, b_get, Op::Return { value: Some(v_got) }, false);

    // 3. Promise `.then` callback receiving `@ext.asyncApi.fetchToken()` return taint:
    let (f_then_cb, b_tcb) = add_fn(&mut m, "onToken", FunctionKind::Arrow, 4);
    let p_tok = m.functions[f_then_cb.index()].params[3];
    let (_, v_put_fn) = push(
        &mut m,
        b_tcb,
        Op::DefineFunc {
            body: f_put,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 2,
        },
        true,
    );
    let (_, v_k1_cb) = push(&mut m, b_tcb, Op::LoadConst(c_k1), true);
    let _ = push(
        &mut m,
        b_tcb,
        Op::Call {
            callee: v_put_fn,
            this: None,
            args: vec![v_k1_cb, p_tok],
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push(&mut m, b_tcb, Op::Return { value: None }, false);

    // 4. `func_main_0`: registers JSBridge proxy, invokes `fetchToken().then(onToken)`,
    //    and reads `getHelper("chanK1")` (tainted) vs `getHelper("chanK2")` (clean!).
    let (_f_main, b_main) = add_fn(&mut m, "func_main_0", FunctionKind::Function, 3);
    let (_, v_proxy) = push(&mut m, b_main, Op::AllocObject { shape: c_shape }, true);
    let (_, v_exp_fn) = push(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_exposed,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (_, v_hid_fn) = push(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_hidden,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let _ = push(
        &mut m,
        b_main,
        Op::StoreProp {
            object: v_proxy,
            name: s_exposed,
            value: v_exp_fn,
        },
        false,
    );
    let _ = push(
        &mut m,
        b_main,
        Op::StoreProp {
            object: v_proxy,
            name: s_hidden,
            value: v_hid_fn,
        },
        false,
    );
    let c_methods_arr = m.consts.push_array(vec![c_exposed]);
    let (_, v_methods) = push(
        &mut m,
        b_main,
        Op::AllocArray {
            shape: Some(c_methods_arr),
        },
        true,
    );
    let _ = c_zero;
    let (_, v_wv) = push(
        &mut m,
        b_main,
        Op::TryGetGlobal {
            name: s_wv,
            default: None,
        },
        true,
    );
    let (_, fn_bind) = push(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_wv,
            name: s_bind,
        },
        true,
    );
    let (_, v_bname) = push(&mut m, b_main, Op::LoadConst(c_bridge_name), true);
    let _ = push(
        &mut m,
        b_main,
        Op::Call {
            callee: fn_bind,
            this: Some(v_wv),
            args: vec![v_proxy, v_bname, v_methods],
            kind: CallKind::Dynamic,
        },
        false,
    );

    let (_, v_fetch_fn) = push(
        &mut m,
        b_main,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
        true,
    );
    let (_, v_prom) = push(
        &mut m,
        b_main,
        Op::Call {
            callee: v_fetch_fn,
            this: None,
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
        true,
    );
    let (_, fn_then) = push(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_prom,
            name: s_then,
        },
        true,
    );
    let (_, v_tcb) = push(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_then_cb,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let _ = push(
        &mut m,
        b_main,
        Op::Call {
            callee: fn_then,
            this: Some(v_prom),
            args: vec![v_tcb],
            kind: CallKind::Dynamic,
        },
        true,
    );

    let (_, v_get_fn) = push(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_get,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (_, v_k1) = push(&mut m, b_main, Op::LoadConst(c_k1), true);
    let (_, v_k2) = push(&mut m, b_main, Op::LoadConst(c_k2), true);
    let (_, v_r1) = push(
        &mut m,
        b_main,
        Op::Call {
            callee: v_get_fn,
            this: None,
            args: vec![v_k1],
            kind: CallKind::Direct,
        },
        true,
    );
    let (_, v_r2) = push(
        &mut m,
        b_main,
        Op::Call {
            callee: v_get_fn,
            this: None,
            args: vec![v_k2],
            kind: CallKind::Direct,
        },
        true,
    );
    let (_, v_sink_m) = push(
        &mut m,
        b_main,
        Op::TryGetGlobal {
            name: s_sink,
            default: None,
        },
        true,
    );
    let (chan_hit_iid, _) = push(
        &mut m,
        b_main,
        Op::Call {
            callee: v_sink_m,
            this: None,
            args: vec![v_r1],
            kind: CallKind::Direct,
        },
        false,
    );
    let (chan_clean_iid, _) = push(
        &mut m,
        b_main,
        Op::Call {
            callee: v_sink_m,
            this: None,
            args: vec![v_r2],
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push(&mut m, b_main, Op::Return { value: None }, false);

    #[derive(Debug)]
    struct FullStubModel {
        inner_write_iid: InstId,
        inner_read_iid: InstId,
        p_put_v: ValueId,
        f_get: FuncId,
    }
    impl TaintPlatformModel for FullStubModel {
        fn name_rules(&self) -> &dyn PlatformNameRules {
            &StubRules
        }
        fn build_reactive_taint(
            &self,
            ctx: &super::ReactiveTaintBuildCtx<'_>,
        ) -> ReactiveTaintIndex {
            let mut idx =
                ReactiveTaintIndex::from_reactive_model_bridges(ctx.module, ctx.reactive_model);
            idx.channel_write_calls
                .insert(self.inner_write_iid, vec![(DOMAIN_0_ANY_SYM, self.p_put_v)]);
            idx.channel_value_operands
                .push((DOMAIN_0_ANY_SYM, self.inner_write_iid, self.p_put_v));
            idx.confirmed_channel_writes
                .insert(self.inner_write_iid, ChannelDomain::DOMAIN_0);
            idx.channel_read_calls
                .insert(self.inner_read_iid, DOMAIN_0_ANY_SYM);
            idx.channel_global_readers
                .push((DOMAIN_0_ANY_SYM, self.f_get));
            idx.confirmed_channel_reads
                .insert(self.inner_read_iid, ChannelDomain::DOMAIN_0);
            idx
        }
    }

    let cfg = TaintConfig {
        sources: vec![SourceSpec::CallReturn {
            name: "@ext.asyncApi.fetchToken".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "sink".to_owned(),
        }],
        lifecycle_harness: true,
        platform_model: Some(Arc::new(FullStubModel {
            inner_write_iid,
            inner_read_iid,
            p_put_v,
            f_get,
        })),
        ..TaintConfig::default()
    };
    let rep = run_taint(&m, &cfg);
    assert!(
        rep.hits.iter().any(|h| h.call == bridge_hit_iid),
        "JSBridge listed method must be tainted: {:?}",
        rep.hits
    );
    assert!(
        !rep.hits.iter().any(|h| h.call == bridge_clean_iid),
        "JSBridge unlisted method must stay clean: {:?}",
        rep.hits
    );
    assert!(
        rep.hits.iter().any(|h| h.call == chan_hit_iid),
        "Promise .then + thin channel wrapper chanK1 must reach sink: {:?}",
        rep.hits
    );
    assert!(
        !rep.hits.iter().any(|h| h.call == chan_clean_iid),
        "specialize_thin_channel_wrappers must isolate chanK2 from chanK1: {:?}",
        rep.hits
    );
}

#[test]
fn view_ctx_cannot_be_user_heap_site_consults_live_reactive_index() {
    use crate::platform::test_support::{TestHostModel, channel_wrapper_site};
    use crate::reactive::{ChannelDomain, channel_sym};
    use erek_ir::op::EnvBase;

    let mut m = Module::new();
    let d_rec = m.sym.intern("Lview_ctx_guard;");
    let mut cls = ClassData::new(d_rec, d_rec);
    cls.role = ClassRole::ModuleRecord;
    let cid = ClassId::new(0);
    m.classes.push(cls);

    let add_fn = |m: &mut Module, name: &str, n_params: u16| -> (FuncId, BlockId) {
        let s = m.sym.intern(name);
        let fid = FuncId::new(m.functions.len() as u32);
        let mut fd = FunctionData::new(cid, s, FunctionKind::Function);
        fd.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
        if name == "func_main_0" {
            fd.role = erek_ir::module::FuncRole::ModuleInit;
        }
        for i in 0..n_params {
            let pv = ValueId::new(m.values.len() as u32);
            m.values.push(Value {
                def: ValueDef::Param(i),
                ty: Ty::Any,
            });
            fd.params.push(pv);
        }
        let bid = BlockId::new(m.blocks.len() as u32);
        m.blocks.push(Block::default());
        fd.blocks.push(bid);
        m.functions.push(fd);
        m.classes[cid.index()].methods.push(fid);
        (fid, bid)
    };
    let push = |m: &mut Module, bid: BlockId, op: Op, has_res: bool| -> (InstId, ValueId) {
        let iid = InstId::new(m.insts.len() as u32);
        let rv = has_res.then(|| {
            let v = ValueId::new(m.values.len() as u32);
            m.values.push(Value {
                def: ValueDef::Inst(iid),
                ty: Ty::Any,
            });
            v
        });
        m.insts.push(Inst {
            op,
            result: rv,
            block: bid,
            loc: None,
        });
        m.blocks[bid.index()].insts.push(iid);
        (iid, rv.unwrap_or(ValueId::new(0)))
    };

    let c_zero = m.consts.push(Const::Int32(0));
    let c_shape = m.consts.push_object(Vec::new(), Vec::new());
    let s_key = m.sym.intern("sharedKey");

    // `wrapStub` returns primitive `0`, BUT its call site in `func_main_0` is modeled
    // as a channel-backed reactive read in Phase 1 (`channel_read_calls` + `wrapper_calls`),
    // so `is_modeled_reactive_ctr_call` MUST prevent `cannot_be_user_heap_site` from
    // misclassifying its result as primitive during `populate_reactive_view_edges`!
    let (f_wrap_stub, b_stub) = add_fn(&mut m, "wrapStub", 3);
    let (_, v_stub_ret) = push(&mut m, b_stub, Op::LoadConst(c_zero), true);
    let _ = push(
        &mut m,
        b_stub,
        Op::Return {
            value: Some(v_stub_ret),
        },
        false,
    );

    // `plainStub` and `wrapStub` have identical IR bodies (`return 0`), except `wrap_call_iid`
    // is registered in Phase 1 `channel_read_calls` (`is_modeled_reactive_ctr_call == true`).
    // Inside `populate_reactive_view_edges`, `plainStub()` is provably primitive (`true`),
    // whereas `wrapStub()` MUST return `false` because `self.reactive` is live and bitset-synced!
    let (f_plain_stub, b_plain) = add_fn(&mut m, "plainStub", 3);
    let (_, v_plain_ret) = push(&mut m, b_plain, Op::LoadConst(c_zero), true);
    let _ = push(
        &mut m,
        b_plain,
        Op::Return {
            value: Some(v_plain_ret),
        },
        false,
    );

    let (f_main, b_main) = add_fn(&mut m, "func_main_0", 3);
    m.add_module_record(ModuleRecord {
        name: d_rec,
        owner_class: Some(cid),
        entry_func: Some(f_main),
        kind: ModuleRecordKind::Esm(EsModule::default()),
    });
    let (_, v_const) = push(&mut m, b_main, Op::LoadConst(c_zero), true);
    let (_, v_obj) = push(&mut m, b_main, Op::AllocObject { shape: c_shape }, true);
    let (_, v_plain_fn) = push(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_plain_stub,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let (_plain_call_iid, v_plain_res) = push(
        &mut m,
        b_main,
        Op::Call {
            callee: v_plain_fn,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        true,
    );
    let (_, v_wrap_fn) = push(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_wrap_stub,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let (wrap_call_iid, v_chan_res) = push(
        &mut m,
        b_main,
        Op::Call {
            callee: v_wrap_fn,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        true,
    );
    let _ = push(&mut m, b_main, Op::Return { value: None }, false);

    let ran_hook = Arc::new(AtomicBool::new(false));
    let ran_hook_ref = Arc::clone(&ran_hook);
    let chan_sym = channel_sym(ChannelDomain::DOMAIN_0, s_key);
    let model = TestHostModel::new()
        .with_reactive_model(move |_m, _links, rm| {
            rm.wrapper_calls.insert(
                wrap_call_iid,
                channel_wrapper_site(f_main, ChannelDomain::DOMAIN_0, Some(s_key), None, false),
            );
        })
        .with_taint(move |_ctx, idx| {
            idx.channel_read_calls.insert(wrap_call_iid, chan_sym);
        })
        .with_view_edges(
            move |ctx, _idx, _edges: &mut BTreeMap<InstId, Vec<FuncId>>| {
                assert!(ctx.cannot_be_user_heap_site(v_const));
                assert!(!ctx.cannot_be_user_heap_site(v_obj));
                assert!(
                    ctx.cannot_be_user_heap_site(v_plain_res),
                    "unmodeled body returning 0 must be recognized as primitive"
                );
                assert!(
                    !ctx.cannot_be_user_heap_site(v_chan_res),
                    "modeled Phase-1 reactive CTR call must NOT be misclassified as primitive when self.reactive is live"
                );
                ran_hook_ref.store(true, Ordering::SeqCst);
            },
        )
        .into_arc();

    let cfg = TaintConfig {
        platform_model: Some(model),
        lifecycle_harness: false,
        ..TaintConfig::default()
    };
    let _ = run_taint(&m, &cfg);
    assert!(ran_hook.load(Ordering::SeqCst));
}

#[test]
fn domain_0_handle_new_inits_propagates_property_bag_symmetrically() {
    use crate::platform::test_support::TestHostModel;
    use crate::reactive::{ChannelDomain, channel_sym};
    use erek_analysis::callgraph::reactive::ChannelApiCall;

    let mut m = Module::new();
    let d_rec = m.sym.intern("Ld0_handle_init;");
    let mut cls = ClassData::new(d_rec, d_rec);
    cls.role = ClassRole::ModuleRecord;
    let cid = ClassId::new(0);
    m.classes.push(cls);

    let fname = m.sym.intern("func_main_0");
    let fid = FuncId::new(0);
    let mut fd = FunctionData::new(cid, fname, FunctionKind::Function);
    fd.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
    fd.role = erek_ir::module::FuncRole::ModuleInit;
    for i in 0..3 {
        let pv = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::Param(i),
            ty: Ty::Any,
        });
        fd.params.push(pv);
    }
    let b0 = BlockId::new(0);
    m.blocks.push(Block::default());
    fd.blocks.push(b0);
    m.functions.push(fd);
    m.classes[0].methods.push(fid);

    let push = |m: &mut Module, op: Op, has_res: bool| -> (InstId, ValueId) {
        let iid = InstId::new(m.insts.len() as u32);
        let rv = has_res.then(|| {
            let v = ValueId::new(m.values.len() as u32);
            m.values.push(Value {
                def: ValueDef::Inst(iid),
                ty: Ty::Any,
            });
            v
        });
        m.insts.push(Inst {
            op,
            result: rv,
            block: b0,
            loc: None,
        });
        m.blocks[0].insts.push(iid);
        (iid, rv.unwrap_or(ValueId::new(0)))
    };

    let s_src = m.sym.intern("TAINT_SRC");
    let s_sink = m.sym.intern("sink");
    let s_handle_ctor = m.sym.intern("Domain0ChannelHandle");
    let s_store = m.sym.intern("GlobalChannel");
    let s_get = m.sym.intern("get");
    let s_tok = m.sym.intern("token");
    let s_clean = m.sym.intern("other");
    let c_shape = m.consts.push_object(Vec::new(), Vec::new());
    let c_tok = m.consts.push(Const::String(s_tok));
    let c_clean = m.consts.push(Const::String(s_clean));

    let (_, v_src) = push(
        &mut m,
        Op::TryGetGlobal {
            name: s_src,
            default: None,
        },
        true,
    );
    let (_, v_bag) = push(&mut m, Op::AllocObject { shape: c_shape }, true);
    let _ = push(
        &mut m,
        Op::StoreProp {
            object: v_bag,
            name: s_tok,
            value: v_src,
        },
        false,
    );
    let (_, v_ctor) = push(
        &mut m,
        Op::TryGetGlobal {
            name: s_handle_ctor,
            default: None,
        },
        true,
    );
    let (new_iid, _) = push(
        &mut m,
        Op::Call {
            callee: v_ctor,
            this: None,
            args: vec![v_bag],
            kind: CallKind::New,
        },
        true,
    );
    let (_, v_store) = push(
        &mut m,
        Op::TryGetGlobal {
            name: s_store,
            default: None,
        },
        true,
    );
    let (_, fn_get) = push(
        &mut m,
        Op::LoadProp {
            object: v_store,
            name: s_get,
        },
        true,
    );
    let (_, v_k_tok) = push(&mut m, Op::LoadConst(c_tok), true);
    let (_, v_k_clean) = push(&mut m, Op::LoadConst(c_clean), true);
    let (read_tok_iid, v_got_tok) = push(
        &mut m,
        Op::Call {
            callee: fn_get,
            this: Some(v_store),
            args: vec![v_k_tok],
            kind: CallKind::Dynamic,
        },
        true,
    );
    let (read_clean_iid, v_got_clean) = push(
        &mut m,
        Op::Call {
            callee: fn_get,
            this: Some(v_store),
            args: vec![v_k_clean],
            kind: CallKind::Dynamic,
        },
        true,
    );
    let (_, v_sink) = push(
        &mut m,
        Op::TryGetGlobal {
            name: s_sink,
            default: None,
        },
        true,
    );
    let (hit_iid, _) = push(
        &mut m,
        Op::Call {
            callee: v_sink,
            this: None,
            args: vec![v_got_tok],
            kind: CallKind::Direct,
        },
        false,
    );
    let (clean_iid, _) = push(
        &mut m,
        Op::Call {
            callee: v_sink,
            this: None,
            args: vec![v_got_clean],
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push(&mut m, Op::Return { value: None }, false);

    let tok_chan = channel_sym(ChannelDomain::DOMAIN_0, s_tok);
    let clean_chan = channel_sym(ChannelDomain::DOMAIN_0, s_clean);
    let model = TestHostModel::new()
        .with_reactive_model(move |_m, _links, rm| {
            rm.channel_api_calls.insert(
                new_iid,
                ChannelApiCall::NewHandle {
                    domain: ChannelDomain::DOMAIN_0,
                    init_obj: Some(v_bag),
                },
            );
            rm.channel_api_calls.insert(
                read_tok_iid,
                ChannelApiCall::Read {
                    domain: ChannelDomain::DOMAIN_0,
                    key: Some(s_tok),
                },
            );
            rm.channel_api_calls.insert(
                read_clean_iid,
                ChannelApiCall::Read {
                    domain: ChannelDomain::DOMAIN_0,
                    key: Some(s_clean),
                },
            );
            rm.all_channel_writer_funcs[0] = Box::new([fid]);
            rm.dyn_channel_writer_funcs[0] = Box::new([fid]);
            rm.channel_write_site_count[0] = 1;
            rm.dyn_channel_write_site_count[0] = 1;
        })
        .with_taint(move |_ctx, idx| {
            idx.handle_new_inits
                .insert(new_iid, (ChannelDomain::DOMAIN_0, v_bag));
            idx.channel_read_calls.insert(read_tok_iid, tok_chan);
            idx.channel_read_calls.insert(read_clean_iid, clean_chan);
            idx.channel_global_readers.push((tok_chan, fid));
            idx.channel_global_readers.push((clean_chan, fid));
        })
        .into_arc();

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_SRC".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "sink".to_owned(),
        }],
        lifecycle_harness: false,
        platform_model: Some(model),
        ..TaintConfig::default()
    };
    let rep = run_taint(&m, &cfg);
    assert!(
        rep.hits.iter().any(|h| h.call == hit_iid),
        "DOMAIN_0 handle_new_inits property `token` must reach DOMAIN_0 reader: {:?}",
        rep.hits
    );
    assert!(
        !rep.hits.iter().any(|h| h.call == clean_iid),
        "DOMAIN_0 handle_new_inits must keep unrelated `other` key clean: {:?}",
        rep.hits
    );
}
