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

#[test]
fn all_four_channel_domains_propagate_named_and_wildcard_without_cross_domain_leak() {
    use crate::platform::test_support::TestHostModel;
    use crate::reactive::{ChannelDomain, channel_any_sym, channel_sym};
    use erek_analysis::callgraph::reactive::ChannelApiCall;

    for lifecycle_harness in [false, true] {
        for write_dom in ChannelDomain::ALL {
            for use_dynamic_write in [false, true] {
                let mut m = Module::new();
                let d_rec0 = m.sym.intern("Lfour_domain_writer;");
                let mut cls0 = ClassData::new(d_rec0, d_rec0);
                cls0.role = ClassRole::ModuleRecord;
                let cid0 = ClassId::new(0);
                m.classes.push(cls0);

                let d_rec1 = m.sym.intern("Lfour_domain_reader;");
                let mut cls1 = ClassData::new(d_rec1, d_rec1);
                cls1.role = ClassRole::ModuleRecord;
                let cid1 = ClassId::new(1);
                m.classes.push(cls1);

                let mk_func = |m: &mut Module,
                               cid: ClassId,
                               name: &str,
                               role: erek_ir::module::FuncRole|
                 -> (FuncId, BlockId) {
                    let s = m.sym.intern(name);
                    let fid = FuncId::new(m.functions.len() as u32);
                    let mut fd = FunctionData::new(cid, s, FunctionKind::Function);
                    fd.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
                    fd.role = role;
                    for i in 0..3 {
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

                let (f_writer, b_writer) = mk_func(
                    &mut m,
                    cid0,
                    "entry_writer",
                    erek_ir::module::FuncRole::ModuleInit,
                );
                let (f_reader, b_reader) = mk_func(
                    &mut m,
                    cid1,
                    "entry_reader",
                    erek_ir::module::FuncRole::ModuleInit,
                );
                m.add_module_record(ModuleRecord {
                    name: d_rec0,
                    owner_class: Some(cid0),
                    entry_func: Some(f_writer),
                    kind: ModuleRecordKind::Esm(EsModule {
                        imports: Vec::new(),
                        exports: Vec::new(),
                        module_requests: Vec::new(),
                    }),
                });
                m.add_module_record(ModuleRecord {
                    name: d_rec1,
                    owner_class: Some(cid1),
                    entry_func: Some(f_reader),
                    kind: ModuleRecordKind::Esm(EsModule {
                        imports: Vec::new(),
                        exports: Vec::new(),
                        module_requests: Vec::new(),
                    }),
                });

                let push_in =
                    |m: &mut Module, block: BlockId, op: Op, has_res: bool| -> (InstId, ValueId) {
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
                            block,
                            loc: None,
                        });
                        m.blocks[block.index()].insts.push(iid);
                        (iid, rv.unwrap_or(ValueId::new(0)))
                    };

                let s_src = m.sym.intern("TAINT_SRC");
                let s_sink = m.sym.intern("sink");
                let s_chan_api = m.sym.intern("ChanStoreApi");
                let s_put = m.sym.intern("put");
                let s_get = m.sym.intern("get");
                let s_dyn_k = m.sym.intern("DYN_KEY");
                let s_key = m.sym.intern("shared_key");
                let s_other = m.sym.intern("other_key");
                let c_key = m.consts.push(Const::String(s_key));
                let c_other = m.consts.push(Const::String(s_other));

                // Writer function: writes tainted value into `write_dom` under `s_key` or dynamic key.
                let (_, v_src) = push_in(
                    &mut m,
                    b_writer,
                    Op::TryGetGlobal {
                        name: s_src,
                        default: None,
                    },
                    true,
                );
                let (_, v_api_w) = push_in(
                    &mut m,
                    b_writer,
                    Op::TryGetGlobal {
                        name: s_chan_api,
                        default: None,
                    },
                    true,
                );
                let (_, fn_put) = push_in(
                    &mut m,
                    b_writer,
                    Op::LoadProp {
                        object: v_api_w,
                        name: s_put,
                    },
                    true,
                );
                let (_, v_wk) = if use_dynamic_write {
                    push_in(
                        &mut m,
                        b_writer,
                        Op::TryGetGlobal {
                            name: s_dyn_k,
                            default: None,
                        },
                        true,
                    )
                } else {
                    push_in(&mut m, b_writer, Op::LoadConst(c_key), true)
                };
                let (write_iid, _) = push_in(
                    &mut m,
                    b_writer,
                    Op::Call {
                        callee: fn_put,
                        this: Some(v_api_w),
                        args: vec![v_wk, v_src],
                        kind: CallKind::Dynamic,
                    },
                    false,
                );
                if !lifecycle_harness {
                    let (_, fn_reader_ref) = push_in(
                        &mut m,
                        b_writer,
                        Op::DefineFunc {
                            body: f_reader,
                            length: 0,
                            captures: Vec::new(),
                            env: erek_ir::EnvBase::Current,
                        },
                        true,
                    );
                    let _ = push_in(
                        &mut m,
                        b_writer,
                        Op::Call {
                            callee: fn_reader_ref,
                            this: None,
                            args: Vec::new(),
                            kind: CallKind::Direct,
                        },
                        false,
                    );
                }
                let _ = push_in(&mut m, b_writer, Op::Return { value: None }, false);

                // Reader function: probes named `s_key`, named `s_other`, and dynamic key across all 4 domains.
                let (_, v_api_r) = push_in(
                    &mut m,
                    b_reader,
                    Op::TryGetGlobal {
                        name: s_chan_api,
                        default: None,
                    },
                    true,
                );
                let (_, fn_get) = push_in(
                    &mut m,
                    b_reader,
                    Op::LoadProp {
                        object: v_api_r,
                        name: s_get,
                    },
                    true,
                );
                let (_, v_rk_same) = push_in(&mut m, b_reader, Op::LoadConst(c_key), true);
                let (_, v_rk_other) = push_in(&mut m, b_reader, Op::LoadConst(c_other), true);
                let (_, v_rk_dyn) = push_in(
                    &mut m,
                    b_reader,
                    Op::TryGetGlobal {
                        name: s_dyn_k,
                        default: None,
                    },
                    true,
                );
                let (_, v_sink) = push_in(
                    &mut m,
                    b_reader,
                    Op::TryGetGlobal {
                        name: s_sink,
                        default: None,
                    },
                    true,
                );

                let mut read_specs: Vec<(ChannelDomain, InstId, Option<erek_ir::Sym>, InstId)> =
                    Vec::new();
                for dom in ChannelDomain::ALL {
                    for (key_opt, key_val) in [
                        (Some(s_key), v_rk_same),
                        (Some(s_other), v_rk_other),
                        (None, v_rk_dyn),
                    ] {
                        let (read_iid, v_got) = push_in(
                            &mut m,
                            b_reader,
                            Op::Call {
                                callee: fn_get,
                                this: Some(v_api_r),
                                args: vec![key_val],
                                kind: CallKind::Dynamic,
                            },
                            true,
                        );
                        let (sink_iid, _) = push_in(
                            &mut m,
                            b_reader,
                            Op::Call {
                                callee: v_sink,
                                this: None,
                                args: vec![v_got],
                                kind: CallKind::Direct,
                            },
                            false,
                        );
                        read_specs.push((dom, read_iid, key_opt, sink_iid));
                    }
                }
                let _ = push_in(&mut m, b_reader, Op::Return { value: None }, false);

                let read_specs_rm = read_specs.clone();
                let read_specs_ti = read_specs.clone();
                let write_key_opt = (!use_dynamic_write).then_some(s_key);
                let write_csym = if use_dynamic_write {
                    channel_any_sym(write_dom)
                } else {
                    channel_sym(write_dom, s_key)
                };

                let model = TestHostModel::new()
                    .with_reactive_model(move |_m, _links, rm| {
                        rm.channel_api_calls.insert(
                            write_iid,
                            ChannelApiCall::Write {
                                domain: write_dom,
                                key: write_key_opt,
                                value: v_src,
                            },
                        );
                        rm.all_channel_writer_funcs[write_dom.idx()] = Box::new([f_writer]);
                        rm.channel_write_site_count[write_dom.idx()] = 1;
                        if use_dynamic_write {
                            rm.dyn_channel_writer_funcs[write_dom.idx()] = Box::new([f_writer]);
                            rm.dyn_channel_write_site_count[write_dom.idx()] = 1;
                        }
                        for &(dom, read_iid, key_opt, _) in &read_specs_rm {
                            rm.channel_api_calls.insert(
                                read_iid,
                                ChannelApiCall::Read {
                                    domain: dom,
                                    key: key_opt,
                                },
                            );
                            rm.has_any_dyn_channel_read[dom.idx()] = true;
                        }
                    })
                    .with_taint(move |_ctx, idx| {
                        idx.channel_write_calls
                            .insert(write_iid, vec![(write_csym, v_src)]);
                        idx.confirmed_channel_writes.insert(write_iid, write_dom);
                        idx.channel_value_operands
                            .push((write_csym, write_iid, v_src));
                        if use_dynamic_write {
                            idx.set_dynamic_writer(write_dom);
                        }
                        for &(dom, read_iid, key_opt, _) in &read_specs_ti {
                            let rsym = key_opt
                                .map_or_else(|| channel_any_sym(dom), |k| channel_sym(dom, k));
                            idx.channel_read_calls.insert(read_iid, rsym);
                            idx.confirmed_channel_reads.insert(read_iid, dom);
                            idx.channel_global_readers.push((rsym, f_reader));
                            if key_opt.is_none() {
                                idx.push_dynamic_reader(dom, f_reader);
                            }
                        }
                    })
                    .into_arc();

                let cfg = TaintConfig {
                    sources: vec![SourceSpec::GlobalLoad {
                        name: "TAINT_SRC".to_owned(),
                    }],
                    sinks: vec![SinkSpec::Call {
                        name: "sink".to_owned(),
                    }],
                    lifecycle_harness,
                    platform_model: Some(model),
                    ..TaintConfig::default()
                };
                let rep = run_taint(&m, &cfg);

                for &(dom, _, key_opt, sink_iid) in &read_specs {
                    let expected_hit = dom == write_dom
                        && (use_dynamic_write || key_opt.is_none() || key_opt == Some(s_key));
                    let got_hit = rep.hits.iter().any(|h| h.call == sink_iid);
                    assert_eq!(
                        got_hit, expected_hit,
                        "mismatch for lifecycle_harness={lifecycle_harness}, write_dom={write_dom:?}, \
                         use_dynamic_write={use_dynamic_write}, read_dom={dom:?}, key_opt={key_opt:?}: hits={:?}",
                        rep.hits
                    );
                }
            }
        }
    }
}

#[test]
fn domain_3_scoped_handle_new_and_init_bag_propagates_without_domain_1_leak() {
    use crate::platform::test_support::TestHostModel;
    use crate::reactive::{ChannelDomain, channel_sym};
    use erek_analysis::callgraph::reactive::ChannelApiCall;

    let mut m = Module::new();
    let d_rec = m.sym.intern("Ld3_handle_init;");
    let mut cls = ClassData::new(d_rec, d_rec);
    cls.role = ClassRole::ModuleRecord;
    let cid = ClassId::new(0);
    m.classes.push(cls);

    let fname = m.sym.intern("entry_d3");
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
    let s_handle_ctor = m.sym.intern("ScopedChan3");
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
    let (_, fn_ctor) = push(
        &mut m,
        Op::TryGetGlobal {
            name: s_handle_ctor,
            default: None,
        },
        true,
    );
    let (new_iid, v_handle) = push(
        &mut m,
        Op::Call {
            callee: fn_ctor,
            this: None,
            args: vec![v_bag],
            kind: CallKind::New,
        },
        true,
    );
    let (_, fn_get) = push(
        &mut m,
        Op::LoadProp {
            object: v_handle,
            name: s_get,
        },
        true,
    );
    let (_, v_k_tok) = push(&mut m, Op::LoadConst(c_tok), true);
    let (_, v_k_clean) = push(&mut m, Op::LoadConst(c_clean), true);
    let (read_d3_tok, v_d3_tok) = push(
        &mut m,
        Op::Call {
            callee: fn_get,
            this: Some(v_handle),
            args: vec![v_k_tok],
            kind: CallKind::Dynamic,
        },
        true,
    );
    let (read_d3_clean, v_d3_clean) = push(
        &mut m,
        Op::Call {
            callee: fn_get,
            this: Some(v_handle),
            args: vec![v_k_clean],
            kind: CallKind::Dynamic,
        },
        true,
    );
    let (read_d1_tok, v_d1_tok) = push(
        &mut m,
        Op::Call {
            callee: fn_get,
            this: Some(v_handle),
            args: vec![v_k_tok],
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
    let (hit_d3_iid, _) = push(
        &mut m,
        Op::Call {
            callee: v_sink,
            this: None,
            args: vec![v_d3_tok],
            kind: CallKind::Direct,
        },
        false,
    );
    let (clean_d3_iid, _) = push(
        &mut m,
        Op::Call {
            callee: v_sink,
            this: None,
            args: vec![v_d3_clean],
            kind: CallKind::Direct,
        },
        false,
    );
    let (clean_d1_iid, _) = push(
        &mut m,
        Op::Call {
            callee: v_sink,
            this: None,
            args: vec![v_d1_tok],
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push(&mut m, Op::Return { value: None }, false);

    let d3_tok = channel_sym(ChannelDomain::DOMAIN_3, s_tok);
    let d3_clean = channel_sym(ChannelDomain::DOMAIN_3, s_clean);
    let d1_tok = channel_sym(ChannelDomain::DOMAIN_1, s_tok);

    let model = TestHostModel::new()
        .with_reactive_model(move |_m, _links, rm| {
            rm.channel_api_calls.insert(
                new_iid,
                ChannelApiCall::NewHandle {
                    domain: ChannelDomain::DOMAIN_3,
                    init_obj: Some(v_bag),
                },
            );
            rm.channel_api_calls.insert(
                read_d3_tok,
                ChannelApiCall::Read {
                    domain: ChannelDomain::DOMAIN_3,
                    key: Some(s_tok),
                },
            );
            rm.channel_api_calls.insert(
                read_d3_clean,
                ChannelApiCall::Read {
                    domain: ChannelDomain::DOMAIN_3,
                    key: Some(s_clean),
                },
            );
            rm.channel_api_calls.insert(
                read_d1_tok,
                ChannelApiCall::Read {
                    domain: ChannelDomain::DOMAIN_1,
                    key: Some(s_tok),
                },
            );
            rm.all_channel_writer_funcs[ChannelDomain::DOMAIN_3.idx()] = Box::new([fid]);
            rm.dyn_channel_writer_funcs[ChannelDomain::DOMAIN_3.idx()] = Box::new([fid]);
            rm.channel_write_site_count[ChannelDomain::DOMAIN_3.idx()] = 1;
            rm.dyn_channel_write_site_count[ChannelDomain::DOMAIN_3.idx()] = 1;
        })
        .with_taint(move |_ctx, idx| {
            idx.insert_scoped_handle_new(ChannelDomain::DOMAIN_3, new_iid);
            assert!(idx.domain_3_handle_new_calls.contains(&new_iid));
            assert!(idx.is_scoped_handle_new_call(new_iid));
            idx.handle_new_inits
                .insert(new_iid, (ChannelDomain::DOMAIN_3, v_bag));
            idx.channel_read_calls.insert(read_d3_tok, d3_tok);
            idx.channel_read_calls.insert(read_d3_clean, d3_clean);
            idx.channel_read_calls.insert(read_d1_tok, d1_tok);
            idx.channel_global_readers.push((d3_tok, fid));
            idx.channel_global_readers.push((d3_clean, fid));
            idx.channel_global_readers.push((d1_tok, fid));
        })
        .into_arc();

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_SRC".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "sink".to_owned(),
        }],
        lifecycle_harness: true,
        platform_model: Some(model),
        ..TaintConfig::default()
    };
    let rep = run_taint(&m, &cfg);
    assert!(
        rep.hits.iter().any(|h| h.call == hit_d3_iid),
        "DOMAIN_3 handle_new_inits `token` must reach DOMAIN_3 reader: {:?}",
        rep.hits
    );
    assert!(
        !rep.hits.iter().any(|h| h.call == clean_d3_iid),
        "DOMAIN_3 handle_new_inits must keep unrelated `other` key clean: {:?}",
        rep.hits
    );
    assert!(
        !rep.hits.iter().any(|h| h.call == clean_d1_iid),
        "DOMAIN_3 handle_new_inits must never leak into DOMAIN_1: {:?}",
        rep.hits
    );
}

#[test]
fn global_alias_cow_end_to_end_resolves_owned_synthetic_global_to_sink() {
    use crate::platform::test_support::TestHostModel;

    #[derive(Debug)]
    struct ExtBridgeRules;

    impl PlatformNameRules for ExtBridgeRules {
        fn global_alias_cow(&self, global_name: &str) -> Option<Cow<'static, str>> {
            global_name
                .strip_prefix("__synth_tm_")
                .map(|rest| Cow::Owned(format!("ExtBridge.{rest}")))
        }
    }

    let mut m = Module::new();
    let d_rec = m.sym.intern("Lowned_global_sink;");
    let mut cls = ClassData::new(d_rec, d_rec);
    cls.role = ClassRole::ModuleRecord;
    let cid = ClassId::new(0);
    m.classes.push(cls);

    let fname = m.sym.intern("entry_owned_alias");
    let fid = FuncId::new(0);
    let mut fd = FunctionData::new(cid, fname, FunctionKind::Function);
    fd.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
    fd.role = erek_ir::module::FuncRole::ModuleInit;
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
    let s_foo = m.sym.intern("__synth_tm_Foo");
    let s_bar = m.sym.intern("__synth_tm_Bar");
    let s_open = m.sym.intern("openLink");
    let s_noop = m.sym.intern("safeNoop");

    let (_, v_src) = push(
        &mut m,
        Op::TryGetGlobal {
            name: s_src,
            default: None,
        },
        true,
    );
    let (_, v_foo) = push(
        &mut m,
        Op::TryGetGlobal {
            name: s_foo,
            default: None,
        },
        true,
    );
    let (_, fn_foo_open) = push(
        &mut m,
        Op::LoadProp {
            object: v_foo,
            name: s_open,
        },
        true,
    );
    let (try_hit_iid, _) = push(
        &mut m,
        Op::Call {
            callee: fn_foo_open,
            this: Some(v_foo),
            args: vec![v_src],
            kind: CallKind::Dynamic,
        },
        false,
    );

    let (_, v_gobj) = push(&mut m, Op::LoadGlobalObject, true);
    let (_, v_gobj_foo) = push(
        &mut m,
        Op::LoadProp {
            object: v_gobj,
            name: s_foo,
        },
        true,
    );
    let (_, fn_gobj_open) = push(
        &mut m,
        Op::LoadProp {
            object: v_gobj_foo,
            name: s_open,
        },
        true,
    );
    let (gobj_hit_iid, _) = push(
        &mut m,
        Op::Call {
            callee: fn_gobj_open,
            this: Some(v_gobj_foo),
            args: vec![v_src],
            kind: CallKind::Dynamic,
        },
        false,
    );

    let (_, v_bar) = push(
        &mut m,
        Op::TryGetGlobal {
            name: s_bar,
            default: None,
        },
        true,
    );
    let (_, fn_bar_open) = push(
        &mut m,
        Op::LoadProp {
            object: v_bar,
            name: s_open,
        },
        true,
    );
    let (bar_clean_iid, _) = push(
        &mut m,
        Op::Call {
            callee: fn_bar_open,
            this: Some(v_bar),
            args: vec![v_src],
            kind: CallKind::Dynamic,
        },
        false,
    );

    let (_, fn_foo_noop) = push(
        &mut m,
        Op::LoadProp {
            object: v_foo,
            name: s_noop,
        },
        true,
    );
    let (noop_clean_iid, _) = push(
        &mut m,
        Op::Call {
            callee: fn_foo_noop,
            this: Some(v_foo),
            args: vec![v_src],
            kind: CallKind::Dynamic,
        },
        false,
    );
    let _ = push(&mut m, Op::Return { value: None }, false);

    let model = TestHostModel::new()
        .with_name_rules(Arc::new(ExtBridgeRules))
        .into_arc();

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_SRC".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "ExtBridge.Foo.openLink".to_owned(),
        }],
        lifecycle_harness: false,
        platform_model: Some(model),
        ..TaintConfig::default()
    };
    let rep = run_taint(&m, &cfg);

    assert!(
        rep.hits
            .iter()
            .any(|h| h.call == try_hit_iid && h.sink == "ExtBridge.Foo.openLink"),
        "TryGetGlobal(\"__synth_tm_Foo\").openLink(tainted) must hit sink: {:?}",
        rep.hits
    );
    assert!(
        rep.hits
            .iter()
            .any(|h| h.call == gobj_hit_iid && h.sink == "ExtBridge.Foo.openLink"),
        "globalThis.__synth_tm_Foo.openLink(tainted) must hit sink: {:?}",
        rep.hits
    );
    assert!(
        !rep.hits.iter().any(|h| h.call == bar_clean_iid),
        "__synth_tm_Bar.openLink must stay clean: {:?}",
        rep.hits
    );
    assert!(
        !rep.hits.iter().any(|h| h.call == noop_clean_iid),
        "__synth_tm_Foo.safeNoop must stay clean: {:?}",
        rep.hits
    );
}
