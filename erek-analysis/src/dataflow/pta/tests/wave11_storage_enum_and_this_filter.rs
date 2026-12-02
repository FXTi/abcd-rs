//! Wave 11 regression tests for:
//! 1. `StorageChannel::{App, Local}` separation and exact `ObjLoc::ArkUiStorageAll`
//!    points-to flow without `Handler::TaintEscape` / `Obj::Unknown` erasure.
//! 2. TypeScript `export enum` IIFE constant-string resolution and `wrapper_calls`
//!    storage-key upgrading.
//! 3. `UIExtensionAbility` (`PickerUIExtensionAbility`) `this.storage = undefined` +
//!    `this.storage = new LocalStorage()` + `session.loadContent('...', this.storage)`.
//! 4. Per-`ObjLoc` `FilterThis` method-override precision across sibling subclasses,
//!    own-property overrides (`inst.loadData = ...`), and untracked prototype
//!    mutations (`patchProto(SubB)`).

use super::*;
use crate::callgraph::arkui_state::StorageChannel;
use crate::callgraph::{ClosedDispatchIndex, ClosedDispatchOracle};
use crate::ohos_lifecycle::synthesize_ohos_harness;
use erek_ir::DefineClassData;
use erek_ir::function::{Block, FunctionData, Value};
use erek_ir::module::{ClassData, EsModule, ExportDecl, FunctionKind, ImportDecl, ModuleRequest};
use erek_ir::op::ModuleVarKind;
use erek_ir::ty::Ty;
use erek_ir::{ConstId, Edge, EdgeKind, Sym};

fn make_esm_record(
    m: &mut Module,
    desc: &str,
    name: &str,
    requests: &[&str],
    imports: Vec<ImportDecl>,
    exports: Vec<ExportDecl>,
) -> ClassId {
    let cid = ClassId::new(m.classes.len() as u32);
    let d_sym = m.sym.intern(desc);
    let n_sym = m.sym.intern(name);
    let module_requests = requests
        .iter()
        .map(|s| ModuleRequest {
            specifier: m.sym.intern(s),
            lazy: false,
        })
        .collect();
    m.classes.push(ClassData::new(d_sym, n_sym));
    set_class_es_module(
        m,
        cid,
        EsModule {
            imports,
            exports,
            module_requests,
        },
    );
    cid
}

fn add_cls_fn(
    m: &mut Module,
    cid: ClassId,
    name: &str,
    kind: FunctionKind,
    formals: usize,
) -> (FuncId, BlockId, Vec<ValueId>) {
    let role = match name {
        "func_main_0" => erek_ir::FuncRole::ModuleInit,
        "<cctor>" => erek_ir::FuncRole::ClassStaticInit,
        _ => erek_ir::FuncRole::Normal,
    };
    let sym = m.sym.intern(name);
    let fid = FuncId::new(m.functions.len() as u32);
    let mut fd = FunctionData::new(cid, sym, kind);
    fd.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
    fd.role = role;
    let bid = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    fd.blocks.push(bid);
    let mut params = Vec::new();
    for i in 0..(3 + formals) {
        let vid = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::Param(i as u16),
            ty: Ty::Any,
        });
        fd.params.push(vid);
        params.push(vid);
    }
    m.functions.push(fd);
    m.classes[cid.index()].methods.push(fid);
    (fid, bid, params)
}

fn emit_phi(m: &mut Module, b: BlockId, entries: Vec<(BlockId, ValueId)>) -> ValueId {
    let edge_entries = entries
        .into_iter()
        .map(|(from, val)| {
            (
                Edge {
                    from,
                    kind: EdgeKind::Normal,
                },
                val,
            )
        })
        .collect();
    emit(
        m,
        b,
        Op::Phi {
            entries: edge_entries,
        },
    )
}

fn build_class_members_const(m: &mut Module, methods: &[(Sym, FuncId)]) -> ConstId {
    let mut items = Vec::with_capacity(methods.len() * 2 + 1);
    for &(sym, fid) in methods {
        items.push(m.consts.intern(Const::String(sym)));
        items.push(m.consts.intern(Const::method_ref(fid)));
    }
    items.push(m.consts.intern(Const::number(methods.len() as f64)));
    m.consts.push_array(items)
}

/// Fix 1: Dynamic `AppStorage.get(dynKey)` + `AsyncResolve` flows exact concrete
/// `Obj`s on `StorageChannel::App` ONLY, without poisoning `StorageChannel::Local`
/// or marking unrelated `AppStorage` / `LocalStorage` objects host-escaped, while
/// remaining 100% sound on `AppStorage.get(dynKey)()`, `.x = v`, and `.link(dynKey).set(v)`.
#[test]
fn storage_channel_separation_and_exact_storage_all_flow_without_taint_escape() {
    let mut m = Module::new();
    let cid = make_esm_record(
        &mut m,
        "L@bundle:app/entry/ets/Main;",
        "entry",
        &[],
        vec![],
        vec![],
    );

    let s_app = m.sym.intern("AppStorage");
    let s_loc = m.sym.intern("LocalStorage");
    let s_soc = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_link = m.sym.intern("link");
    let s_set = m.sym.intern("set");
    let s_dyn = m.sym.intern("dynRuntimeKey");
    let s_k_safe = m.sym.intern("kSafeApp");
    let s_k_cb = m.sym.intern("kCallbackApp");
    let s_k_ls = m.sym.intern("kSelectParams");
    let s_prop_x = m.sym.intern("mutField");

    let c_undef = m.consts.intern(Const::Undefined);
    let c_k_safe = m.consts.intern(Const::String(s_k_safe));
    let c_k_cb = m.consts.intern(Const::String(s_k_cb));
    let c_k_ls = m.consts.intern(Const::String(s_k_ls));
    let c_empty_obj = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    // Stored closure on AppStorage invoked via `let fn = AppStorage.get(dynKey); fn()`.
    let (stored_cb_fn, cb_b, _cb_p) =
        add_cls_fn(&mut m, cid, "onStoredCb", FunctionKind::Function, 0);
    let cb_ret_iid = InstId::new(m.insts.len() as u32);
    let cb_ret_obj = emit(&mut m, cb_b, Op::AllocObject { shape: c_empty_obj });
    emit_void(
        &mut m,
        cb_b,
        Op::Return {
            value: Some(cb_ret_obj),
        },
    );

    // Async function mimicking `PhotoBrowserComponent#syncPhotoName`:
    // `let info = AppStorage.get(dynKey); AsyncResolve { funcobj, value: info }`.
    let (sync_fn, sb, _sp) = add_cls_fn(&mut m, cid, "syncPhotoName", FunctionKind::Function, 0);
    let s_undef = emit(&mut m, sb, Op::LoadConst(c_undef));
    let s_app_v = emit(
        &mut m,
        sb,
        Op::TryGetGlobal {
            name: s_app,
            default: Some(s_undef),
        },
    );
    let s_dyn_k = emit(
        &mut m,
        sb,
        Op::TryGetGlobal {
            name: s_dyn,
            default: Some(s_undef),
        },
    );
    let s_get_fn = emit(
        &mut m,
        sb,
        Op::LoadProp {
            object: s_app_v,
            name: s_get,
        },
    );
    let dyn_info_iid = InstId::new(m.insts.len() as u32);
    let dyn_info = emit(
        &mut m,
        sb,
        Op::Call {
            callee: s_get_fn,
            this: Some(s_app_v),
            args: vec![s_dyn_k],
            kind: CallKind::Dynamic,
        },
    );
    // Property write on dynamically retrieved object: `info.mutField = mutVal`
    let mut_val_iid = InstId::new(m.insts.len() as u32);
    let mut_val = emit(&mut m, sb, Op::AllocObject { shape: c_empty_obj });
    emit_void(
        &mut m,
        sb,
        Op::StoreProp {
            object: dyn_info,
            name: s_prop_x,
            value: mut_val,
        },
    );
    // Invoke dynamically retrieved closure: `info()`
    let dyn_call_iid = InstId::new(m.insts.len() as u32);
    let dyn_call_res = emit(
        &mut m,
        sb,
        Op::Call {
            callee: dyn_info,
            this: None,
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    // AsyncResolve escapes ONLY `AppStorage` values in `dyn_info`, NOT `LocalStorage`!
    let _ = emit(
        &mut m,
        sb,
        Op::AsyncResolve {
            funcobj: s_undef,
            value: dyn_info,
        },
    );
    emit_void(
        &mut m,
        sb,
        Op::Return {
            value: Some(dyn_call_res),
        },
    );

    // `func_main_0`: writes `appSafeObj` and `cbClosure` to `AppStorage`, writes
    // `selectParams` to `LocalStorage`, calls `syncPhotoName()`, and tests two-way
    // `AppStorage.link(dynKey).set(dynLinkVal)`!
    let (_main_fn, mb, _mp) = add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    let undef = emit(&mut m, mb, Op::LoadConst(c_undef));
    let app_st = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_app,
            default: Some(undef),
        },
    );
    let loc_st = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_loc,
            default: Some(undef),
        },
    );

    let app_obj_iid = InstId::new(m.insts.len() as u32);
    let app_obj = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });
    let k_safe = emit(&mut m, mb, Op::LoadConst(c_k_safe));
    let app_soc = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: app_st,
            name: s_soc,
        },
    );
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: app_soc,
            this: Some(app_st),
            args: vec![k_safe, app_obj],
            kind: CallKind::Dynamic,
        },
    );

    let cb_cl = closure_of(&mut m, mb, stored_cb_fn);
    let k_cb = emit(&mut m, mb, Op::LoadConst(c_k_cb));
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: app_soc,
            this: Some(app_st),
            args: vec![k_cb, cb_cl],
            kind: CallKind::Dynamic,
        },
    );

    // LocalStorage `new LocalStorage()` + `ls.setOrCreate("kSelectParams", selectParams)`
    let ls_inst = emit(
        &mut m,
        mb,
        Op::Call {
            callee: loc_st,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );
    let select_params_iid = InstId::new(m.insts.len() as u32);
    let select_params = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });
    let k_ls = emit(&mut m, mb, Op::LoadConst(c_k_ls));
    let ls_soc = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: ls_inst,
            name: s_soc,
        },
    );
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: ls_soc,
            this: Some(ls_inst),
            args: vec![k_ls, select_params],
            kind: CallKind::Dynamic,
        },
    );
    let ls_get = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: ls_inst,
            name: s_get,
        },
    );
    let ls_read_iid = InstId::new(m.insts.len() as u32);
    let ls_read = emit(
        &mut m,
        mb,
        Op::Call {
            callee: ls_get,
            this: Some(ls_inst),
            args: vec![k_ls],
            kind: CallKind::Dynamic,
        },
    );

    // Call `syncPhotoName()`
    let sync_cl = closure_of(&mut m, mb, sync_fn);
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: sync_cl,
            this: None,
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );

    // Read `app_obj.mutField`
    let app_field_iid = InstId::new(m.insts.len() as u32);
    let app_field_val = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: app_obj,
            name: s_prop_x,
        },
    );

    // Dynamic two-way `AppStorage.link(dynKey).set(dynLinkVal)` reaches `AppStorage.get("kSafeApp")`
    // WITHOUT polluting `LocalStorage`!
    let m_dyn_k = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_dyn,
            default: Some(undef),
        },
    );
    let app_link = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: app_st,
            name: s_link,
        },
    );
    let w_dyn = emit(
        &mut m,
        mb,
        Op::Call {
            callee: app_link,
            this: Some(app_st),
            args: vec![m_dyn_k],
            kind: CallKind::Dynamic,
        },
    );
    let dyn_link_val_iid = InstId::new(m.insts.len() as u32);
    let dyn_link_val = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });
    let w_set = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: w_dyn,
            name: s_set,
        },
    );
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: w_set,
            this: Some(w_dyn),
            args: vec![dyn_link_val],
            kind: CallKind::Dynamic,
        },
    );

    let app_get = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: app_st,
            name: s_get,
        },
    );
    let app_read_iid = InstId::new(m.insts.len() as u32);
    let app_read = emit(
        &mut m,
        mb,
        Op::Call {
            callee: app_get,
            this: Some(app_st),
            args: vec![k_safe],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, mb, Op::Return { value: None });

    let links = ModuleLinkTable::build(&m);
    let arkui = crate::callgraph::ArkUiPropertyIndex::build(&m, &links);
    assert!(arkui.has_any_dyn_storage_read(StorageChannel::App));
    assert!(!arkui.has_any_dyn_storage_read(StorageChannel::Local));

    let base = CallGraph::build_with_links(&m, &links);
    let (cg, tables, stats) =
        analyze_with_links_and_roots(&m, &links, &base, &PtaConfig::default(), None).into_parts();
    assert!(!stats.capped);
    let oracle = Rung2AliasOracle::new(&m, tables, stats);

    // 1. `selectParams` in `LocalStorage` is 100% isolated from `AppStorage`'s dynamic read + `AsyncResolve`!
    assert_eq!(
        oracle.site_may_escape_to_host(select_params_iid),
        Some(false),
        "LocalStorage object must NOT host-escape due to AppStorage dynamic read + AsyncResolve"
    );
    let q_ls = oracle.query(ls_read, ls_read_iid);
    assert!(!q_ls.has_unknown);
    assert_eq!(
        q_ls.sites.iter().collect::<Vec<_>>(),
        vec![select_params_iid]
    );

    // 2. `dyn_info` (`AppStorage.get(dynKey)`) has NO `Obj::Unknown` erasure!
    let q_dyn = oracle.query(dyn_info, dyn_info_iid);
    assert!(!q_dyn.has_unknown);
    assert!(q_dyn.sites.contains(app_obj_iid));
    assert!(q_dyn.sites.contains(dyn_link_val_iid));
    assert!(!q_dyn.sites.contains(select_params_iid));

    // 3. `info.mutField = mutVal` reaches `app_obj.mutField` precisely!
    let q_field = oracle.query(app_field_val, app_field_iid);
    assert!(!q_field.has_unknown);
    assert_eq!(q_field.sites.iter().collect::<Vec<_>>(), vec![mut_val_iid]);

    // 4. `info()` resolves `stored_cb_fn` in the co-evolved call graph and returns `cb_ret_obj`!
    assert!(cg.callees_of_call_at(dyn_call_iid).contains(&stored_cb_fn));
    let q_cb = oracle.query(dyn_call_res, dyn_call_iid);
    assert!(!q_cb.has_unknown);
    assert_eq!(q_cb.sites.iter().collect::<Vec<_>>(), vec![cb_ret_iid]);

    // 5. `AppStorage.get("kSafeApp")` receives `[app_obj_iid, dyn_link_val_iid]` without `Obj::Unknown`!
    let q_app = oracle.query(app_read, app_read_iid);
    assert!(!q_app.has_unknown);
    let mut exp_app = vec![app_obj_iid, dyn_link_val_iid];
    exp_app.sort_unstable();
    assert_eq!(q_app.sites.iter().collect::<Vec<_>>(), exp_app);
}

/// Fix 2a + 2b: TypeScript `export enum Constants { KEY = 'secret_key', NUM = 0 }`
/// IIFE pattern (`StoreModuleVar(0, undefined)` + conditional `AllocObject` +
/// `StoreModuleVar(0, obj)` + `Phi` + `Call(enum_iife, [phi])`) resolves
/// `Constants.KEY` across ESM imports for BOTH `AppStorage.setOrCreate(Constants.KEY, v)`
/// AND `this.createStorageProp(Constants.KEY, def)`!
#[test]
fn typescript_export_enum_iife_resolves_storage_and_wrapper_keys_across_esm_imports() {
    let mut m = Module::new();

    // Record 0: `@bundle:app/common/Constants` exporting `Constants` at slot 0.
    let s_constants = m.sym.intern("Constants");
    let s_req_const = m.sym.intern("@bundle:app/common/Constants");
    let s_ui_ext = m.sym.intern("UIExtensionAbility");
    let s_req_ui_ext = m.sym.intern("@ohos:app.ability.UIExtensionAbility");

    let cid_const = make_esm_record(
        &mut m,
        "L@bundle:app/common/Constants;",
        "@bundle:app/common/Constants",
        &[],
        vec![],
        vec![ExportDecl::Local {
            local_name: s_constants,
            export_name: s_constants,
        }],
    );

    // Record 1: `@bundle:app/pages/Page` importing `Constants` from `./Constants`.
    let cid_page = make_esm_record(
        &mut m,
        "L@bundle:app/pages/Page;",
        "@bundle:app/pages/Page",
        &[
            "@bundle:app/common/Constants",
            "@ohos:app.ability.UIExtensionAbility",
        ],
        vec![
            ImportDecl::Regular {
                local_name: s_constants,
                import_name: s_constants,
                module_request: s_req_const,
            },
            ImportDecl::Regular {
                local_name: s_ui_ext,
                import_name: s_ui_ext,
                module_request: s_req_ui_ext,
            },
        ],
        vec![],
    );

    let s_key_member = m.sym.intern("SELECT_KEY");
    let s_other_member = m.sym.intern("OTHER_KEY");
    let s_num_member = m.sym.intern("MODE_ZERO");
    let s_secret_str = m.sym.intern("photo_select_key");
    let s_other_str = m.sym.intern("photo_other_key");
    let s_app = m.sym.intern("AppStorage");
    let s_soc = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_view_pu = m.sym.intern("ViewPU");
    let s_csp = m.sym.intern("createStorageProp");

    let c_undef = m.consts.intern(Const::Undefined);
    let c_zero = m.consts.intern(Const::Int32(0));
    let c_secret = m.consts.intern(Const::String(s_secret_str));
    let c_other = m.consts.intern(Const::String(s_other_str));
    let c_num_name = m.consts.intern(Const::String(s_num_member));
    let c_empty_obj = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    // Enum IIFE body `(function (Constants) {
    //   Constants["SELECT_KEY"] = "photo_select_key";
    //   Constants["OTHER_KEY"] = "photo_other_key";
    //   Constants[Constants["MODE_ZERO"] = 0] = "MODE_ZERO";
    // })(Constants || (Constants = {}))`
    let (iife_fn, ib, ip) = add_cls_fn(&mut m, cid_const, "enum_iife", FunctionKind::Function, 1);
    let p_enum = ip[3];
    let v_secret = emit(&mut m, ib, Op::LoadConst(c_secret));
    emit_void(
        &mut m,
        ib,
        Op::StoreProp {
            object: p_enum,
            name: s_key_member,
            value: v_secret,
        },
    );
    let v_other = emit(&mut m, ib, Op::LoadConst(c_other));
    emit_void(
        &mut m,
        ib,
        Op::StoreProp {
            object: p_enum,
            name: s_other_member,
            value: v_other,
        },
    );
    let v_zero = emit(&mut m, ib, Op::LoadConst(c_zero));
    emit_void(
        &mut m,
        ib,
        Op::StoreProp {
            object: p_enum,
            name: s_num_member,
            value: v_zero,
        },
    );
    let v_num_name = emit(&mut m, ib, Op::LoadConst(c_num_name));
    emit_void(
        &mut m,
        ib,
        Op::StorePropIdx {
            object: p_enum,
            index: v_zero,
            value: v_num_name,
        },
    );
    emit_void(&mut m, ib, Op::Return { value: None });

    // Record 0 `func_main_0`: exact `es2abc` conditional `export enum` initialization!
    let (const_main, cb_entry, _cp) =
        add_cls_fn(&mut m, cid_const, "func_main_0", FunctionKind::Function, 0);
    let bb_alloc = add_block(&mut m, const_main);
    let bb_call = add_block(&mut m, const_main);

    let undef0 = emit(&mut m, cb_entry, Op::LoadConst(c_undef));
    emit_void(
        &mut m,
        cb_entry,
        Op::StoreModuleVar {
            index: 0,
            value: undef0,
        },
    );
    let cur_enum = emit(
        &mut m,
        cb_entry,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::Local,
        },
    );
    emit_void(
        &mut m,
        cb_entry,
        Op::CondBranch {
            cond: cur_enum,
            true_dest: bb_call,
            false_dest: bb_alloc,
        },
    );
    link(&mut m, cb_entry, bb_call);
    link(&mut m, cb_entry, bb_alloc);

    let fresh_enum = emit(&mut m, bb_alloc, Op::AllocObject { shape: c_empty_obj });
    emit_void(
        &mut m,
        bb_alloc,
        Op::StoreModuleVar {
            index: 0,
            value: fresh_enum,
        },
    );
    emit_void(&mut m, bb_alloc, Op::Branch { dest: bb_call });
    link(&mut m, bb_alloc, bb_call);

    let enum_phi = emit_phi(
        &mut m,
        bb_call,
        vec![(cb_entry, cur_enum), (bb_alloc, fresh_enum)],
    );
    let iife_cl = closure_of(&mut m, bb_call, iife_fn);
    let _ = emit(
        &mut m,
        bb_call,
        Op::Call {
            callee: iife_cl,
            this: None,
            args: vec![enum_phi],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, bb_call, Op::Return { value: None });

    // Record 1: ViewPU component reading `this.createStorageProp(Constants.SELECT_KEY, defObj)`
    let (view_ctor, vb, vp) =
        add_cls_fn(&mut m, cid_page, "EnumView", FunctionKind::Constructor, 0);
    let v_this = vp[2];
    let v_imp_const = emit(
        &mut m,
        vb,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
    );
    let v_sel_key = emit(
        &mut m,
        vb,
        Op::LoadProp {
            object: v_imp_const,
            name: s_key_member,
        },
    );
    let def_iid = InstId::new(m.insts.len() as u32);
    let def_obj = emit(&mut m, vb, Op::AllocObject { shape: c_empty_obj });
    let csp_fn = emit(
        &mut m,
        vb,
        Op::LoadProp {
            object: v_this,
            name: s_csp,
        },
    );
    let w_prop_iid = InstId::new(m.insts.len() as u32);
    let w_prop = emit(
        &mut m,
        vb,
        Op::Call {
            callee: csp_fn,
            this: Some(v_this),
            args: vec![v_sel_key, def_obj],
            kind: CallKind::Dynamic,
        },
    );
    let w_get = emit(
        &mut m,
        vb,
        Op::LoadProp {
            object: w_prop,
            name: s_get,
        },
    );
    let view_read_iid = InstId::new(m.insts.len() as u32);
    let view_read_val = emit(
        &mut m,
        vb,
        Op::Call {
            callee: w_get,
            this: Some(w_prop),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        vb,
        Op::Return {
            value: Some(v_this),
        },
    );

    // Record 1 `func_main_0`: defines `EnumView`, writes `SELECT_KEY` -> `selObj`
    // and `OTHER_KEY` -> `otherObj` via `AppStorage.setOrCreate(Constants.*, ...)`.
    let (_page_main, pb, _pp) =
        add_cls_fn(&mut m, cid_page, "func_main_0", FunctionKind::Function, 0);
    let p_undef = emit(&mut m, pb, Op::LoadConst(c_undef));
    let vpu = emit(
        &mut m,
        pb,
        Op::TryGetGlobal {
            name: s_view_pu,
            default: Some(p_undef),
        },
    );
    let view_members = build_class_members_const(&mut m, &[]);
    let _ = emit(
        &mut m,
        pb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: view_ctor,
            heritage: Some(vpu),
            members: view_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    let app_st = emit(
        &mut m,
        pb,
        Op::TryGetGlobal {
            name: s_app,
            default: Some(p_undef),
        },
    );
    let imp_c = emit(
        &mut m,
        pb,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
    );
    let k_sel = emit(
        &mut m,
        pb,
        Op::LoadProp {
            object: imp_c,
            name: s_key_member,
        },
    );
    let k_oth = emit(
        &mut m,
        pb,
        Op::LoadProp {
            object: imp_c,
            name: s_other_member,
        },
    );
    let sel_obj_iid = InstId::new(m.insts.len() as u32);
    let sel_obj = emit(&mut m, pb, Op::AllocObject { shape: c_empty_obj });
    let oth_obj_iid = InstId::new(m.insts.len() as u32);
    let oth_obj = emit(&mut m, pb, Op::AllocObject { shape: c_empty_obj });
    let soc_fn = emit(
        &mut m,
        pb,
        Op::LoadProp {
            object: app_st,
            name: s_soc,
        },
    );
    let _ = emit(
        &mut m,
        pb,
        Op::Call {
            callee: soc_fn,
            this: Some(app_st),
            args: vec![k_sel, sel_obj],
            kind: CallKind::Dynamic,
        },
    );
    let _ = emit(
        &mut m,
        pb,
        Op::Call {
            callee: soc_fn,
            this: Some(app_st),
            args: vec![k_oth, oth_obj],
            kind: CallKind::Dynamic,
        },
    );
    let get_fn = emit(
        &mut m,
        pb,
        Op::LoadProp {
            object: app_st,
            name: s_get,
        },
    );
    let get_sel_iid = InstId::new(m.insts.len() as u32);
    let got_sel = emit(
        &mut m,
        pb,
        Op::Call {
            callee: get_fn,
            this: Some(app_st),
            args: vec![k_sel],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, pb, Op::Return { value: None });

    let (aug, hfunc) = synthesize_ohos_harness(&m, None).expect("harness");
    let links = ModuleLinkTable::build_with_harness(&aug, Some(hfunc));
    let arkui = crate::callgraph::ArkUiPropertyIndex::build(&aug, &links);

    // Both `AppStorage.get(Constants.SELECT_KEY)` and `this.createStorageProp(Constants.SELECT_KEY, def)`
    // resolved to constant key `Some(s_secret_str)` — ZERO dynamic storage reads!
    assert!(!arkui.has_any_dyn_storage_read(StorageChannel::App));
    let wc = arkui.wrapper_call(w_prop_iid).expect("wrapper call");
    assert_eq!(wc.storage_channel, Some(StorageChannel::App));
    assert_eq!(wc.storage_key, Some(s_secret_str));

    let base_cg = CallGraph::build_with_links(&aug, &links);
    let cfg = PtaConfig {
        harness_func: Some(hfunc),
        ..PtaConfig::default()
    };
    let (_, tables, stats) =
        analyze_with_links_and_roots(&aug, &links, &base_cg, &cfg, None).into_parts();
    let oracle = Rung2AliasOracle::new(&aug, tables, stats);

    // `got_sel` receives `[def_iid, sel_obj_iid]` and NEVER `oth_obj_iid`!
    let q_sel = oracle.query(got_sel, get_sel_iid);
    assert!(!q_sel.has_unknown);
    let mut exp_sel = vec![def_iid, sel_obj_iid];
    exp_sel.sort_unstable();
    assert_eq!(q_sel.sites.iter().collect::<Vec<_>>(), exp_sel);
    assert!(!q_sel.sites.contains(oth_obj_iid));

    let q_view = oracle.query(view_read_val, view_read_iid);
    assert!(!q_view.has_unknown);
    assert_eq!(q_view.sites.iter().collect::<Vec<_>>(), exp_sel);
}

/// Fix 2c: `PickerUIExtensionAbility extends UIExtensionAbility` initializes
/// `this.storage = undefined` in `constructor`, assigns `this.storage = new LocalStorage()`
/// in `onSessionCreate(want, session)`, calls `this.storage.setOrCreate("selectParams", params)`
/// and `session.loadContent("pages/Picker", this.storage)`, and `PickerPage` reads
/// `this.createLocalStorageProp("selectParams", def)` WITHOUT `params` escaping to host!
#[test]
fn ui_extension_ability_this_storage_local_storage_carrier_avoids_host_escape() {
    let mut m = Module::new();
    let s_ui_ext = m.sym.intern("UIExtensionAbility");
    let s_req_ui_ext = m.sym.intern("@ohos:app.ability.UIExtensionAbility");
    let cid = make_esm_record(
        &mut m,
        "L@bundle:app/ability/PickerAbility;",
        "@bundle:app/ability/PickerAbility",
        &["@ohos:app.ability.UIExtensionAbility"],
        vec![ImportDecl::Regular {
            local_name: s_ui_ext,
            import_name: s_ui_ext,
            module_request: s_req_ui_ext,
        }],
        vec![],
    );

    let s_loc = m.sym.intern("LocalStorage");
    let s_view_pu = m.sym.intern("ViewPU");
    let s_storage_field = m.sym.intern("storage");
    let s_soc = m.sym.intern("setOrCreate");
    let s_load_content = m.sym.intern("loadContent");
    let s_clsp = m.sym.intern("createLocalStorageProp");
    let s_get = m.sym.intern("get");
    let s_key = m.sym.intern("selectParamsKey");
    let s_page_url = m.sym.intern("pages/Picker");
    let s_on_session_create = m.sym.intern("onSessionCreate");

    let c_undef = m.consts.intern(Const::Undefined);
    let c_key = m.consts.intern(Const::String(s_key));
    let c_url = m.consts.intern(Const::String(s_page_url));
    let c_empty_obj = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    // `PickerAbility#constructor`: `this.storage = undefined`
    let (ab_ctor, ac_b, ac_p) =
        add_cls_fn(&mut m, cid, "PickerAbility", FunctionKind::Constructor, 0);
    let ab_this_c = ac_p[2];
    let c_u = emit(&mut m, ac_b, Op::LoadConst(c_undef));
    emit_void(
        &mut m,
        ac_b,
        Op::StoreProp {
            object: ab_this_c,
            name: s_storage_field,
            value: c_u,
        },
    );
    emit_void(
        &mut m,
        ac_b,
        Op::Return {
            value: Some(ab_this_c),
        },
    );

    // `PickerAbility#onSessionCreate(want, session)`:
    // `this.storage = new LocalStorage();`
    // `this.storage.setOrCreate("selectParamsKey", selectParams);`
    // `session.loadContent("pages/Picker", this.storage);`
    let (on_sess_fn, os_b, os_p) =
        add_cls_fn(&mut m, cid, "onSessionCreate", FunctionKind::Function, 2);
    let ab_this = os_p[2];
    let session_arg = os_p[4];
    let os_u = emit(&mut m, os_b, Op::LoadConst(c_undef));
    let loc_ctor = emit(
        &mut m,
        os_b,
        Op::TryGetGlobal {
            name: s_loc,
            default: Some(os_u),
        },
    );
    let ls_new = emit(
        &mut m,
        os_b,
        Op::Call {
            callee: loc_ctor,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );
    emit_void(
        &mut m,
        os_b,
        Op::StoreProp {
            object: ab_this,
            name: s_storage_field,
            value: ls_new,
        },
    );

    let params_iid = InstId::new(m.insts.len() as u32);
    let params_obj = emit(&mut m, os_b, Op::AllocObject { shape: c_empty_obj });
    let ts_1 = emit(
        &mut m,
        os_b,
        Op::LoadProp {
            object: ab_this,
            name: s_storage_field,
        },
    );
    let soc_fn = emit(
        &mut m,
        os_b,
        Op::LoadProp {
            object: ts_1,
            name: s_soc,
        },
    );
    let k_v = emit(&mut m, os_b, Op::LoadConst(c_key));
    let _ = emit(
        &mut m,
        os_b,
        Op::Call {
            callee: soc_fn,
            this: Some(ts_1),
            args: vec![k_v, params_obj],
            kind: CallKind::Dynamic,
        },
    );

    let ts_2 = emit(
        &mut m,
        os_b,
        Op::LoadProp {
            object: ab_this,
            name: s_storage_field,
        },
    );
    let lc_fn = emit(
        &mut m,
        os_b,
        Op::LoadProp {
            object: session_arg,
            name: s_load_content,
        },
    );
    let url_v = emit(&mut m, os_b, Op::LoadConst(c_url));
    let _ = emit(
        &mut m,
        os_b,
        Op::Call {
            callee: lc_fn,
            this: Some(session_arg),
            args: vec![url_v, ts_2],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, os_b, Op::Return { value: None });

    // `PickerPage` reading `this.createLocalStorageProp("selectParamsKey", defObj)`
    let (page_ctor, pg_b, pg_p) =
        add_cls_fn(&mut m, cid, "PickerPage", FunctionKind::Constructor, 0);
    let pg_this = pg_p[2];
    let pg_key = emit(&mut m, pg_b, Op::LoadConst(c_key));
    let pg_def_iid = InstId::new(m.insts.len() as u32);
    let pg_def = emit(&mut m, pg_b, Op::AllocObject { shape: c_empty_obj });
    let clsp_fn = emit(
        &mut m,
        pg_b,
        Op::LoadProp {
            object: pg_this,
            name: s_clsp,
        },
    );
    let w_clsp = emit(
        &mut m,
        pg_b,
        Op::Call {
            callee: clsp_fn,
            this: Some(pg_this),
            args: vec![pg_key, pg_def],
            kind: CallKind::Dynamic,
        },
    );
    let w_get = emit(
        &mut m,
        pg_b,
        Op::LoadProp {
            object: w_clsp,
            name: s_get,
        },
    );
    let pg_read_iid = InstId::new(m.insts.len() as u32);
    let pg_read = emit(
        &mut m,
        pg_b,
        Op::Call {
            callee: w_get,
            this: Some(w_clsp),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        pg_b,
        Op::Return {
            value: Some(pg_this),
        },
    );

    // `func_main_0`: defines `PickerAbility extends UIExtensionAbility` and `PickerPage extends ViewPU`.
    let (_main_fn, mb, _mp) = add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    let ui_ext_base = emit(
        &mut m,
        mb,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
    );
    let ab_members = build_class_members_const(&mut m, &[(s_on_session_create, on_sess_fn)]);
    let _ = emit(
        &mut m,
        mb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: ab_ctor,
            heritage: Some(ui_ext_base),
            members: ab_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
    );

    let m_u = emit(&mut m, mb, Op::LoadConst(c_undef));
    let vpu = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_view_pu,
            default: Some(m_u),
        },
    );
    let pg_members = build_class_members_const(&mut m, &[]);
    let _ = emit(
        &mut m,
        mb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: page_ctor,
            heritage: Some(vpu),
            members: pg_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    emit_void(&mut m, mb, Op::Return { value: None });

    let (aug, hfunc) = synthesize_ohos_harness(&m, None).expect("harness");
    let links = ModuleLinkTable::build_with_harness(&aug, Some(hfunc));
    let base_cg = CallGraph::build_with_links(&aug, &links);
    let cfg = PtaConfig {
        harness_func: Some(hfunc),
        ..PtaConfig::default()
    };
    let (_, tables, stats) =
        analyze_with_links_and_roots(&aug, &links, &base_cg, &cfg, None).into_parts();
    let oracle = Rung2AliasOracle::new(&aug, tables, stats);
    let _closed = ClosedDispatchIndex::build_default(&aug, &links, &base_cg, &oracle, Some(hfunc));

    // `params_obj` was written to `this.storage.setOrCreate(...)` — even though
    // `this.storage` was passed to `session.loadContent("pages/Picker", this.storage)`
    // (an external unknown `session`), `this.storage.setOrCreate` was recognized statically
    // on `StorageChannel::Local`, so `params_obj` MUST NOT host-escape!
    assert_eq!(
        oracle.site_may_escape_to_host(params_iid),
        Some(false),
        "params stored via PickerUIExtensionAbility#this.storage.setOrCreate must NOT host-escape"
    );

    let q_pg = oracle.query(pg_read, pg_read_iid);
    assert!(!q_pg.has_unknown);
    let mut exp = vec![params_iid, pg_def_iid];
    exp.sort_unstable();
    assert_eq!(q_pg.sites.iter().collect::<Vec<_>>(), exp);
}

/// Fix 3a: Plain-object `.loadData = fn` and instance-level own overrides do NOT
/// disable `FilterThis` between clean `SubA extends Base` and `SubB extends Base`,
/// while an instance-level override `subA_patched.loadData = subB_method` (after
/// `onActive()` has already been scanned under `0-CFA`!) re-arms `FilterThis` and
/// soundly forwards `subA_patched`!
#[test]
fn per_obj_loc_this_filter_isolates_siblings_despite_plain_obj_store_and_rearms_own_override() {
    let mut m = Module::new();
    let cid = make_esm_record(
        &mut m,
        "L@bundle:app/ds/DataSource;",
        "ds",
        &[],
        vec![],
        vec![],
    );

    let s_on_active = m.sym.intern("onActive");
    let s_load_data = m.sym.intern("loadData");
    let s_tag = m.sym.intern("tag");
    let c_empty_obj = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    // `Base` with `onActive() { this.loadData(); }`
    let (base_ctor, bc_b, bc_p) = add_cls_fn(&mut m, cid, "Base", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        bc_b,
        Op::Return {
            value: Some(bc_p[2]),
        },
    );

    let (on_active_fn, oa_b, oa_p) = add_cls_fn(&mut m, cid, "onActive", FunctionKind::Function, 0);
    let oa_this = oa_p[2];
    let ld_callee = emit(
        &mut m,
        oa_b,
        Op::LoadProp {
            object: oa_this,
            name: s_load_data,
        },
    );
    let _ = emit(
        &mut m,
        oa_b,
        Op::Call {
            callee: ld_callee,
            this: Some(oa_this),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, oa_b, Op::Return { value: None });

    // `SubA extends Base` with `loadData() { return this.tag; }`
    let (suba_ctor, sa_b, sa_p) = add_cls_fn(&mut m, cid, "SubA", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        sa_b,
        Op::Return {
            value: Some(sa_p[2]),
        },
    );
    let (suba_ld, sal_b, sal_p) =
        add_cls_fn(&mut m, cid, "subA_loadData", FunctionKind::Function, 0);
    let suba_this_read_iid = InstId::new(m.insts.len() as u32);
    let suba_tag_val = emit(
        &mut m,
        sal_b,
        Op::LoadProp {
            object: sal_p[2],
            name: s_tag,
        },
    );
    emit_void(
        &mut m,
        sal_b,
        Op::Return {
            value: Some(suba_tag_val),
        },
    );

    // `SubB extends Base` with `loadData() { return this.tag; }`
    let (subb_ctor, sb_b, sb_p) = add_cls_fn(&mut m, cid, "SubB", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        sb_b,
        Op::Return {
            value: Some(sb_p[2]),
        },
    );
    let (subb_ld, sbl_b, sbl_p) =
        add_cls_fn(&mut m, cid, "subB_loadData", FunctionKind::Function, 0);
    let subb_tag_read_iid = InstId::new(m.insts.len() as u32);
    let subb_tag = emit(
        &mut m,
        sbl_b,
        Op::LoadProp {
            object: sbl_p[2],
            name: s_tag,
        },
    );
    emit_void(
        &mut m,
        sbl_b,
        Op::Return {
            value: Some(subb_tag),
        },
    );

    // Unrelated plain-object `.loadData` function!
    let (plain_ld, pl_b, _pl_p) =
        add_cls_fn(&mut m, cid, "plain_loadData", FunctionKind::Function, 0);
    emit_void(&mut m, pl_b, Op::Return { value: None });

    // Helper that later attaches an own `.loadData` property onto `subA_patched`!
    let (late_override_fn, lo_b, lo_p) =
        add_cls_fn(&mut m, cid, "lateOverride", FunctionKind::Function, 2);
    emit_void(
        &mut m,
        lo_b,
        Op::StoreProp {
            object: lo_p[3],
            name: s_load_data,
            value: lo_p[4],
        },
    );
    emit_void(&mut m, lo_b, Op::Return { value: None });

    // `func_main_0`:
    let (_main_fn, mb, _mp) = add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    let base_members = build_class_members_const(&mut m, &[(s_on_active, on_active_fn)]);
    let base_cls = emit(
        &mut m,
        mb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: base_ctor,
            heritage: None,
            members: base_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
    );
    let suba_members = build_class_members_const(&mut m, &[(s_load_data, suba_ld)]);
    let suba_cls = emit(
        &mut m,
        mb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: suba_ctor,
            heritage: Some(base_cls),
            members: suba_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
    );
    let subb_members = build_class_members_const(&mut m, &[(s_load_data, subb_ld)]);
    let subb_cls = emit(
        &mut m,
        mb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: subb_ctor,
            heritage: Some(base_cls),
            members: subb_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
    );

    // 1. Plain object `plainObj.loadData = plain_ld`
    let plain_raw = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });
    let plain_cl = closure_of(&mut m, mb, plain_ld);
    emit_void(
        &mut m,
        mb,
        Op::StoreProp {
            object: plain_raw,
            name: s_load_data,
            value: plain_cl,
        },
    );

    // 2. Clean `subA` (`tag = tagA`) and clean `subB` (`tag = tagB`)
    let suba_inst = emit(
        &mut m,
        mb,
        Op::Call {
            callee: suba_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );
    let tag_a_iid = InstId::new(m.insts.len() as u32);
    let tag_a = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });
    emit_void(
        &mut m,
        mb,
        Op::StoreProp {
            object: suba_inst,
            name: s_tag,
            value: tag_a,
        },
    );

    let subb_inst = emit(
        &mut m,
        mb,
        Op::Call {
            callee: subb_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );
    let tag_b_iid = InstId::new(m.insts.len() as u32);
    let tag_b = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });
    emit_void(
        &mut m,
        mb,
        Op::StoreProp {
            object: subb_inst,
            name: s_tag,
            value: tag_b,
        },
    );

    // 3. Separate `subA_patched` (`tag = tagAPatched`) whose `onActive()` runs BEFORE
    // `lateOverride(subA_patched, subb_ld_cl)` attaches own `.loadData`!
    let suba_patched = emit(
        &mut m,
        mb,
        Op::Call {
            callee: suba_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );
    let tag_ap_iid = InstId::new(m.insts.len() as u32);
    let tag_ap = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });
    emit_void(
        &mut m,
        mb,
        Op::StoreProp {
            object: suba_patched,
            name: s_tag,
            value: tag_ap,
        },
    );

    for recv in [suba_inst, subb_inst, suba_patched] {
        let oa = emit(
            &mut m,
            mb,
            Op::LoadProp {
                object: recv,
                name: s_on_active,
            },
        );
        let _ = emit(
            &mut m,
            mb,
            Op::Call {
                callee: oa,
                this: Some(recv),
                args: Vec::new(),
                kind: CallKind::Dynamic,
            },
        );
    }

    // Attach `subb_ld` as an OWN property on `suba_patched` via `lateOverride`!
    let subb_ld_cl = closure_of(&mut m, mb, subb_ld);
    let lo_cl = closure_of(&mut m, mb, late_override_fn);
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: lo_cl,
            this: None,
            args: vec![suba_patched, subb_ld_cl],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, mb, Op::Return { value: None });

    // Force `0-CFA` collapse (`Some(0)`) just like whole-module `modules.abc`!
    let base = CallGraph::build(&m);
    let cfg = PtaConfig {
        context_collapse_threshold: Some(0),
        ..PtaConfig::default()
    };
    let (_, tables, stats) = analyze(&m, &base, &cfg).into_parts();
    assert!(!stats.capped);
    let oracle = Rung2AliasOracle::new(&m, tables, stats);

    // `SubA#loadData` sees `tag_a` and `tag_ap` ONLY — NEVER `tag_b` from `SubB`!
    let q_a = oracle.query(suba_tag_val, suba_this_read_iid);
    assert!(!q_a.has_unknown);
    let mut exp_a = vec![tag_a_iid, tag_ap_iid];
    exp_a.sort_unstable();
    assert_eq!(q_a.sites.iter().collect::<Vec<_>>(), exp_a);

    // `SubB#loadData` sees `tag_b` AND `tag_ap` (from `suba_patched`'s own `.loadData = subb_ld`
    // re-arming `FilterThis`!) — NEVER clean `suba_inst`'s `tag_a`!
    let q_b = oracle.query(subb_tag, subb_tag_read_iid);
    assert!(!q_b.has_unknown);
    let mut exp_b = vec![tag_b_iid, tag_ap_iid];
    exp_b.sort_unstable();
    assert_eq!(q_b.sites.iter().collect::<Vec<_>>(), exp_b);
}

/// Fix 3b: Untracked helper `patchProto(SubB)` writing `C.prototype.loadData = customFn`
/// soundly marks `SubB` open (forwarding `subB` to `customFn`) while keeping `SubA`
/// (not passed to `patchProto`) cleanly isolated!
#[test]
fn untracked_helper_prototype_mutation_stays_sound_while_keeping_clean_siblings_precise() {
    let mut m = Module::new();
    let cid = make_esm_record(
        &mut m,
        "L@bundle:app/ds/ProtoPatch;",
        "pp",
        &[],
        vec![],
        vec![],
    );

    let s_proto = m.sym.intern("prototype");
    let s_on_active = m.sym.intern("onActive");
    let s_load_data = m.sym.intern("loadData");
    let s_tag = m.sym.intern("tag");
    let c_empty_obj = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    let (base_ctor, bc_b, bc_p) = add_cls_fn(&mut m, cid, "Base", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        bc_b,
        Op::Return {
            value: Some(bc_p[2]),
        },
    );

    let (on_active_fn, oa_b, oa_p) = add_cls_fn(&mut m, cid, "onActive", FunctionKind::Function, 0);
    let ld_callee = emit(
        &mut m,
        oa_b,
        Op::LoadProp {
            object: oa_p[2],
            name: s_load_data,
        },
    );
    let _ = emit(
        &mut m,
        oa_b,
        Op::Call {
            callee: ld_callee,
            this: Some(oa_p[2]),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, oa_b, Op::Return { value: None });

    let (suba_ctor, sa_b, sa_p) = add_cls_fn(&mut m, cid, "SubA", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        sa_b,
        Op::Return {
            value: Some(sa_p[2]),
        },
    );
    let (suba_ld, sal_b, sal_p) =
        add_cls_fn(&mut m, cid, "subA_loadData", FunctionKind::Function, 0);
    let suba_tag_iid = InstId::new(m.insts.len() as u32);
    let suba_tag = emit(
        &mut m,
        sal_b,
        Op::LoadProp {
            object: sal_p[2],
            name: s_tag,
        },
    );
    emit_void(
        &mut m,
        sal_b,
        Op::Return {
            value: Some(suba_tag),
        },
    );

    let (subb_ctor, sb_b, sb_p) = add_cls_fn(&mut m, cid, "SubB", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        sb_b,
        Op::Return {
            value: Some(sb_p[2]),
        },
    );
    let (subb_ld, sbl_b, _sbl_p) =
        add_cls_fn(&mut m, cid, "subB_loadData", FunctionKind::Function, 0);
    emit_void(&mut m, sbl_b, Op::Return { value: None });

    // `patchProto(cls, fn) { cls.prototype.loadData = fn; }`
    let (patch_fn, pp_b, pp_p) = add_cls_fn(&mut m, cid, "patchProto", FunctionKind::Function, 2);
    let cls_proto = emit(
        &mut m,
        pp_b,
        Op::LoadProp {
            object: pp_p[3],
            name: s_proto,
        },
    );
    emit_void(
        &mut m,
        pp_b,
        Op::StoreProp {
            object: cls_proto,
            name: s_load_data,
            value: pp_p[4],
        },
    );
    emit_void(&mut m, pp_b, Op::Return { value: None });

    let (_main_fn, mb, _mp) = add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    let base_members = build_class_members_const(&mut m, &[(s_on_active, on_active_fn)]);
    let base_cls = emit(
        &mut m,
        mb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: base_ctor,
            heritage: None,
            members: base_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
    );
    let suba_members = build_class_members_const(&mut m, &[(s_load_data, suba_ld)]);
    let suba_cls = emit(
        &mut m,
        mb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: suba_ctor,
            heritage: Some(base_cls),
            members: suba_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
    );
    let subb_members = build_class_members_const(&mut m, &[(s_load_data, subb_ld)]);
    let subb_cls = emit(
        &mut m,
        mb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: subb_ctor,
            heritage: Some(base_cls),
            members: subb_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
    );

    // Patch `SubB.prototype.loadData = suba_ld` via `patchProto(SubB, suba_ld_cl)`!
    let suba_ld_cl = closure_of(&mut m, mb, suba_ld);
    let patch_cl = closure_of(&mut m, mb, patch_fn);
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: patch_cl,
            this: None,
            args: vec![subb_cls, suba_ld_cl],
            kind: CallKind::Dynamic,
        },
    );

    let suba_inst = emit(
        &mut m,
        mb,
        Op::Call {
            callee: suba_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );
    let tag_a_iid = InstId::new(m.insts.len() as u32);
    let tag_a = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });
    emit_void(
        &mut m,
        mb,
        Op::StoreProp {
            object: suba_inst,
            name: s_tag,
            value: tag_a,
        },
    );

    let subb_inst = emit(
        &mut m,
        mb,
        Op::Call {
            callee: subb_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );
    let tag_b_iid = InstId::new(m.insts.len() as u32);
    let tag_b = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });
    emit_void(
        &mut m,
        mb,
        Op::StoreProp {
            object: subb_inst,
            name: s_tag,
            value: tag_b,
        },
    );

    for recv in [suba_inst, subb_inst] {
        let oa = emit(
            &mut m,
            mb,
            Op::LoadProp {
                object: recv,
                name: s_on_active,
            },
        );
        let _ = emit(
            &mut m,
            mb,
            Op::Call {
                callee: oa,
                this: Some(recv),
                args: Vec::new(),
                kind: CallKind::Dynamic,
            },
        );
    }
    emit_void(&mut m, mb, Op::Return { value: None });

    let base = CallGraph::build(&m);
    let cfg = PtaConfig {
        context_collapse_threshold: Some(0),
        ..PtaConfig::default()
    };
    let (_, tables, stats) = analyze(&m, &base, &cfg).into_parts();
    let oracle = Rung2AliasOracle::new(&m, tables, stats);

    // Soundness: because `SubB` was passed to `patchProto`, `SubB` is marked open,
    // so `suba_ld` soundly receives BOTH `tag_a` and `tag_b`!
    let q = oracle.query(suba_tag, suba_tag_iid);
    assert!(!q.has_unknown);
    let mut exp = vec![tag_a_iid, tag_b_iid];
    exp.sort_unstable();
    assert_eq!(q.sites.iter().collect::<Vec<_>>(), exp);
}
