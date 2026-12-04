//! Negative precision gates, `N20` bit-exact linked-IR & `SinkHit` determinism,
//! `256 KiB` small-stack verification, and `RNOH004` callback / preset catalog
//! tests for `erek-model-rnoh` (`ADR-26` §3, `#111`).

mod common;

use common::{assemble_abc, build_and_lift_rnoh_hap, synth_launcher_and_push_abc};
use erek_hbc_file::{FunctionId, FunctionSpec, HbcBuilder, HbcOp, HbcVersion, Reg as HbcReg};
use erek_ir::{modules_structurally_eq, verify_module};
use erek_model_rnoh::{
    RNOH_PRESET_VERSION, RNOH_RULES, apply_rnoh_preset, is_rnoh_external_sdk, link_rnoh_modules,
    link_rnoh_tagged_modules, peel_rnoh_logical_path, rnoh_preset, run_rnoh_taint,
};
use erek_pkg::BytecodeKind;

fn synth_combined_positive_hbc() -> Vec<u8> {
    let mut b = HbcBuilder::new(HbcVersion::V99);
    let g = b.add_identifier("global");
    let on_push = b.add_identifier("onPush");
    let id_linking = b.add_identifier("Linking");
    let id_get_url = b.add_identifier("getInitialURL");
    let id_open_url = b.add_identifier("openURL");
    let id_tmr = b.add_identifier("TurboModuleRegistry");
    let id_get_enf = b.add_identifier("getEnforcing");
    let id_open_want = b.add_identifier("openWant");
    let id_dee = b.add_identifier("DeviceEventEmitter");
    let id_add_listener = b.add_identifier("addListener");
    let s_launcher = b.add_string("BridgeLauncher");
    let s_push = b.add_string("onPushSecret");

    b.add_function(FunctionSpec::new(
        g,
        1,
        9,
        vec![
            HbcOp::GetGlobalObject { dst: HbcReg(0) },
            HbcOp::TryGetById {
                dst: HbcReg(1),
                obj: HbcReg(0),
                cache_idx: 0,
                name_id: id_linking,
            },
            HbcOp::GetById {
                dst: HbcReg(2),
                obj: HbcReg(1),
                cache_idx: 1,
                name_id: id_get_url,
            },
            HbcOp::Call1 {
                dst: HbcReg(3),
                callee: HbcReg(2),
                arg0: HbcReg(1),
            },
            HbcOp::TryGetById {
                dst: HbcReg(4),
                obj: HbcReg(0),
                cache_idx: 2,
                name_id: id_tmr,
            },
            HbcOp::GetById {
                dst: HbcReg(5),
                obj: HbcReg(4),
                cache_idx: 3,
                name_id: id_get_enf,
            },
            HbcOp::LoadConstString {
                dst: HbcReg(6),
                str_id: s_launcher,
            },
            HbcOp::Call2 {
                dst: HbcReg(4),
                callee: HbcReg(5),
                arg0: HbcReg(4),
                arg1: HbcReg(6),
            },
            HbcOp::GetById {
                dst: HbcReg(5),
                obj: HbcReg(4),
                cache_idx: 4,
                name_id: id_open_want,
            },
            HbcOp::Call2 {
                dst: HbcReg(7),
                callee: HbcReg(5),
                arg0: HbcReg(4),
                arg1: HbcReg(3),
            },
            HbcOp::TryGetById {
                dst: HbcReg(1),
                obj: HbcReg(0),
                cache_idx: 5,
                name_id: id_dee,
            },
            HbcOp::GetById {
                dst: HbcReg(2),
                obj: HbcReg(1),
                cache_idx: 6,
                name_id: id_add_listener,
            },
            HbcOp::LoadConstString {
                dst: HbcReg(3),
                str_id: s_push,
            },
            HbcOp::LoadConstUndefined { dst: HbcReg(6) },
            HbcOp::CreateClosure {
                dst: HbcReg(8),
                env: HbcReg(6),
                func_id: FunctionId(1),
            },
            HbcOp::Call3 {
                dst: HbcReg(7),
                callee: HbcReg(2),
                arg0: HbcReg(1),
                arg1: HbcReg(3),
                arg2: HbcReg(8),
            },
            HbcOp::Ret { value: HbcReg(7) },
        ],
    ));
    b.add_function(FunctionSpec::new(
        on_push,
        2,
        6,
        vec![
            HbcOp::LoadParam {
                dst: HbcReg(0),
                param_idx: 1,
            },
            HbcOp::GetGlobalObject { dst: HbcReg(1) },
            HbcOp::TryGetById {
                dst: HbcReg(2),
                obj: HbcReg(1),
                cache_idx: 0,
                name_id: id_linking,
            },
            HbcOp::GetById {
                dst: HbcReg(3),
                obj: HbcReg(2),
                cache_idx: 1,
                name_id: id_open_url,
            },
            HbcOp::Call2 {
                dst: HbcReg(4),
                callee: HbcReg(3),
                arg0: HbcReg(2),
                arg1: HbcReg(0),
            },
            HbcOp::Ret { value: HbcReg(4) },
        ],
    ));
    b.build().expect("build combined positive v99 .hbc")
}

/// Negative precision gate: non-matching TurboModule (`"UnrelatedMod"` vs `"BridgeLauncher"`)
/// and non-matching event channel (`"onOtherEvent"` vs `"onPushSecret"`) must yield
/// zero cross-bridge links and zero false-positive `SinkHit`s.
#[test]
fn negative_precision_mismatched_turbomodule_and_event_names_yield_zero_hits() {
    let abc_bytes = synth_launcher_and_push_abc();
    let hbc_bytes = {
        let mut b = HbcBuilder::new(HbcVersion::V99);
        let g = b.add_identifier("global");
        let on_other = b.add_identifier("onOther");
        let id_linking = b.add_identifier("Linking");
        let id_get_url = b.add_identifier("getInitialURL");
        let id_open_url = b.add_identifier("openURL");
        let id_tmr = b.add_identifier("TurboModuleRegistry");
        let id_get_enf = b.add_identifier("getEnforcing");
        let id_open_want = b.add_identifier("openWant");
        let id_dee = b.add_identifier("DeviceEventEmitter");
        let id_add_listener = b.add_identifier("addListener");
        let s_unrelated = b.add_string("UnrelatedMod");
        let s_other_ev = b.add_string("onOtherEvent");

        b.add_function(FunctionSpec::new(
            g,
            1,
            9,
            vec![
                HbcOp::GetGlobalObject { dst: HbcReg(0) },
                HbcOp::TryGetById {
                    dst: HbcReg(1),
                    obj: HbcReg(0),
                    cache_idx: 0,
                    name_id: id_linking,
                },
                HbcOp::GetById {
                    dst: HbcReg(2),
                    obj: HbcReg(1),
                    cache_idx: 1,
                    name_id: id_get_url,
                },
                HbcOp::Call1 {
                    dst: HbcReg(3),
                    callee: HbcReg(2),
                    arg0: HbcReg(1),
                },
                HbcOp::TryGetById {
                    dst: HbcReg(4),
                    obj: HbcReg(0),
                    cache_idx: 2,
                    name_id: id_tmr,
                },
                HbcOp::GetById {
                    dst: HbcReg(5),
                    obj: HbcReg(4),
                    cache_idx: 3,
                    name_id: id_get_enf,
                },
                HbcOp::LoadConstString {
                    dst: HbcReg(6),
                    str_id: s_unrelated,
                },
                HbcOp::Call2 {
                    dst: HbcReg(4),
                    callee: HbcReg(5),
                    arg0: HbcReg(4),
                    arg1: HbcReg(6),
                },
                HbcOp::GetById {
                    dst: HbcReg(5),
                    obj: HbcReg(4),
                    cache_idx: 4,
                    name_id: id_open_want,
                },
                HbcOp::Call2 {
                    dst: HbcReg(7),
                    callee: HbcReg(5),
                    arg0: HbcReg(4),
                    arg1: HbcReg(3),
                },
                HbcOp::TryGetById {
                    dst: HbcReg(1),
                    obj: HbcReg(0),
                    cache_idx: 5,
                    name_id: id_dee,
                },
                HbcOp::GetById {
                    dst: HbcReg(2),
                    obj: HbcReg(1),
                    cache_idx: 6,
                    name_id: id_add_listener,
                },
                HbcOp::LoadConstString {
                    dst: HbcReg(3),
                    str_id: s_other_ev,
                },
                HbcOp::LoadConstUndefined { dst: HbcReg(6) },
                HbcOp::CreateClosure {
                    dst: HbcReg(8),
                    env: HbcReg(6),
                    func_id: FunctionId(1),
                },
                HbcOp::Call3 {
                    dst: HbcReg(7),
                    callee: HbcReg(2),
                    arg0: HbcReg(1),
                    arg1: HbcReg(3),
                    arg2: HbcReg(8),
                },
                HbcOp::Ret { value: HbcReg(7) },
            ],
        ));
        b.add_function(FunctionSpec::new(
            on_other,
            2,
            6,
            vec![
                HbcOp::LoadParam {
                    dst: HbcReg(0),
                    param_idx: 1,
                },
                HbcOp::GetGlobalObject { dst: HbcReg(1) },
                HbcOp::TryGetById {
                    dst: HbcReg(2),
                    obj: HbcReg(1),
                    cache_idx: 0,
                    name_id: id_linking,
                },
                HbcOp::GetById {
                    dst: HbcReg(3),
                    obj: HbcReg(2),
                    cache_idx: 1,
                    name_id: id_open_url,
                },
                HbcOp::Call2 {
                    dst: HbcReg(4),
                    callee: HbcReg(3),
                    arg0: HbcReg(2),
                    arg1: HbcReg(0),
                },
                HbcOp::Ret { value: HbcReg(4) },
            ],
        ));
        b.build().expect("build mismatched negative v99 .hbc")
    };

    let (abc_ir, hbc_ir, _) = build_and_lift_rnoh_hap(&abc_bytes, &hbc_bytes);
    let mut cross_bridge_cfg = rnoh_preset();
    cross_bridge_cfg.sources.retain(|src| {
        !matches!(
            src,
            erek_taint::driver::SourceSpec::GlobalLoad { name }
                if name == erek_model_rn::RN_BRIDGE_PAYLOAD_GLOBAL
        )
    });
    let (linked, taint_report, link_report) = run_rnoh_taint(abc_ir, hbc_ir, &cross_bridge_cfg);
    assert!(
        verify_module(&linked).is_ok(),
        "negative linked IR must verify"
    );
    assert!(link_report.linked_turbo_modules.is_empty());
    assert_eq!(link_report.rewritten_turbo_module_sites, 0);
    assert!(link_report.linked_event_channels.is_empty());
    assert!(
        taint_report.hits.is_empty(),
        "expected zero false-positive cross-bridge SinkHits on mismatched module/event names, got: {:?}",
        taint_report.hits
    );
}

/// `N20` bit-exact linked-IR & `SinkHit` determinism across repeated `.hap` unpack +
/// lift + link + IFDS runs, AND `256 KiB` small-stack execution (`zero_recursion_gate`).
#[test]
fn n20_bit_exact_determinism_and_256kib_small_stack_gate() {
    let abc_bytes = synth_launcher_and_push_abc();
    let hbc_bytes = synth_combined_positive_hbc();

    let (abc_a, hbc_a, _) = build_and_lift_rnoh_hap(&abc_bytes, &hbc_bytes);
    let (linked_a, taint_a, rep_a) = run_rnoh_taint(abc_a, hbc_a, &rnoh_preset());
    assert!(verify_module(&linked_a).is_ok());
    assert!(
        taint_a.hits.len() >= 3,
        "expected RNOH001+RNOH003 hits: {taint_a:?}"
    );

    for _ in 0..3 {
        let (abc_b, hbc_b, _) = build_and_lift_rnoh_hap(&abc_bytes, &hbc_bytes);
        let (linked_b, taint_b, rep_b) = run_rnoh_taint(abc_b, hbc_b, &rnoh_preset());
        assert!(verify_module(&linked_b).is_ok());
        assert_eq!(rep_a, rep_b, "N20 RnohLinkReport mismatch");
        modules_structurally_eq(&linked_a, &linked_b)
            .expect("N20 bit-exact linked IR structural equality");
        assert_eq!(
            taint_a.hits, taint_b.hits,
            "N20 SinkHit ordering/content mismatch"
        );
    }

    // Execute full `.hap` unpack -> lift -> link -> verify -> taint inside a 256 KiB stack!
    let small_stack_hits = std::thread::Builder::new()
        .name("rnoh-256kib-gate".to_owned())
        .stack_size(256 * 1024)
        .spawn(move || {
            let (abc_s, hbc_s, _) = build_and_lift_rnoh_hap(&abc_bytes, &hbc_bytes);
            let (linked_s, link_rep_s) = link_rnoh_modules(abc_s.clone(), hbc_s.clone());
            assert!(verify_module(&linked_s).is_ok());
            let (_, taint_s, rep_s2) = run_rnoh_taint(abc_s, hbc_s, &rnoh_preset());
            assert_eq!(link_rep_s, rep_s2);
            taint_s.hits
        })
        .expect("spawn 256 KiB thread")
        .join()
        .expect("256 KiB thread must not overflow stack");

    assert_eq!(small_stack_hits, taint_a.hits);
}

/// `RNOH004` cross-bridge TurboModule callback (`CallbackBridgeTurboModule.readOaid(cb)`)
/// + `link_rnoh_tagged_modules` + `RNOH001`–`RNOH004` catalog & specifier invariants.
#[test]
fn rnoh004_cross_bridge_callback_and_preset_catalog_invariants() {
    assert_eq!(RNOH_PRESET_VERSION, "1.0.0");
    let rule_ids: Vec<&str> = RNOH_RULES.iter().map(|r| r.id).collect();
    assert_eq!(rule_ids, vec!["RNOH001", "RNOH002", "RNOH003", "RNOH004"]);

    let mut cfg = rnoh_preset();
    let src_len = cfg.sources.len();
    let snk_len = cfg.sinks.len();
    let sum_len = cfg.extra_summaries.len();
    apply_rnoh_preset(&mut cfg);
    assert_eq!(
        (
            cfg.sources.len(),
            cfg.sinks.len(),
            cfg.extra_summaries.len()
        ),
        (src_len, snk_len, sum_len)
    );

    assert!(is_rnoh_external_sdk("@ohos:pasteboard"));
    assert!(is_rnoh_external_sdk("turbomodule://DeviceSecret"));
    assert!(!is_rnoh_external_sdk("@rnoh/react-native-openharmony"));
    assert_eq!(
        peel_rnoh_logical_path("@bundle:com.demo.rnoh/entry/ets/Bridge"),
        "com.demo.rnoh/entry/ets/Bridge"
    );
    assert_eq!(peel_rnoh_logical_path("./src/App.tsx"), "src/App.tsx");

    const PA_CB: &str = r#"# source binary: cb_bridge.abc

# ====================
# LITERALS

0 0x100 { 1 [
	MODULE_REQUEST_ARRAY: {
		0 : @ohos.identifier.oaid,
	};
	ModuleTag: REGULAR_IMPORT, local_name: getOAID, import_name: getOAID, module_request: @ohos.identifier.oaid;
]}
1 0x200 { 4 [ string:"readOaid", method:readOaid, method_affiliate:1, i32:1, ]}

# ====================
# RECORDS

.record _ESModuleRecord {
	u32 CbMod = 0x100
}

# ====================
# METHODS

.language ECMAScript
.function any CallbackBridgeTurboModule(any a0, any a1, any a2, any a3) <static> {
	lda a2
	return
}

.language ECMAScript
.function any readOaid(any a0, any a1, any a2, any a3) <static> {
	ldexternalmodulevar 0x0
	callarg0 0x0
	sta v0
	lda a3
	callarg1 0x1, v0
	return
}

.language ECMAScript
.function any func_main_0(any a0, any a1, any a2) <static> {
	tryldglobalbyname 0x0, "UITurboModule"
	sta v0
	defineclasswithbuffer 0x1, CallbackBridgeTurboModule:(any,any,any,any), { 4 [ string:"readOaid", method:readOaid, method_affiliate:1, i32:1, ]}, 0x0, v0
	returnundefined
}

# ====================
# STRING

"#;
    let abc_bytes = assemble_abc(PA_CB, &[]);
    let hbc_bytes = {
        let mut b = HbcBuilder::new(HbcVersion::V99);
        let g = b.add_identifier("global");
        let cb_fn = b.add_identifier("onOaid");
        let id_nm = b.add_identifier("NativeModules");
        let id_cb_mod = b.add_identifier("CallbackBridge");
        let id_read = b.add_identifier("readOaid");
        let id_fetch = b.add_identifier("fetch");

        b.add_function(FunctionSpec::new(
            g,
            1,
            6,
            vec![
                HbcOp::GetGlobalObject { dst: HbcReg(0) },
                HbcOp::TryGetById {
                    dst: HbcReg(1),
                    obj: HbcReg(0),
                    cache_idx: 0,
                    name_id: id_nm,
                },
                HbcOp::GetById {
                    dst: HbcReg(2),
                    obj: HbcReg(1),
                    cache_idx: 1,
                    name_id: id_cb_mod,
                },
                HbcOp::GetById {
                    dst: HbcReg(3),
                    obj: HbcReg(2),
                    cache_idx: 2,
                    name_id: id_read,
                },
                HbcOp::LoadConstUndefined { dst: HbcReg(4) },
                HbcOp::CreateClosure {
                    dst: HbcReg(5),
                    env: HbcReg(4),
                    func_id: FunctionId(1),
                },
                HbcOp::Call2 {
                    dst: HbcReg(4),
                    callee: HbcReg(3),
                    arg0: HbcReg(2),
                    arg1: HbcReg(5),
                },
                HbcOp::Ret { value: HbcReg(4) },
            ],
        ));
        b.add_function(FunctionSpec::new(
            cb_fn,
            2,
            6,
            vec![
                HbcOp::LoadParam {
                    dst: HbcReg(0),
                    param_idx: 1,
                },
                HbcOp::GetGlobalObject { dst: HbcReg(1) },
                HbcOp::TryGetById {
                    dst: HbcReg(2),
                    obj: HbcReg(1),
                    cache_idx: 0,
                    name_id: id_fetch,
                },
                HbcOp::LoadConstUndefined { dst: HbcReg(3) },
                HbcOp::Call2 {
                    dst: HbcReg(4),
                    callee: HbcReg(2),
                    arg0: HbcReg(3),
                    arg1: HbcReg(0),
                },
                HbcOp::Ret { value: HbcReg(4) },
            ],
        ));
        b.build().expect("build RNOH004 v99 .hbc")
    };

    let (abc_ir, hbc_ir, _) = build_and_lift_rnoh_hap(&abc_bytes, &hbc_bytes);
    let tagged = abc_ir
        .clone()
        .into_iter()
        .map(|(n, m)| (n, BytecodeKind::Abc, m))
        .chain(
            hbc_ir
                .clone()
                .into_iter()
                .map(|(n, m)| (n, BytecodeKind::Hbc, m)),
        );
    let (linked_tagged, rep_tagged) = link_rnoh_tagged_modules(tagged);
    assert!(verify_module(&linked_tagged).is_ok());
    assert_eq!(rep_tagged.linked_turbo_modules, vec!["CallbackBridge"]);

    let (_, taint_rep, _) = run_rnoh_taint(abc_ir, hbc_ir, &cfg);
    assert_eq!(
        taint_rep.hits.len(),
        1,
        "expected RNOH004 callback -> fetch hit: {taint_rep:?}"
    );
    assert_eq!(taint_rep.hits[0].sink, "fetch");
}
