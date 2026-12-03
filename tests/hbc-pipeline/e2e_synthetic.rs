//! Hermetic L1 cross-crate pipeline tests for `.hbc` (`v84`–`v96`), `.apk`/`.ipa`/RNOH `.hap`
//! unpacking, Metro module recovery, `erek-opt`, `erek-analysis` (`CallGraph` + Rung-2 `PTA`),
//! `erek-taint` (`rn_preset` + `RN_HARNESS_FUNC`), and `--split-modules` decompilation.

use std::sync::Arc;

use erek_abc_file::{AccessFlags, Builder as AbcBuilder, Type};
use erek_abc_isa::Bytecode;
use erek_analysis::callgraph::CallGraph;
use erek_analysis::control::Dominators;
use erek_analysis::dataflow::pta::{self, PtaConfig};
use erek_analysis::module_link::ModuleLinkTable;
use erek_decompile::{
    EmitOptions, SplitFileKind, SplitPathPolicy, decompile_module, decompile_module_split,
};
use erek_hbc_file::{FunctionSpec, HbcBuilder, HbcFile, disassemble_hbc};
use erek_hbc_isa::{FunctionId, HbcOp, HbcVersion, Reg, call_arg_reg};
use erek_hbc_lift::lift_hbc;
use erek_ir::{FuncId, verify_module};
use erek_model_rn::{
    RN_CHANNEL_CANARY_POLICY, RN_HARNESS_FUNC, RN_SPECIFIER_POLICY, build_rn_reactive_index,
    is_rn_external_sdk, peel_rn_logical_path, recover_metro_modules, rn_preset,
    strip_rn_descriptor, synthesize_rn_harness,
};
use erek_opt::optimize_module;
use erek_pkg::{BytecodeKind, ContainerKind, pkg_modules};
use erek_taint::driver::run_taint;

fn crc32_ieee(data: &[u8]) -> u32 {
    let mut crc = 0xFFFF_FFFFu32;
    for &b in data {
        crc ^= u32::from(b);
        for _ in 0..8 {
            crc = (crc >> 1) ^ (0xEDB8_8320 & (crc & 1).wrapping_neg());
        }
    }
    !crc
}

fn build_stored_zip(entries: &[(&str, &[u8])]) -> Vec<u8> {
    let mut buf = Vec::new();
    let mut offsets = Vec::with_capacity(entries.len());
    for &(name, data) in entries {
        offsets.push(buf.len() as u32);
        let crc = crc32_ieee(data);
        let len = data.len() as u32;
        buf.extend_from_slice(&0x0403_4b50u32.to_le_bytes());
        buf.extend_from_slice(&20u16.to_le_bytes());
        buf.extend_from_slice(&[0u8; 8]);
        buf.extend_from_slice(&crc.to_le_bytes());
        buf.extend_from_slice(&len.to_le_bytes());
        buf.extend_from_slice(&len.to_le_bytes());
        buf.extend_from_slice(&(name.len() as u16).to_le_bytes());
        buf.extend_from_slice(&0u16.to_le_bytes());
        buf.extend_from_slice(name.as_bytes());
        buf.extend_from_slice(data);
    }
    let cd_offset = buf.len() as u32;
    for (&(name, data), &local_off) in entries.iter().zip(&offsets) {
        let crc = crc32_ieee(data);
        let len = data.len() as u32;
        buf.extend_from_slice(&0x0201_4b50u32.to_le_bytes());
        buf.extend_from_slice(&20u16.to_le_bytes());
        buf.extend_from_slice(&20u16.to_le_bytes());
        buf.extend_from_slice(&[0u8; 8]);
        buf.extend_from_slice(&crc.to_le_bytes());
        buf.extend_from_slice(&len.to_le_bytes());
        buf.extend_from_slice(&len.to_le_bytes());
        buf.extend_from_slice(&(name.len() as u16).to_le_bytes());
        buf.extend_from_slice(&[0u8; 12]);
        buf.extend_from_slice(&local_off.to_le_bytes());
        buf.extend_from_slice(name.as_bytes());
    }
    let cd_size = buf.len() as u32 - cd_offset;
    let count = entries.len() as u16;
    buf.extend_from_slice(&0x0605_4b50u32.to_le_bytes());
    buf.extend_from_slice(&[0u8; 4]);
    buf.extend_from_slice(&count.to_le_bytes());
    buf.extend_from_slice(&count.to_le_bytes());
    buf.extend_from_slice(&cd_size.to_le_bytes());
    buf.extend_from_slice(&cd_offset.to_le_bytes());
    buf.extend_from_slice(&0u16.to_le_bytes());
    buf
}

fn build_tiny_abc() -> Vec<u8> {
    let mut b = AbcBuilder::new();
    b.set_api(12, "");
    let cls = b.add_global_class();
    let proto = b.create_proto(Type::Void, &[]);
    let (code, _) = erek_abc_isa::encode(&[Bytecode::Returnundefined]).expect("encode abc");
    b.class_add_method(cls, "func_main_0", proto, AccessFlags::STATIC, &code, 2, 3);
    b.deduplicate();
    b.finalize().expect("finalize abc")
}

fn rn_split_extra_keys(record_name: &str, _out: &mut Vec<String>) {
    let _ = record_name;
}

fn rn_split_lookup_keys(raw_spec: &str) -> Option<Vec<String>> {
    if is_rn_external_sdk(raw_spec) {
        return None;
    }
    let peeled = peel_rn_logical_path(raw_spec);
    if peeled.is_empty() {
        return None;
    }
    let stripped = erek_decompile::sugar::strip_known_ext(peeled);
    let mut out = vec![peeled.to_owned()];
    if stripped != peeled {
        out.push(stripped.to_owned());
    }
    out.push(format!("{stripped}/index"));
    Some(out)
}

const TEST_RN_SPLIT_POLICY: SplitPathPolicy = SplitPathPolicy {
    strip_descriptor: strip_rn_descriptor,
    is_external_sdk: is_rn_external_sdk,
    peel_logical_path: peel_rn_logical_path,
    extra_record_keys: rn_split_extra_keys,
    internal_bundle_lookup_keys: rn_split_lookup_keys,
};

fn synthesize_metro_rn_hbc(version: HbcVersion, tainted: bool) -> Vec<u8> {
    let mut b = HbcBuilder::new(version);
    let s_global = b.add_string("global");
    let s_d = b.add_identifier("__d");
    let s_r = b.add_identifier("__r");
    let s_mod0_name = b.add_string("src/index.js");
    let s_mod1_name = b.add_string("src/net.js");
    let s_mod0_fn = b.add_string("mod0_factory");
    let s_mod1_fn = b.add_string("mod1_factory");
    let s_send_fn = b.add_string("sendFn");
    let s_send_prop = b.add_identifier("send");
    let s_clipboard = b.add_identifier("Clipboard");
    let s_get_string = b.add_identifier("getString");
    let s_fetch = b.add_identifier("fetch");
    let s_safe_url = b.add_string("https://safe.example/ping");
    let s_app_reg = b.add_identifier("AppRegistry");
    let s_reg_comp = b.add_identifier("registerComponent");
    let s_demo_app = b.add_string("DemoApp");
    let s_provider = b.add_string("appProvider");
    let s_root_comp = b.add_string("rootComponent");
    let s_token = b.add_identifier("token");

    let fs0 = 20u32;
    let mut fn0_ops = vec![
        HbcOp::DeclareGlobalVar { name_id: s_d },
        HbcOp::DeclareGlobalVar { name_id: s_r },
        HbcOp::GetGlobalObject { dst: Reg(0) },
        HbcOp::LoadConstUndefined { dst: Reg(1) },
        // __d(fn1, 0, [1], "src/index.js")
        HbcOp::GetById {
            dst: Reg(2),
            obj: Reg(0),
            cache_idx: 1,
            name_id: s_d,
        },
        HbcOp::CreateClosure {
            dst: Reg(3),
            env: Reg(1),
            func_id: FunctionId(1),
        },
        HbcOp::LoadConstZero { dst: Reg(4) },
        HbcOp::NewArray {
            dst: Reg(5),
            size: 1,
        },
        HbcOp::LoadConstInt {
            dst: Reg(6),
            value: 1,
        },
        HbcOp::PutOwnByIndex {
            obj: Reg(5),
            value: Reg(6),
            index: 0,
        },
        HbcOp::LoadConstString {
            dst: Reg(7),
            str_id: s_mod0_name,
        },
    ];
    for (idx, src) in [(0, 1u32), (1, 3), (2, 4), (3, 5), (4, 7)] {
        fn0_ops.push(HbcOp::Mov {
            dst: call_arg_reg(fs0, idx).expect("call slot"),
            src: Reg(src),
        });
    }
    fn0_ops.push(HbcOp::Call {
        dst: Reg(8),
        callee: Reg(2),
        argc: 5,
    });

    // __d(fn2, 1, [], "src/net.js")
    fn0_ops.extend([
        HbcOp::CreateClosure {
            dst: Reg(3),
            env: Reg(1),
            func_id: FunctionId(2),
        },
        HbcOp::LoadConstInt {
            dst: Reg(4),
            value: 1,
        },
        HbcOp::NewArray {
            dst: Reg(5),
            size: 0,
        },
        HbcOp::LoadConstString {
            dst: Reg(7),
            str_id: s_mod1_name,
        },
    ]);
    for (idx, src) in [(0, 1u32), (1, 3), (2, 4), (3, 5), (4, 7)] {
        fn0_ops.push(HbcOp::Mov {
            dst: call_arg_reg(fs0, idx).expect("call slot"),
            src: Reg(src),
        });
    }
    fn0_ops.extend([
        HbcOp::Call {
            dst: Reg(8),
            callee: Reg(2),
            argc: 5,
        },
        // AppRegistry.registerComponent("DemoApp", fn4)
        HbcOp::GetById {
            dst: Reg(2),
            obj: Reg(0),
            cache_idx: 2,
            name_id: s_app_reg,
        },
        HbcOp::GetById {
            dst: Reg(3),
            obj: Reg(2),
            cache_idx: 3,
            name_id: s_reg_comp,
        },
        HbcOp::LoadConstString {
            dst: Reg(4),
            str_id: s_demo_app,
        },
        HbcOp::CreateClosure {
            dst: Reg(5),
            env: Reg(1),
            func_id: FunctionId(4),
        },
        HbcOp::Call3 {
            dst: Reg(8),
            callee: Reg(3),
            arg0: Reg(2),
            arg1: Reg(4),
            arg2: Reg(5),
        },
        // __r(0)
        HbcOp::GetById {
            dst: Reg(2),
            obj: Reg(0),
            cache_idx: 4,
            name_id: s_r,
        },
        HbcOp::LoadConstZero { dst: Reg(4) },
        HbcOp::Call2 {
            dst: Reg(8),
            callee: Reg(2),
            arg0: Reg(1),
            arg1: Reg(4),
        },
        HbcOp::Ret { value: Reg(1) },
    ]);
    b.add_function(FunctionSpec::new(s_global, 1, fs0, fn0_ops));

    // fn1: mod0_factory
    let mut fn1_ops = vec![
        HbcOp::LoadParam {
            dst: Reg(0),
            param_idx: 2,
        }, // _$$_REQUIRE
        HbcOp::LoadParam {
            dst: Reg(1),
            param_idx: 7,
        }, // _dependencyMap
        HbcOp::LoadConstZero { dst: Reg(2) },
        HbcOp::GetByVal {
            dst: Reg(3),
            obj: Reg(1),
            key: Reg(2),
        },
        HbcOp::LoadConstUndefined { dst: Reg(4) },
        HbcOp::Call2 {
            dst: Reg(5),
            callee: Reg(0),
            arg0: Reg(4),
            arg1: Reg(3),
        },
    ];
    if tainted {
        fn1_ops.extend([
            HbcOp::GetGlobalObject { dst: Reg(6) },
            HbcOp::GetById {
                dst: Reg(7),
                obj: Reg(6),
                cache_idx: 1,
                name_id: s_clipboard,
            },
            HbcOp::GetById {
                dst: Reg(8),
                obj: Reg(7),
                cache_idx: 2,
                name_id: s_get_string,
            },
            HbcOp::Call1 {
                dst: Reg(9),
                callee: Reg(8),
                arg0: Reg(7),
            },
        ]);
    } else {
        fn1_ops.push(HbcOp::LoadConstString {
            dst: Reg(9),
            str_id: s_safe_url,
        });
    }
    fn1_ops.extend([
        HbcOp::GetById {
            dst: Reg(10),
            obj: Reg(5),
            cache_idx: 3,
            name_id: s_send_prop,
        },
        HbcOp::Call2 {
            dst: Reg(11),
            callee: Reg(10),
            arg0: Reg(5),
            arg1: Reg(9),
        },
        HbcOp::Ret { value: Reg(4) },
    ]);
    b.add_function(FunctionSpec::new(s_mod0_fn, 8, 14, fn1_ops));

    // fn2: mod1_factory
    let fn2_ops = vec![
        HbcOp::LoadParam {
            dst: Reg(0),
            param_idx: 6,
        },
        HbcOp::LoadConstUndefined { dst: Reg(1) },
        HbcOp::CreateClosure {
            dst: Reg(2),
            env: Reg(1),
            func_id: FunctionId(3),
        },
        HbcOp::PutById {
            obj: Reg(0),
            value: Reg(2),
            cache_idx: 1,
            name_id: s_send_prop,
        },
        HbcOp::Ret { value: Reg(1) },
    ];
    b.add_function(FunctionSpec::new(s_mod1_fn, 8, 6, fn2_ops));

    // fn3: sendFn(url=1) -> fetch(url)
    let fn3_ops = vec![
        HbcOp::LoadParam {
            dst: Reg(0),
            param_idx: 1,
        },
        HbcOp::GetGlobalObject { dst: Reg(1) },
        HbcOp::GetById {
            dst: Reg(2),
            obj: Reg(1),
            cache_idx: 1,
            name_id: s_fetch,
        },
        HbcOp::LoadConstUndefined { dst: Reg(3) },
        HbcOp::Call2 {
            dst: Reg(4),
            callee: Reg(2),
            arg0: Reg(3),
            arg1: Reg(0),
        },
        HbcOp::Ret { value: Reg(4) },
    ];
    b.add_function(FunctionSpec::new(s_send_fn, 2, 8, fn3_ops));

    // fn4: appProvider() -> return rootComponent
    let fn4_ops = vec![
        HbcOp::LoadConstUndefined { dst: Reg(0) },
        HbcOp::CreateClosure {
            dst: Reg(1),
            env: Reg(0),
            func_id: FunctionId(5),
        },
        HbcOp::Ret { value: Reg(1) },
    ];
    b.add_function(FunctionSpec::new(s_provider, 1, 4, fn4_ops));

    // fn5: rootComponent(props=1)
    let mut fn5_ops = vec![HbcOp::LoadConstUndefined { dst: Reg(0) }];
    if tainted {
        fn5_ops.extend([
            HbcOp::LoadParam {
                dst: Reg(1),
                param_idx: 1,
            },
            HbcOp::GetById {
                dst: Reg(2),
                obj: Reg(1),
                cache_idx: 1,
                name_id: s_token,
            },
            HbcOp::GetGlobalObject { dst: Reg(3) },
            HbcOp::GetById {
                dst: Reg(4),
                obj: Reg(3),
                cache_idx: 2,
                name_id: s_fetch,
            },
            HbcOp::Call2 {
                dst: Reg(5),
                callee: Reg(4),
                arg0: Reg(0),
                arg1: Reg(2),
            },
        ]);
    }
    fn5_ops.push(HbcOp::Ret { value: Reg(0) });
    b.add_function(FunctionSpec::new(s_root_comp, 2, 8, fn5_ops));

    b.build().expect("build synthetic Metro RN HBC")
}

#[test]
fn apk_ipa_and_rnoh_hap_full_pipeline_across_v84_v89_v96() {
    for version in [HbcVersion::V84, HbcVersion::V89, HbcVersion::V96] {
        let tainted_hbc = synthesize_metro_rn_hbc(version, true);
        let clean_hbc = synthesize_metro_rn_hbc(version, false);

        // 1. Package into Android .apk, iOS .ipa, and RNOH hybrid .hap and unpack via `erek-pkg`.
        let apk = build_stored_zip(&[
            ("AndroidManifest.xml", b"<manifest/>"),
            ("assets/index.android.bundle", &tainted_hbc),
        ]);
        let ipa = build_stored_zip(&[
            ("Payload/Demo.app/Info.plist", b"<plist/>"),
            ("Payload/Demo.app/main.jsbundle", &tainted_hbc),
        ]);
        let tiny_abc = build_tiny_abc();
        let rnoh_hap = build_stored_zip(&[
            (
                "module.json",
                br#"{"module":{"name":"entry","type":"entry"}}"#,
            ),
            ("ets/modules.abc", &tiny_abc),
            ("resources/rawfile/bundle.harmony.js", &tainted_hbc),
        ]);

        let apk_mods = pkg_modules(&apk).expect("unpack apk");
        assert_eq!(apk_mods.len(), 1);
        assert_eq!(apk_mods[0].container_kind, ContainerKind::AndroidApk);
        assert_eq!(apk_mods[0].kind, BytecodeKind::Hbc);

        let ipa_mods = pkg_modules(&ipa).expect("unpack ipa");
        assert_eq!(ipa_mods.len(), 1);
        assert_eq!(ipa_mods[0].container_kind, ContainerKind::IosIpa);
        assert_eq!(ipa_mods[0].kind, BytecodeKind::Hbc);

        let hap_mods = pkg_modules(&rnoh_hap).expect("unpack rnoh hap");
        assert_eq!(hap_mods.len(), 2);
        assert!(hap_mods.iter().any(|m| m.kind == BytecodeKind::Abc));
        assert!(hap_mods.iter().any(|m| m.kind == BytecodeKind::Hbc));

        // 2. Decode -> .hasm -> lift_hbc -> verify_module.
        let decoded = HbcFile::decode(apk_mods[0].data.as_slice()).expect("decode HBC");
        assert_eq!(decoded.header.version, version);
        let hasm = disassemble_hbc(&decoded);
        assert!(hasm.contains("CreateClosure") && hasm.contains("GetById"));

        let mut ir_mod = lift_hbc(&decoded).expect("lift HBC");
        assert!(verify_module(&ir_mod).is_ok(), "lifted IR must verify");

        // 3. Metro module recovery (`erek-model-rn`).
        let stats = recover_metro_modules(&mut ir_mod);
        assert_eq!(stats.modules_recovered, 2);
        assert_eq!(stats.factory_requires_rewritten, 1);
        assert_eq!(stats.global_requires_rewritten, 1);
        assert!(
            verify_module(&ir_mod).is_ok(),
            "Metro-recovered IR must verify"
        );

        // 4. Decompile both single-file and `--split-modules` BEFORE `optimize_module`.
        let single_js = decompile_module(&ir_mod, &EmitOptions::default());
        assert!(single_js.text.contains("Clipboard") && single_js.text.contains("fetch"));

        let split_opts = EmitOptions {
            split_policy: Some(TEST_RN_SPLIT_POLICY),
            ..EmitOptions::default()
        };
        let split = decompile_module_split(&ir_mod, &split_opts);
        let index_file = split
            .files
            .iter()
            .find(|f| f.rel_path == "src/index.js" && f.kind != SplitFileKind::Json)
            .expect("split src/index.js");
        let net_file = split
            .files
            .iter()
            .find(|f| f.rel_path == "src/net.js" && f.kind != SplitFileKind::Json)
            .expect("split src/net.js");
        assert!(
            index_file.text.contains("require(\"./net.js\")"),
            "expected rewritten relative require in src/index.js:\n{}",
            index_file.text
        );
        assert!(
            net_file.text.contains("fetch"),
            "expected fetch in src/net.js:\n{}",
            net_file.text
        );

        // 5. `erek-opt` full optimization pipeline + post-opt `verify_module`.
        let mut opt_mod = ir_mod.clone();
        let _ = optimize_module(&mut opt_mod);
        let opt_ver = verify_module(&opt_mod);
        assert!(
            opt_ver.is_ok(),
            "post-opt IR failed verify: {:?}",
            opt_ver.errors
        );

        // 6. `erek-analysis` (`CallGraph` + Semi-NCA `Dominators` + Rung-2 `PTA`).
        let links = ModuleLinkTable::build_with_policy(&ir_mod, None, RN_SPECIFIER_POLICY);
        let reactive = Arc::new(build_rn_reactive_index(&ir_mod, &links));
        let base_cg = CallGraph::build_with_reactive(&ir_mod, &links, &reactive);
        let dom = Dominators::normal(&ir_mod, FuncId::new(0));
        assert!(!dom.rpo().is_empty());

        let pta_cfg = PtaConfig {
            reactive_model: Some(Arc::clone(&reactive)),
            canary_policy: RN_CHANNEL_CANARY_POLICY,
            ..PtaConfig::default()
        };
        let pta_out = pta::analyze_with_links_and_roots(&ir_mod, &links, &base_cg, &pta_cfg, None);
        assert!(!pta_out.stats().capped, "PTA should converge cleanly");

        // 7. `erek-model-rn` lifecycle harness synthesis + `erek-taint` (`rn_preset()`).
        let harness = synthesize_rn_harness(&mut ir_mod, &links, None);
        let harness_fid = harness.func.expect("RN harness synthesized");
        assert_eq!(
            ir_mod
                .sym
                .resolve(ir_mod.func(harness_fid).expect("harness").name),
            Some(RN_HARNESS_FUNC)
        );
        assert!(verify_module(&ir_mod).is_ok());

        let taint_rep = run_taint(&ir_mod, &rn_preset());
        assert!(
            taint_rep.hits.iter().any(|h| h.sink == "fetch"),
            "expected RN taint flow to fetch on {version:?}, got: {:?}",
            taint_rep.hits
        );

        // Clean control bundle must produce zero taint hits.
        let clean_decoded = HbcFile::decode(&clean_hbc).expect("decode clean HBC");
        let mut clean_ir = lift_hbc(&clean_decoded).expect("lift clean HBC");
        let _ = recover_metro_modules(&mut clean_ir);
        let clean_links = ModuleLinkTable::build_with_policy(&clean_ir, None, RN_SPECIFIER_POLICY);
        let _ = synthesize_rn_harness(&mut clean_ir, &clean_links, None);
        let clean_rep = run_taint(&clean_ir, &rn_preset());
        assert!(
            clean_rep.hits.is_empty(),
            "clean RN bundle must produce 0 taint hits on {version:?}, got: {:?}",
            clean_rep.hits
        );
    }
}
