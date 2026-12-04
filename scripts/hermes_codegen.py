#!/usr/bin/env python3
"""Zero-recursion pure-Python Meta Hermes (.hbc) vendor verifier & ISA codegen.

Consumes verbatim, SHA-256-locked MIT header/def bundles under `vendor/hermes/v{N}/`
(never compiling Hermes C++) and generates `erek-hbc-isa/src/generated/`:
  - `mod.rs`
  - `opcodes.rs`   (`HbcVersion`, `OperandType`, `RawMnemonic`, O(1) per-version tables)
  - `builtins.rs`  (`HbcBuiltin`, `HbcBuiltinKind`, O(1) per-version Builtins.def tables)
  - `regex.rs`     (`HbcRegexOpcode` from RegexOpcodes.def)

Also enforces `ADR-26` §2.1 `erek-hbc-isa/spec/overlay.toml` completeness and
upstream doc-comment drift verification when `overlay.toml` is present.
"""

from __future__ import annotations

import hashlib
import os
import pathlib
import re
import subprocess
import tomllib
from dataclasses import dataclass
from typing import Dict, List, Optional, Set, Tuple


OPERAND_TYPES_ORDER: Tuple[Tuple[str, int, str], ...] = (
    ("Reg8", 1, "u8 register index"),
    ("Reg32", 4, "u32 wide register index"),
    ("UInt8", 1, "u8 unsigned immediate"),
    ("UInt16", 2, "u16 little-endian unsigned immediate"),
    ("UInt32", 4, "u32 little-endian unsigned immediate"),
    ("Addr8", 1, "i8 PC-relative branch offset"),
    ("Addr32", 4, "i32 little-endian PC-relative branch offset"),
    ("Imm32", 4, "i32 little-endian signed immediate"),
    ("Double", 8, "f64 IEEE-754 little-endian bit pattern"),
)


@dataclass(frozen=True)
class OpcodeDef:
    name: str
    opcode: int
    operands: Tuple[str, ...]
    doc_hash: str


@dataclass(frozen=True)
class VersionIsaSpec:
    version: int
    opcodes: Tuple[OpcodeDef, ...]
    jump_long_of: Dict[str, str]
    ret_targets: Set[str]
    string_id_ops: Dict[str, Tuple[int, ...]]
    function_id_ops: Dict[str, Tuple[int, ...]]
    bigint_id_ops: Dict[str, Tuple[int, ...]]


@dataclass(frozen=True)
class BuiltinEntry:
    variant: str
    canonical_name: str
    kind: str  # "public", "private", "js"
    obj_name: str
    fn_name: str


def _fail(msg: str) -> "NoReturn":  # type: ignore[name-defined]
    raise RuntimeError(f"hermes_codegen error: {msg}")


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _doc_digest(doc_lines: List[str]) -> str:
    norm = "\n".join(line.strip() for line in doc_lines if line.strip())
    return hashlib.sha256(norm.encode("utf-8")).hexdigest()[:16]


def _pascal_ident(raw: str) -> str:
    parts = [p for p in re.split(r"[^A-Za-z0-9]+", raw) if p]
    out: List[str] = []
    for part in parts:
        # Split ALLCAPS acronyms cleanly (e.g., "UTC" -> "Utc", "JSON" -> "Json", "URI" -> "Uri")
        if part.isupper() and len(part) > 1:
            out.append(part[0] + part[1:].lower())
        else:
            out.append(part[0].upper() + part[1:])
    joined = "".join(out)
    return joined if joined else "Unknown"


def load_hermes_upstream_toml(hermes_dir: pathlib.Path) -> dict:
    manifest_path = hermes_dir / "UPSTREAM.toml"
    if not manifest_path.is_file():
        _fail(f"missing {manifest_path}")
    return tomllib.loads(manifest_path.read_text(encoding="utf-8"))


def verify_hermes_snapshot(hermes_dir: pathlib.Path) -> Tuple[int, int]:
    data = load_hermes_upstream_toml(hermes_dir)
    versions: List[int] = [int(v) for v in data.get("versions", [])]
    if not versions:
        _fail("vendor/hermes/UPSTREAM.toml declares empty `versions`")
    files_sec: dict = data.get("files", {})
    meta_sec: dict = data.get("versions_meta", {})

    expected_vdirs = {f"v{v}" for v in versions}
    actual_entries = {
        p.name for p in hermes_dir.iterdir() if p.name != "UPSTREAM.toml" and not p.name.startswith(".")
    }
    extra_top = sorted(actual_entries - expected_vdirs)
    missing_top = sorted(expected_vdirs - actual_entries)
    if missing_top:
        _fail(f"missing Hermes version directories under {hermes_dir}: {missing_top}")
    if extra_top:
        _fail(f"unlisted entries under {hermes_dir}: {extra_top}")

    total_files = 0
    for ver in versions:
        vkey = f"v{ver}"
        if vkey not in meta_sec or int(meta_sec[vkey].get("bytecode_version", -1)) != ver:
            _fail(f"invalid or missing [versions_meta.{vkey}] in UPSTREAM.toml")
        want_files: Dict[str, str] = files_sec.get(vkey, {})
        if not want_files:
            _fail(f"empty [files.{vkey}] in UPSTREAM.toml")
        vdir = hermes_dir / vkey
        got_names = {p.name for p in vdir.iterdir() if p.is_file()}
        want_names = set(want_files.keys())
        if got_names != want_names:
            missing = sorted(want_names - got_names)
            extra = sorted(got_names - want_names)
            _fail(f"{vdir}: file mismatch (missing={missing}, extra={extra})")
        for fname, want_sha in sorted(want_files.items()):
            got_sha = _sha256_file(vdir / fname)
            if got_sha != want_sha:
                _fail(f"{vdir / fname}: SHA-256 mismatch (expected {want_sha}, got {got_sha})")
            total_files += 1

        # Cross-check BytecodeVersion.h BYTECODE_VERSION == ver
        bver_txt = (vdir / "BytecodeVersion.h").read_text(encoding="utf-8")
        m = re.search(r"BYTECODE_VERSION\s*=\s*(\d+)", bver_txt)
        if not m or int(m.group(1)) != ver:
            _fail(f"{vdir / 'BytecodeVersion.h'}: BYTECODE_VERSION does not match {ver}")

    return len(versions), total_files


def _strip_c_comments_keep_docs(lines: List[str]) -> List[Tuple[int, str, bool]]:
    """Return `(lineno, text, is_doc)` stripping `/* ... */` blocks and non-doc `//` comments."""
    out: List[Tuple[int, str, bool]] = []
    in_block = False
    for lineno, raw in enumerate(lines, 1):
        s = raw.rstrip("\r\n")
        cleaned_chars: List[str] = []
        i = 0
        n = len(s)
        doc_line = False
        while i < n:
            if in_block:
                end_idx = s.find("*/", i)
                if end_idx == -1:
                    i = n
                else:
                    in_block = False
                    i = end_idx + 2
            elif s.startswith("/*", i):
                in_block = True
                i += 2
            elif s.startswith("///", i) and not "".join(cleaned_chars).strip():
                doc_line = True
                cleaned_chars.append(s[i + 3 :])
                break
            elif s.startswith("//", i):
                break
            else:
                cleaned_chars.append(s[i])
                i += 1
        text = "".join(cleaned_chars).strip()
        if text or doc_line:
            out.append((lineno, text, doc_line))
    return out


def parse_bytecode_list_def(path: pathlib.Path, version: int) -> VersionIsaSpec:
    raw_lines = path.read_text(encoding="utf-8").splitlines()
    # Join backslash-continued lines first (used only in `#define` / `ASSERT_MONOTONE_INCREASING`)
    joined_lines: List[str] = []
    buf = ""
    for line in raw_lines:
        stripped = line.rstrip()
        if stripped.endswith("\\"):
            buf += stripped[:-1] + " "
        else:
            joined_lines.append(buf + line)
            buf = ""
    if buf:
        joined_lines.append(buf)

    items = _strip_c_comments_keep_docs(joined_lines)
    valid_op_types = {t[0] for t in OPERAND_TYPES_ORDER}

    opcodes: List[OpcodeDef] = []
    by_name: Dict[str, OpcodeDef] = {}
    jump_long_of: Dict[str, str] = {}
    ret_targets: Set[str] = set()
    string_id_ops: Dict[str, List[int]] = {}
    function_id_ops: Dict[str, List[int]] = {}
    bigint_id_ops: Dict[str, List[int]] = {}
    equal_layouts: List[Tuple[int, str, str]] = []
    monotone_assertions: List[Tuple[str, ...]] = []

    skip_ifdef_depth = 0
    doc_acc: List[str] = []
    idx = 0
    while idx < len(items):
        lineno, text, is_doc = items[idx]
        idx += 1

        if text.startswith("#ifdef ") or text.startswith("#if "):
            # `HERMES_RUN_WASM` is disabled in standard Hermes builds.
            skip_ifdef_depth += 1
            doc_acc.clear()
            continue
        if text.startswith("#endif"):
            if skip_ifdef_depth > 0:
                skip_ifdef_depth -= 1
            doc_acc.clear()
            continue
        if skip_ifdef_depth > 0:
            continue
        if text.startswith("#"):
            doc_acc.clear()
            continue
        if is_doc:
            doc_acc.append(text)
            continue

        # Handle multi-line parenthesized macro invocations such as ASSERT_MONOTONE_INCREASING(...)
        full_call = text
        while "(" in full_call and full_call.count("(") > full_call.count(")") and idx < len(items):
            _l2, t2, d2 = items[idx]
            idx += 1
            if not d2 and not t2.startswith("#"):
                full_call += " " + t2

        m_op = re.match(r"^DEFINE_OPCODE_(\d)\s*\((.*)\)$", full_call)
        if m_op:
            arity = int(m_op.group(1))
            parts = [p.strip() for p in m_op.group(2).split(",") if p.strip()]
            if len(parts) != arity + 1:
                _fail(f"{path}:{lineno}: arity mismatch in {full_call}")
            name = parts[0]
            ops = tuple(parts[1:])
            for ot in ops:
                if ot not in valid_op_types:
                    _fail(f"{path}:{lineno}: unknown operand type `{ot}` in {name}")
            op_def = OpcodeDef(name=name, opcode=len(opcodes), operands=ops, doc_hash=_doc_digest(doc_acc))
            opcodes.append(op_def)
            by_name[name] = op_def
            doc_acc.clear()
            continue

        m_jmp = re.match(r"^DEFINE_JUMP_([123])\s*\(\s*([A-Za-z0-9_]+)\s*\)$", full_call)
        if m_jmp:
            jkind = int(m_jmp.group(1))
            name = m_jmp.group(2)
            long_name = f"{name}Long"
            reg_tail = ("Reg8",) * (jkind - 1)
            d_hash = _doc_digest(doc_acc)
            short_def = OpcodeDef(
                name=name,
                opcode=len(opcodes),
                operands=("Addr8",) + reg_tail,
                doc_hash=d_hash,
            )
            opcodes.append(short_def)
            by_name[name] = short_def
            long_def = OpcodeDef(
                name=long_name,
                opcode=len(opcodes),
                operands=("Addr32",) + reg_tail,
                doc_hash=d_hash,
            )
            opcodes.append(long_def)
            by_name[long_name] = long_def
            jump_long_of[name] = long_name
            doc_acc.clear()
            continue

        m_jl = re.match(
            r"^DEFINE_JUMP_LONG_VARIANT\s*\(\s*([A-Za-z0-9_]+)\s*,\s*([A-Za-z0-9_]+)\s*\)$",
            full_call,
        )
        if m_jl:
            jump_long_of[m_jl.group(1)] = m_jl.group(2)
            continue

        if full_call.startswith("DEFINE_VALUE_BUFFER_USER("):
            continue

        m_ret = re.match(r"^DEFINE_RET_TARGET\s*\(\s*([A-Za-z0-9_]+)\s*\)$", full_call)
        if m_ret:
            ret_targets.add(m_ret.group(1))
            continue

        m_sid = re.match(r"^OPERAND_STRING_ID\s*\(\s*([A-Za-z0-9_]+)\s*,\s*(\d+)\s*\)$", full_call)
        if m_sid:
            string_id_ops.setdefault(m_sid.group(1), []).append(int(m_sid.group(2)))
            continue

        m_fid = re.match(r"^OPERAND_FUNCTION_ID\s*\(\s*([A-Za-z0-9_]+)\s*,\s*(\d+)\s*\)$", full_call)
        if m_fid:
            function_id_ops.setdefault(m_fid.group(1), []).append(int(m_fid.group(2)))
            continue

        m_bid = re.match(r"^OPERAND_BIGINT_ID\s*\(\s*([A-Za-z0-9_]+)\s*,\s*(\d+)\s*\)$", full_call)
        if m_bid:
            bigint_id_ops.setdefault(m_bid.group(1), []).append(int(m_bid.group(2)))
            continue

        m_eq = re.match(
            r"^ASSERT_EQUAL_LAYOUT([1234])\s*\(\s*([A-Za-z0-9_]+)\s*,\s*([A-Za-z0-9_]+)\s*\)$",
            full_call,
        )
        if m_eq:
            equal_layouts.append((int(m_eq.group(1)), m_eq.group(2), m_eq.group(3)))
            continue

        m_mono = re.match(r"^ASSERT_MONOTONE_INCREASING\s*\((.*)\)$", full_call)
        if m_mono:
            seq = tuple(p.strip() for p in m_mono.group(1).split(",") if p.strip())
            monotone_assertions.append(seq)
            continue

        if full_call.startswith("DEFINE_OPERAND_TYPE"):
            doc_acc.clear()
            continue

        _fail(f"{path}:{lineno}: unhandled BytecodeList.def directive: {full_call}")

    if len(opcodes) > 256:
        _fail(f"{path}: {len(opcodes)} opcodes exceeds u8 ceiling (256)")

    # Verify upstream layout and monotone assertions!
    for prefix_n, a_name, b_name in equal_layouts:
        op_a = by_name[a_name]
        op_b = by_name[b_name]
        if op_a.operands[:prefix_n] != op_b.operands[:prefix_n]:
            _fail(f"{path}: ASSERT_EQUAL_LAYOUT{prefix_n}({a_name}, {b_name}) failed")
    for seq in monotone_assertions:
        codes = [by_name[n].opcode for n in seq]
        if codes != sorted(codes) or len(set(codes)) != len(codes):
            _fail(f"{path}: ASSERT_MONOTONE_INCREASING({seq}) failed: {codes}")

    # Note: CallDirectLongIndex in BytecodeList.def omits OPERAND_FUNCTION_ID in some
    # upstream headers; mirror CallDirect's function-ID operand 3 when present.
    if "CallDirectLongIndex" in by_name and "CallDirectLongIndex" not in function_id_ops:
        function_id_ops["CallDirectLongIndex"] = [3]

    return VersionIsaSpec(
        version=version,
        opcodes=tuple(opcodes),
        jump_long_of=jump_long_of,
        ret_targets=ret_targets,
        string_id_ops={k: tuple(v) for k, v in string_id_ops.items()},
        function_id_ops={k: tuple(v) for k, v in function_id_ops.items()},
        bigint_id_ops={k: tuple(v) for k, v in bigint_id_ops.items()},
    )


def parse_builtins_def(path: pathlib.Path) -> List[BuiltinEntry]:
    entries: List[BuiltinEntry] = []
    for lineno, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        line = raw.split("//", 1)[0].strip()
        if not line or line.startswith("#") or line.startswith("/*") or line.startswith("*"):
            continue
        if (
            line.startswith("BUILTIN_OBJECT(")
            or line.startswith("NORMAL_OBJECT(")
            or line.startswith("MARK_FIRST_")
        ):
            continue
        m_pub = re.match(
            r"^(?:BUILTIN_METHOD|NORMAL_METHOD)\s*\(\s*([A-Za-z0-9_]+)\s*,\s*([A-Za-z0-9_]+)\s*\)$",
            line,
        )
        if m_pub:
            obj, fn = m_pub.group(1), m_pub.group(2)
            entries.append(
                BuiltinEntry(
                    variant=f"{_pascal_ident(obj)}{_pascal_ident(fn)}",
                    canonical_name=f"{obj}.{fn}",
                    kind="public",
                    obj_name=obj,
                    fn_name=fn,
                )
            )
            continue
        m_priv = re.match(r"^PRIVATE_BUILTIN\s*\(\s*([A-Za-z0-9_]+)\s*\)$", line)
        if m_priv:
            fn = m_priv.group(1)
            entries.append(
                BuiltinEntry(
                    variant=f"HermesBuiltin{_pascal_ident(fn)}",
                    canonical_name=f"HermesBuiltin.{fn}",
                    kind="private",
                    obj_name="HermesBuiltin",
                    fn_name=fn,
                )
            )
            continue
        m_js = re.match(r"^JS_BUILTIN\s*\(\s*([A-Za-z0-9_]+)\s*\)$", line)
        if m_js:
            fn = m_js.group(1)
            entries.append(
                BuiltinEntry(
                    variant=f"HermesBuiltin{_pascal_ident(fn)}",
                    canonical_name=f"HermesBuiltin.{fn}",
                    kind="js",
                    obj_name="HermesBuiltin",
                    fn_name=fn,
                )
            )
            continue
        _fail(f"{path}:{lineno}: unhandled Builtins.def directive: {line}")

    if len(entries) > 256:
        _fail(f"{path}: {len(entries)} builtins exceeds u8 ceiling")
    return entries


def parse_regex_opcodes_def(path: pathlib.Path) -> List[str]:
    ops: List[str] = []
    for raw in path.read_text(encoding="utf-8").splitlines():
        line = raw.split("//", 1)[0].strip()
        m = re.match(r"^REOP\s*\(\s*([A-Za-z0-9_]+)\s*\)$", line)
        if m:
            ops.append(m.group(1))
    if not ops:
        _fail(f"{path}: parsed zero REOP entries")
    return ops


def _collect_all_mnemonics_and_docs(
    versions: List[int],
    specs: Dict[int, VersionIsaSpec],
) -> Tuple[List[str], Dict[str, str], Dict[str, int]]:
    # Preserve `v96` (`0..192`) declaration order first when `96` is present so existing
    # Legacy HBC discriminants stay stable, then append newer versions (`v98`, `v99`, ...).
    seen: Set[str] = set()
    all_mnemonics: List[str] = []
    visit_order: List[int] = []
    if 96 in specs:
        visit_order.append(96)
    for ver in sorted(versions):
        if ver not in visit_order:
            visit_order.append(ver)
    for ver in visit_order:
        for op in specs[ver].opcodes:
            if op.name not in seen:
                seen.add(op.name)
                all_mnemonics.append(op.name)

    latest_doc_hash: Dict[str, str] = {}
    latest_doc_ver: Dict[str, int] = {}
    for ver in sorted(versions):
        for op in specs[ver].opcodes:
            latest_doc_hash[op.name] = op.doc_hash
            latest_doc_ver[op.name] = ver
    return all_mnemonics, latest_doc_hash, latest_doc_ver


def verify_hermes_overlay(
    overlay_path: pathlib.Path,
    all_mnemonics: List[str],
    latest_doc_hash: Dict[str, str],
    latest_doc_ver: Dict[str, int],
) -> None:
    if not overlay_path.is_file():
        return
    data = tomllib.loads(overlay_path.read_text(encoding="utf-8"))
    op_table = data.get("opcodes", {})
    want_set = set(all_mnemonics)
    got_set = set(op_table.keys())
    missing = sorted(want_set - got_set)
    extra = sorted(got_set - want_set)
    if missing or extra:
        _fail(
            f"{overlay_path}: overlay mnemonic mismatch against vendor/hermes "
            f"(missing={missing}, extra={extra})"
        )
    for mname, entry in sorted(op_table.items()):
        if not isinstance(entry.get("may_throw"), bool):
            _fail(f"{overlay_path}: [opcodes.{mname}] missing boolean `may_throw`")
        if not isinstance(entry.get("reads"), list) or not isinstance(entry.get("writes"), list):
            _fail(f"{overlay_path}: [opcodes.{mname}] missing `reads` or `writes` array")
        if "doc_sha256" in entry and mname in latest_doc_hash:
            want_doc = latest_doc_hash[mname]
            if entry["doc_sha256"] != want_doc:
                _fail(
                    f"{overlay_path}: [opcodes.{mname}] doc_sha256 drift "
                    f"(overlay={entry['doc_sha256']}, v{latest_doc_ver[mname]}={want_doc})"
                )


def _emit_opcodes_rs(versions: List[int], specs: Dict[int, VersionIsaSpec]) -> str:
    all_mnemonics, latest_doc_hash, _latest_doc_ver = _collect_all_mnemonics_and_docs(versions, specs)

    mnem_index = {name: i for i, name in enumerate(all_mnemonics)}

    # Collect unique operand-type tuples for static slices
    sig_map: Dict[Tuple[str, ...], str] = {}
    sig_consts: List[str] = []
    for ver in versions:
        for op in specs[ver].opcodes:
            if op.operands not in sig_map:
                cname = "SIG_" + ("EMPTY" if not op.operands else "_".join(t.upper() for t in op.operands))
                sig_map[op.operands] = cname
                elems = ", ".join(f"OperandType::{t}" for t in op.operands)
                sig_consts.append(f"const {cname}: &[OperandType] = &[{elems}];")

    # Merge jump pairs, ret_targets, string/func/bigint operand indices (verified consistent across versions)
    jump_long: Dict[str, str] = {}
    jump_short: Dict[str, str] = {}
    ret_targets: Set[str] = set()
    str_ops: Dict[str, Tuple[int, ...]] = {}
    fn_ops: Dict[str, Tuple[int, ...]] = {}
    bi_ops: Dict[str, Tuple[int, ...]] = {}
    latest_doc_hash: Dict[str, str] = {}

    for ver in versions:
        sp = specs[ver]
        for s_name, l_name in sp.jump_long_of.items():
            jump_long[s_name] = l_name
            jump_short[l_name] = s_name
        ret_targets.update(sp.ret_targets)
        str_ops.update(sp.string_id_ops)
        fn_ops.update(sp.function_id_ops)
        bi_ops.update(sp.bigint_id_ops)
        for op in sp.opcodes:
            latest_doc_hash[op.name] = op.doc_hash

    lines: List[str] = [
        "// @generated by scripts/vendor-gen.py from vendor/hermes/ — DO NOT EDIT.",
        "",
        "/// Supported Meta Hermes Legacy & V1 bytecode format versions (`ADR-25`, `#110`, `#111`).",
        "#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]",
        "#[repr(u32)]",
        "pub enum HbcVersion {",
    ]
    for ver in versions:
        lines.append(f"    /// Hermes Bytecode format version {ver}.")
        lines.append(f"    V{ver} = {ver},")
    lines.extend(
        [
            "}",
            "",
            "impl HbcVersion {",
            "    /// All supported HBC versions in ascending order.",
            "    pub const ALL: &'static [HbcVersion] = &[",
            "        " + ", ".join(f"HbcVersion::V{v}" for v in versions),
            "    ];",
            "",
            "    /// Resolve a raw `u32` header version into a supported [`HbcVersion`].",
            "    #[must_use]",
            "    #[inline]",
            "    pub const fn from_u32(raw: u32) -> Option<Self> {",
            "        match raw {",
        ]
    )
    for ver in versions:
        lines.append(f"            {ver} => Some(Self::V{ver}),")
    lines.extend(
        [
            "            _ => None,",
            "        }",
            "    }",
            "",
            "    /// Numeric bytecode format version.",
            "    #[must_use]",
            "    #[inline]",
            "    pub const fn as_u32(self) -> u32 {",
            "        self as u32",
            "    }",
            "",
            "    /// Dense `0..Self::ALL.len()` table index.",
            "    #[must_use]",
            "    #[inline]",
            "    pub const fn table_index(self) -> usize {",
            "        match self {",
        ]
    )
    for idx, ver in enumerate(versions):
        lines.append(f"            Self::V{ver} => {idx},")
    lines.extend(
        [
            "        }",
            "    }",
            "",
            "    /// Whether `BytecodeFileHeader` includes `bigIntCount` / `bigIntStorageSize` (`>= v89`).",
            "    #[must_use]",
            "    #[inline]",
            "    pub const fn has_bigint_table(self) -> bool {",
            "        (self as u32) >= 89",
            "    }",
            "",
            "    /// Whether this format belongs to the Hermes V1 generation (`>= v98`).",
            "    #[must_use]",
            "    #[inline]",
            "    pub const fn is_v1(self) -> bool {",
            "        (self as u32) >= 98",
            "    }",
            "",
            "    /// Whether `DebugInfoHeader` & `DebugOffsets` use the `v94`–`v96` scope-descriptor layout.",
            "    #[must_use]",
            "    #[inline]",
            "    pub const fn has_scope_desc_debug(self) -> bool {",
            "        let v = self as u32;",
            "        v >= 94 && v < 98",
            "    }",
            "",
            "    /// Whether `DebugInfo` uses the Hermes V1 (`v98+`) `envIdx`-tagged source-location layout.",
            "    #[must_use]",
            "    #[inline]",
            "    pub const fn has_v1_debug(self) -> bool {",
            "        (self as u32) >= 98",
            "    }",
            "}",
            "",
            "/// Raw wire operand encoding kind from `BytecodeList.def`.",
            "#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]",
            "#[repr(u8)]",
            "pub enum OperandType {",
        ]
    )
    for o_name, _w, o_doc in OPERAND_TYPES_ORDER:
        lines.append(f"    /// {o_doc}.")
        lines.append(f"    {o_name},")
    lines.extend(
        [
            "}",
            "",
            "impl OperandType {",
            "    /// Encoded byte width of this operand in the instruction stream.",
            "    #[must_use]",
            "    #[inline]",
            "    pub const fn byte_width(self) -> usize {",
            "        match self {",
        ]
    )
    for o_name, w, _o_doc in OPERAND_TYPES_ORDER:
        lines.append(f"            Self::{o_name} => {w},")
    lines.extend(
        [
            "        }",
            "    }",
            "",
            "    /// Whether this operand encodes a PC-relative jump displacement (`Addr8` or `Addr32`).",
            "    #[must_use]",
            "    #[inline]",
            "    pub const fn is_addr(self) -> bool {",
            "        matches!(self, Self::Addr8 | Self::Addr32)",
            "    }",
            "",
            "    /// Whether this operand encodes a virtual register (`Reg8` or `Reg32`).",
            "    #[must_use]",
            "    #[inline]",
            "    pub const fn is_reg(self) -> bool {",
            "        matches!(self, Self::Reg8 | Self::Reg32)",
            "    }",
            "}",
            "",
            "/// Union of all raw upstream Hermes bytecode mnemonics across `v84`–`v99`.",
            "#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]",
            "#[repr(u16)]",
            "pub enum RawMnemonic {",
        ]
    )
    for i, name in enumerate(all_mnemonics):
        lines.append(f"    /// Upstream `{name}` instruction.")
        lines.append(f"    {name} = {i},")
    lines.extend(
        [
            "}",
            "",
            *sig_consts,
            "",
        ]
    )

    # Emit decode tables: `DECODE_TABLE[ver_idx][byte] -> Option<RawMnemonic>`
    lines.append(f"static DECODE_TABLES: [[Option<RawMnemonic>; 256]; {len(versions)}] = [")
    for ver in versions:
        sp = specs[ver]
        row = ["None"] * 256
        for op in sp.opcodes:
            row[op.opcode] = f"Some(RawMnemonic::{op.name})"
        lines.append("    [" + ", ".join(row) + "],")
    lines.append("];")
    lines.append("")

    # Emit encode tables: `ENCODE_TABLE[ver_idx][mnem_idx] -> Option<(u8, &'static [OperandType])>`
    lines.append(
        f"static ENCODE_TABLES: [[Option<(u8, &'static [OperandType])>; {len(all_mnemonics)}]; {len(versions)}] = ["
    )
    for ver in versions:
        sp = specs[ver]
        row_enc = ["None"] * len(all_mnemonics)
        for op in sp.opcodes:
            mi = mnem_index[op.name]
            sc = sig_map[op.operands]
            row_enc[mi] = f"Some(({op.opcode}, {sc}))"
        lines.append("    [" + ", ".join(row_enc) + "],")
    lines.append("];")
    lines.append("")

    # Emit static mnemonic names & doc hashes
    lines.append(f"static MNEMONIC_NAMES: [&str; {len(all_mnemonics)}] = [")
    for name in all_mnemonics:
        lines.append(f'    "{name}",')
    lines.append("];")
    lines.append("")

    lines.append(f"static DOC_HASHES: [&str; {len(all_mnemonics)}] = [")
    for name in all_mnemonics:
        lines.append(f'    "{latest_doc_hash[name]}",')
    lines.append("];")
    lines.append("")

    lines.extend(
        [
            "impl RawMnemonic {",
            f"    /// Total count of distinct raw mnemonics across supported versions (`{len(all_mnemonics)}`).",
            f"    pub const COUNT: usize = {len(all_mnemonics)};",
            "",
            "    /// All raw mnemonics in canonical declaration order.",
            "    pub const ALL: &'static [RawMnemonic] = &[",
            "        " + ", ".join(f"RawMnemonic::{n}" for n in all_mnemonics),
            "    ];",
            "",
            "    /// Decode a single opcode byte in `version` in `O(1)`.",
            "    #[must_use]",
            "    #[inline]",
            "    pub const fn from_raw_opcode(version: HbcVersion, opcode: u8) -> Option<Self> {",
            "        DECODE_TABLES[version.table_index()][opcode as usize]",
            "    }",
            "",
            "    /// Encode this mnemonic to its raw `u8` opcode byte in `version`, if supported.",
            "    #[must_use]",
            "    #[inline]",
            "    pub const fn raw_opcode_in(self, version: HbcVersion) -> Option<u8> {",
            "        match ENCODE_TABLES[version.table_index()][self as usize] {",
            "            Some((b, _)) => Some(b),",
            "            None => None,",
            "        }",
            "    }",
            "",
            "    /// Wire operand types of this mnemonic in `version`, or `None` if absent in `version`.",
            "    #[must_use]",
            "    #[inline]",
            "    pub const fn operand_types(self, version: HbcVersion) -> Option<&'static [OperandType]> {",
            "        match ENCODE_TABLES[version.table_index()][self as usize] {",
            "            Some((_, sig)) => Some(sig),",
            "            None => None,",
            "        }",
            "    }",
            "",
            "    /// Total encoded byte length (`1` opcode byte + operand widths) in `version`.",
            "    #[must_use]",
            "    pub const fn encoded_len(self, version: HbcVersion) -> Option<usize> {",
            "        let Some(sig) = self.operand_types(version) else {",
            "            return None;",
            "        };",
            "        let mut total = 1usize;",
            "        let mut i = 0usize;",
            "        while i < sig.len() {",
            "            total += sig[i].byte_width();",
            "            i += 1;",
            "        }",
            "        Some(total)",
            "    }",
            "",
            "    /// Exact `hbcdump` mnemonic name.",
            "    #[must_use]",
            "    #[inline]",
            "    pub const fn name(self) -> &'static str {",
            "        MNEMONIC_NAMES[self as usize]",
            "    }",
            "",
            "    /// 16-hex SHA-256 digest of the upstream `BytecodeList.def` doc comment.",
            "    #[must_use]",
            "    #[inline]",
            "    pub const fn doc_sha256(self) -> &'static str {",
            "        DOC_HASHES[self as usize]",
            "    }",
            "",
            "    /// Whether this mnemonic is a `DEFINE_JUMP_*` relative branch.",
            "    #[must_use]",
            "    #[inline]",
            "    pub const fn is_jump(self) -> bool {",
            "        self.long_jump_variant().is_some() || self.short_jump_variant().is_some()",
            "    }",
            "",
            "    /// Matching `Addr32` `*Long` jump variant when `self` is an `Addr8` short jump.",
            "    #[must_use]",
            "    pub const fn long_jump_variant(self) -> Option<Self> {",
            "        match self {",
        ]
    )
    for s_name, l_name in sorted(jump_long.items()):
        lines.append(f"            Self::{s_name} => Some(Self::{l_name}),")
    lines.extend(
        [
            "            _ => None,",
            "        }",
            "    }",
            "",
            "    /// Matching `Addr8` short jump variant when `self` is an `Addr32` `*Long` jump.",
            "    #[must_use]",
            "    pub const fn short_jump_variant(self) -> Option<Self> {",
            "        match self {",
        ]
    )
    for l_name, s_name in sorted(jump_short.items()):
        lines.append(f"            Self::{l_name} => Some(Self::{s_name}),")
    lines.extend(
        [
            "            _ => None,",
            "        }",
            "    }",
            "",
            "    /// Whether marked `DEFINE_RET_TARGET` (JS call site eligible for return address).",
            "    #[must_use]",
            "    pub const fn is_ret_target(self) -> bool {",
            "        matches!(",
            "            self,",
            "            " + " | ".join(f"Self::{n}" for n in sorted(ret_targets)),
            "        )",
            "    }",
            "",
            "    /// 1-based operand positions carrying `StringID` indices (`OPERAND_STRING_ID`).",
            "    #[must_use]",
            "    pub const fn string_id_operands(self) -> &'static [u8] {",
            "        match self {",
        ]
    )
    for m_name, idxs in sorted(str_ops.items()):
        arr = ", ".join(str(x) for x in idxs)
        lines.append(f"            Self::{m_name} => &[{arr}],")
    lines.extend(
        [
            "            _ => &[],",
            "        }",
            "    }",
            "",
            "    /// 1-based operand positions carrying `FunctionID` indices (`OPERAND_FUNCTION_ID`).",
            "    #[must_use]",
            "    pub const fn function_id_operands(self) -> &'static [u8] {",
            "        match self {",
        ]
    )
    for m_name, idxs in sorted(fn_ops.items()):
        arr = ", ".join(str(x) for x in idxs)
        lines.append(f"            Self::{m_name} => &[{arr}],")
    lines.extend(
        [
            "            _ => &[],",
            "        }",
            "    }",
            "",
            "    /// 1-based operand positions carrying `BigIntID` indices (`OPERAND_BIGINT_ID`).",
            "    #[must_use]",
            "    pub const fn bigint_id_operands(self) -> &'static [u8] {",
            "        match self {",
        ]
    )
    for m_name, idxs in sorted(bi_ops.items()):
        arr = ", ".join(str(x) for x in idxs)
        lines.append(f"            Self::{m_name} => &[{arr}],")
    lines.extend(
        [
            "            _ => &[],",
            "        }",
            "    }",
            "}",
            "",
        ]
    )
    return "\n".join(lines)


def _emit_builtins_rs(versions: List[int], builtins_by_ver: Dict[int, List[BuiltinEntry]]) -> str:
    # Collect union of builtins in deterministic order across v84..v96
    seen: Dict[str, BuiltinEntry] = {}
    ordered: List[BuiltinEntry] = []
    for ver in versions:
        for b in builtins_by_ver[ver]:
            if b.canonical_name not in seen:
                seen[b.canonical_name] = b
                ordered.append(b)

    canon_to_idx = {b.canonical_name: i for i, b in enumerate(ordered)}

    lines: List[str] = [
        "// @generated by scripts/vendor-gen.py from vendor/hermes/*/Builtins.def — DO NOT EDIT.",
        "",
        "use super::HbcVersion;",
        "",
        "/// Classification of a Hermes builtin method (`Builtins.def`).",
        "#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]",
        "pub enum HbcBuiltinKind {",
        "    /// Public JSLib method (`BUILTIN_METHOD(Object, name)` under `-fstatic-builtins`).",
        "    PublicMethod {",
        "        /// Receiver global object name (e.g. `\"Math\"`, `\"Object\"`, `\"JSON\"`).",
        "        object: &'static str,",
        "        /// Method property name (e.g. `\"pow\"`, `\"keys\"`, `\"stringify\"`).",
        "        method: &'static str,",
        "    },",
        "    /// Compiler-internal native helper (`PRIVATE_BUILTIN(name)`, invoked via `CallBuiltin`).",
        "    PrivateNative(&'static str),",
        "    /// Compiler-internal JS bytecode helper (`JS_BUILTIN(name)`, loaded via `GetBuiltinClosure`).",
        "    PrivateJs(&'static str),",
        "}",
        "",
        "/// Version-independent Hermes builtin identifier resolved from `(HbcVersion, u8)`.",
        "#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]",
        "#[repr(u8)]",
        "pub enum HbcBuiltin {",
    ]
    for idx, b in enumerate(ordered):
        lines.append(f"    /// `{b.canonical_name}`.")
        lines.append(f"    {b.variant} = {idx},")
    lines.extend(
        [
            "}",
            "",
            f"static FROM_INDEX: [[Option<HbcBuiltin>; 256]; {len(versions)}] = [",
        ]
    )
    for ver in versions:
        row = ["None"] * 256
        for raw_idx, b in enumerate(builtins_by_ver[ver]):
            row[raw_idx] = f"Some(HbcBuiltin::{b.variant})"
        lines.append("    [" + ", ".join(row) + "],")
    lines.append("];")
    lines.append("")

    lines.append(f"static TO_INDEX: [[Option<u8>; {len(ordered)}]; {len(versions)}] = [")
    for ver in versions:
        row_to = ["None"] * len(ordered)
        for raw_idx, b in enumerate(builtins_by_ver[ver]):
            row_to[canon_to_idx[b.canonical_name]] = f"Some({raw_idx})"
        lines.append("    [" + ", ".join(row_to) + "],")
    lines.append("];")
    lines.append("")

    lines.extend(
        [
            "impl HbcBuiltin {",
            "    /// All known Hermes builtins across `v84`–`v96`.",
            "    pub const ALL: &'static [HbcBuiltin] = &[",
            "        " + ", ".join(f"HbcBuiltin::{b.variant}" for b in ordered),
            "    ];",
            "",
            "    /// Resolve a raw `u8` builtin index for `version` in `O(1)`.",
            "    #[must_use]",
            "    #[inline]",
            "    pub const fn from_index(version: HbcVersion, index: u8) -> Option<Self> {",
            "        FROM_INDEX[version.table_index()][index as usize]",
            "    }",
            "",
            "    /// Encode this builtin into its raw `u8` index in `version`, if present.",
            "    #[must_use]",
            "    #[inline]",
            "    pub const fn to_index(self, version: HbcVersion) -> Option<u8> {",
            "        TO_INDEX[version.table_index()][self as usize]",
            "    }",
            "",
            "    /// Canonical dotted name (e.g. `\"Math.sin\"`, `\"HermesBuiltin.requireFast\"`).",
            "    #[must_use]",
            "    pub const fn canonical_name(self) -> &'static str {",
            "        match self {",
        ]
    )
    for b in ordered:
        lines.append(f'            Self::{b.variant} => "{b.canonical_name}",')
    lines.extend(
        [
            "        }",
            "    }",
            "",
            "    /// Builtin category and decomposed `(object, method)` names.",
            "    #[must_use]",
            "    pub const fn kind(self) -> HbcBuiltinKind {",
            "        match self {",
        ]
    )
    for b in ordered:
        if b.kind == "public":
            lines.append(
                f'            Self::{b.variant} => HbcBuiltinKind::PublicMethod {{ object: "{b.obj_name}", method: "{b.fn_name}" }},'
            )
        elif b.kind == "private":
            lines.append(f'            Self::{b.variant} => HbcBuiltinKind::PrivateNative("{b.fn_name}"),')
        else:
            lines.append(f'            Self::{b.variant} => HbcBuiltinKind::PrivateJs("{b.fn_name}"),')
    lines.extend(
        [
            "        }",
            "    }",
            "}",
            "",
        ]
    )
    return "\n".join(lines)


def _emit_regex_rs(regex_ops: List[str]) -> str:
    lines = [
        "// @generated by scripts/vendor-gen.py from vendor/hermes/*/RegexOpcodes.def — DO NOT EDIT.",
        "",
        "/// Hermes compiled `RegExp` bytecode opcode (`RegexOpcodes.def`).",
        "#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]",
        "#[repr(u8)]",
        "pub enum HbcRegexOpcode {",
    ]
    for idx, op in enumerate(regex_ops):
        lines.append(f"    /// Regex opcode `{op}`.")
        lines.append(f"    {op} = {idx},")
    lines.extend(
        [
            "}",
            "",
            "impl HbcRegexOpcode {",
            "    /// Decode a raw regex opcode byte.",
            "    #[must_use]",
            "    pub const fn from_u8(byte: u8) -> Option<Self> {",
            "        match byte {",
        ]
    )
    for idx, op in enumerate(regex_ops):
        lines.append(f"            {idx} => Some(Self::{op}),")
    lines.extend(
        [
            "            _ => None,",
            "        }",
            "    }",
            "",
            "    /// Exact `hbcdump` regex opcode mnemonic.",
            "    #[must_use]",
            "    pub const fn name(self) -> &'static str {",
            "        match self {",
        ]
    )
    for op in regex_ops:
        lines.append(f'            Self::{op} => "{op}",')
    lines.extend(
        [
            "        }",
            "    }",
            "}",
            "",
        ]
    )
    return "\n".join(lines)


def _emit_mod_rs() -> str:
    return "\n".join(
        [
            "// @generated by scripts/vendor-gen.py — DO NOT EDIT.",
            "",
            "//! Pre-generated multi-version Hermes ISA, Builtin, and RegExp tables.",
            "",
            "mod builtins;",
            "mod opcodes;",
            "mod regex;",
            "",
            "pub use builtins::{HbcBuiltin, HbcBuiltinKind};",
            "pub use opcodes::{HbcVersion, OperandType, RawMnemonic};",
            "pub use regex::HbcRegexOpcode;",
            "",
        ]
    )


def generate_hermes_isa(
    hermes_dir: pathlib.Path,
    out_dir: pathlib.Path,
    overlay_path: Optional[pathlib.Path] = None,
) -> None:
    data = load_hermes_upstream_toml(hermes_dir)
    versions: List[int] = [int(v) for v in data["versions"]]

    specs: Dict[int, VersionIsaSpec] = {}
    builtins_by_ver: Dict[int, List[BuiltinEntry]] = {}
    regex_ref: Optional[List[str]] = None

    for ver in versions:
        vdir = hermes_dir / f"v{ver}"
        specs[ver] = parse_bytecode_list_def(vdir / "BytecodeList.def", ver)
        builtins_by_ver[ver] = parse_builtins_def(vdir / "Builtins.def")
        rops = parse_regex_opcodes_def(vdir / "RegexOpcodes.def")
        if regex_ref is None:
            regex_ref = rops
        elif rops != regex_ref:
            _fail(f"RegexOpcodes.def differed in v{ver} (expected {regex_ref}, got {rops})")

    assert regex_ref is not None
    all_mnemonics, latest_doc_hash, latest_doc_ver = _collect_all_mnemonics_and_docs(versions, specs)
    if overlay_path is not None:
        verify_hermes_overlay(overlay_path, all_mnemonics, latest_doc_hash, latest_doc_ver)

    out_dir.mkdir(parents=True, exist_ok=True)
    files = {
        "mod.rs": _emit_mod_rs(),
        "opcodes.rs": _emit_opcodes_rs(versions, specs),
        "builtins.rs": _emit_builtins_rs(versions, builtins_by_ver),
        "regex.rs": _emit_regex_rs(regex_ref),
    }
    written_paths: List[pathlib.Path] = []
    for fname, content in files.items():
        dst = out_dir / fname
        dst.write_text(content, encoding="utf-8")
        written_paths.append(dst)

    subprocess.run(
        ["rustfmt", "--edition", "2024", *(str(p) for p in written_paths)],
        check=True,
    )
