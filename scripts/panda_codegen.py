#!/usr/bin/env python3
"""Pure-Python zero-recursion port of Panda YAML/ERB codegen templates."""

from __future__ import annotations

import hashlib
import pathlib
import re
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Tuple


# SHA-256 drift locks for upstream Ruby `.rb`/`.erb` generators ported into
# this module (#108, M2). If an upstream release tag alters any of these
# generator scripts or templates, `verify_ported_template_hashes` fails loudly
# during `vendor-gen.py sync` / `codegen` / `verify` so `panda_codegen.py` is
# updated in lockstep rather than silently emitting stale C++/Rust code.
PORTED_UPSTREAM_TEMPLATE_SHA256: Dict[str, str] = {
    "isa/isapi.rb": "d45122d4ab8697812f21eac101ac10f04b314560ec0723bfb44f676206f729ce",
    "libpandafile/pandafile_isapi.rb": "50ae41167624c3fce6f6817d89a356bed01482f949f09da436585afa4bc77925",
    "libpandafile/templates/bytecode_emitter_def_gen.h.erb": "e88b2957e93eb9234b6c24d54d975adf4876636c9ba8237a851fbf4c6ecce681",
    "libpandafile/templates/bytecode_emitter_gen.h.erb": "a879657f3016d6842c1a4c059d3961af2f5564a5183d06119ecfd5efb6fbb1ae",
    "libpandafile/templates/bytecode_instruction-inl_gen.h.erb": "13b9d41d21d3f2471e4308632a63fe1d55acae69b278aa79ef4d6de646ea2dfb",
    "libpandafile/templates/bytecode_instruction_enum_gen.h.erb": "aaa52414a03e68974621001f4628f39caf306ceb1ba1b62a982869a68ec6723f",
    "libpandafile/templates/file_format_version.h.erb": "d88cb497121c7dc31b92254ae422fe8426eb93e046cd34cd14a05d81ed8f8c3e",
    "libpandafile/templates/source_lang_enum.h.erb": "5807c2c9b7eba53aa0756fde35ac85b1e44e476d3f9f27e6a5fa515c3503ef9e",
    "libpandafile/templates/type.h.erb": "9a6db6be642f212ab66b69808ffebb0fae8d28ab14dff6aa7ed95097144b73f4",
    "libpandafile/types.rb": "83110ae1647b6511410f06e0fe78c030b650c09100c0644be4291c8fc30d22ef",
    "templates/common.rb": "db148822ef4e30b2f832a77f6c1941f86500fe3f99dab7e6da4a05cd0d7f3794",
    "templates/plugin_options.rb": "e7514f5e5253bceff675310875ae2fb78fafce224793e737cb63d0b0a33217de",
}


def verify_ported_template_hashes(snapshot_dir: pathlib.Path) -> None:
    """Fail loudly if an upstream sync alters any `.rb`/`.erb` template ported here."""
    drifted: List[str] = []
    for rel, expected in sorted(PORTED_UPSTREAM_TEMPLATE_SHA256.items()):
        fpath = snapshot_dir / rel
        if not fpath.is_file():
            drifted.append(f"  - missing upstream template: {rel}")
            continue
        got = hashlib.sha256(fpath.read_bytes()).hexdigest()
        if got != expected:
            drifted.append(f"  - upstream template changed: {rel} (expected {expected[:12]}..., got {got[:12]}...)")
    if drifted:
        fail_gen(
            "upstream `.rb`/`.erb` generator templates drifted from `scripts/panda_codegen.py` port;\n"
            "audit the upstream diff and update `panda_codegen.py` + `PORTED_UPSTREAM_TEMPLATE_SHA256`:\n"
            + "\n".join(drifted)
        )


def fail_gen(msg: str) -> "NoReturn":  # type: ignore[name-defined]
    raise RuntimeError(msg)


# ---------------------------------------------------------------------------
# Zero-recursion YAML subset parser (for isa.yaml and types.yaml)
# ---------------------------------------------------------------------------

YAML_KEY_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*\s*:(?:\s|$)")


def strip_yaml_comment(line: str) -> str:
    in_sq = False
    in_dq = False
    for i, ch in enumerate(line):
        if ch == "'" and not in_dq:
            in_sq = not in_sq
        elif ch == '"' and not in_sq:
            in_dq = not in_dq
        elif ch == "#" and not in_sq and not in_dq:
            if i == 0 or line[i - 1].isspace():
                return line[:i].rstrip()
    return line.rstrip()


def parse_yaml_scalar(s: str) -> Any:
    t = s.strip()
    if not t or t in ("null", "~"):
        return None
    if t == "true":
        return True
    if t == "false":
        return False
    if (t.startswith('"') and t.endswith('"')) or (
        t.startswith("'") and t.endswith("'")
    ):
        return t[1:-1]
    if re.fullmatch(r"-?0x[0-9a-fA-F]+", t):
        return int(t, 16)
    if re.fullmatch(r"-?\d+", t):
        return int(t, 10)
    return t


def parse_yaml_flow_seq(text: str) -> Any:
    root: Any = None
    stack: List[List[Any]] = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch.isspace() or ch == ",":
            i += 1
        elif ch == "[":
            arr: List[Any] = []
            if stack:
                stack[-1].append(arr)
            else:
                root = arr
            stack.append(arr)
            i += 1
        elif ch == "]":
            if not stack:
                fail_gen(f"unbalanced ']' in flow sequence: {text!r}")
            stack.pop()
            i += 1
        else:
            j = i
            in_q: Optional[str] = None
            while j < n:
                c = text[j]
                if in_q is not None:
                    if c == in_q:
                        in_q = None
                elif c in ("'", '"'):
                    in_q = c
                elif c in (",", "]"):
                    break
                j += 1
            if not stack:
                fail_gen(f"scalar outside '[' in flow sequence: {text!r}")
            stack[-1].append(parse_yaml_scalar(text[i:j]))
            i = j
    if stack:
        fail_gen(f"unclosed '[' in flow sequence: {text!r}")
    return root


def consume_yaml_plain_continuation(
    raw_lines: Sequence[str], idx: int, min_indent: int, first_val: str
) -> Tuple[Any, int]:
    parts = [first_val]
    total = len(raw_lines)
    while idx < total:
        nxt = strip_yaml_comment(raw_lines[idx])
        if not nxt.strip():
            break
        ind2 = len(nxt) - len(nxt.lstrip(" "))
        s2 = nxt.lstrip(" ")
        if ind2 <= min_indent or s2.startswith("- ") or YAML_KEY_RE.match(s2):
            break
        parts.append(s2.strip())
        idx += 1
    if len(parts) == 1:
        return parse_yaml_scalar(first_val), idx
    return " ".join(parts), idx


def parse_simple_yaml(path: pathlib.Path) -> Dict[str, Any]:
    raw_lines = path.read_text(encoding="utf-8").splitlines()
    root: Dict[str, Any] = {}
    stack: List[Tuple[int, Any, Optional[str]]] = [(-1, root, None)]
    idx = 0
    total = len(raw_lines)

    while idx < total:
        raw = raw_lines[idx]
        cleaned = strip_yaml_comment(raw)
        if not cleaned.strip() or cleaned.strip() == "---":
            idx += 1
            continue
        indent = len(cleaned) - len(cleaned.lstrip(" "))
        content = cleaned.lstrip(" ")

        while len(stack) > 1:
            top_indent, top_obj, top_key = stack[-1]
            if top_key is not None:
                if indent <= top_indent:
                    top_obj[top_key] = None
                    stack.pop()
                else:
                    break
            else:
                if indent < top_indent or (
                    indent == top_indent
                    and isinstance(top_obj, dict)
                    and content.startswith("- ")
                ):
                    stack.pop()
                elif (
                    indent == top_indent
                    and isinstance(top_obj, list)
                    and not content.startswith("- ")
                ):
                    stack.pop()
                else:
                    break

        top_indent, top_obj, top_key = stack[-1]
        if top_key is not None:
            new_c: Any = [] if content.startswith("- ") else {}
            top_obj[top_key] = new_c
            stack[-1] = (top_indent, top_obj, None)
            stack.append((indent, new_c, None))
            top_indent, top_obj, top_key = stack[-1]

        if content.startswith("- "):
            if not isinstance(top_obj, list):
                fail_gen(f"{path}:{idx + 1}: unexpected list item at indent {indent}")
            item_str = content[2:].strip()
            item_indent = indent + 2
            if YAML_KEY_RE.match(item_str):
                k, v = item_str.split(":", 1)
                k = k.strip()
                v = v.strip()
                d: Dict[str, Any] = {}
                top_obj.append(d)
                if v in ("|", ">"):
                    idx += 1
                    blk: List[str] = []
                    while idx < total:
                        r2 = raw_lines[idx]
                        if not r2.strip():
                            blk.append("")
                            idx += 1
                            continue
                        ind2 = len(r2) - len(r2.lstrip(" "))
                        if ind2 <= item_indent:
                            break
                        blk.append(r2.strip())
                        idx += 1
                    d[k] = "\n".join(blk)
                    stack.append((item_indent, d, None))
                    continue
                if v == "":
                    idx += 1
                    stack.append((item_indent, d, k))
                elif v.startswith("["):
                    buf = v
                    while buf.count("[") > buf.count("]"):
                        idx += 1
                        if idx >= total:
                            fail_gen(f"{path}: unclosed '[' in {k}")
                        buf += " " + strip_yaml_comment(raw_lines[idx]).strip()
                    d[k] = parse_yaml_flow_seq(buf)
                    idx += 1
                    stack.append((item_indent, d, None))
                else:
                    val, idx = consume_yaml_plain_continuation(
                        raw_lines, idx + 1, item_indent, v
                    )
                    d[k] = val
                    stack.append((item_indent, d, None))
            else:
                top_obj.append(parse_yaml_scalar(item_str))
                idx += 1
        else:
            if not isinstance(top_obj, dict) or ":" not in content:
                fail_gen(f"{path}:{idx + 1}: malformed mapping line: {raw!r}")
            k, v = content.split(":", 1)
            k = k.strip()
            v = v.strip()
            if v in ("|", ">"):
                idx += 1
                blk = []
                while idx < total:
                    r2 = raw_lines[idx]
                    if not r2.strip():
                        blk.append("")
                        idx += 1
                        continue
                    ind2 = len(r2) - len(r2.lstrip(" "))
                    if ind2 <= indent:
                        break
                    blk.append(r2.strip())
                    idx += 1
                top_obj[k] = "\n".join(blk)
                continue
            if v == "":
                stack[-1] = (top_indent, top_obj, k)
                idx += 1
            elif v.startswith("["):
                buf = v
                while buf.count("[") > buf.count("]"):
                    idx += 1
                    if idx >= total:
                        fail_gen(f"{path}: unclosed '[' in {k}")
                    buf += " " + strip_yaml_comment(raw_lines[idx]).strip()
                top_obj[k] = parse_yaml_flow_seq(buf)
                idx += 1
            else:
                val, idx = consume_yaml_plain_continuation(
                    raw_lines, idx + 1, indent, v
                )
                top_obj[k] = val

    while len(stack) > 1:
        _, top_obj, top_key = stack.pop()
        if top_key is not None:
            top_obj[top_key] = None
    return root


# ---------------------------------------------------------------------------
# Panda ISA data model (mirrors vendor/arkcompiler_runtime_core/isa/isapi.rb)
# ---------------------------------------------------------------------------

VALID_OP_NAMES = {
    "v",
    "acc",
    "imm",
    "method_id",
    "type_id",
    "field_id",
    "string_id",
    "literalarray_id",
}
VALID_OP_TYPES = {
    "none",
    "u1",
    "u2",
    "i8",
    "u8",
    "i16",
    "u16",
    "i32",
    "u32",
    "b32",
    "f32",
    "i64",
    "u64",
    "b64",
    "f64",
    "ref",
    "top",
    "any",
}


@dataclass(frozen=True)
class FormatOpEncoding:
    name: str
    width: int
    offset: int


class IsaFormat:
    def __init__(self, name: str) -> None:
        self.name = name
        s = name.replace("op_", "", 1)
        s = re.sub(r"id[0-9]?", "id", s)
        s = re.sub(r"imm[0-9]?", "imm", s)
        s = re.sub(r"v[0-9]?", "v", s)
        self.pretty = re.sub(r"_([0-9]+)", r"\1", s)
        self.prefixed = name.startswith("pref_")

        digits_part = re.sub(r"[a-z]", "", self.pretty)
        bits = sum(int(p) for p in digits_part.split("_") if p)
        if bits % 8 != 0:
            fail_gen(f"Incorrect format name {name}")
        opcode_bytes = 2 if self.prefixed else 1
        self.size = bits // 8 + opcode_bytes

        self.encoding: Dict[str, FormatOpEncoding] = {}
        if not name.endswith("_none"):
            offset = 16 if self.prefixed else 8
            body = name
            if body.startswith("pref_"):
                body = body[len("pref_") :]
            if body.startswith("op_"):
                body = body[len("op_") :]
            parts = body.split("_")
            for idx in range(0, len(parts), 2):
                oname = parts[idx]
                owidth = int(parts[idx + 1])
                self.encoding[oname] = FormatOpEncoding(oname, owidth, offset)
                offset += owidth


class IsaOperand:
    def __init__(
        self, name: str, srcdst: str, op_type: str, width: int = 0, offset: int = 0
    ) -> None:
        clean_name = re.sub(r"[0-9]", "", name)
        if clean_name not in VALID_OP_NAMES:
            fail_gen(f"Incorrect operand {name}")
        base_type = op_type.replace("[]", "", 1)
        if base_type not in VALID_OP_TYPES:
            fail_gen(f"Incorrect type {op_type}")
        self.name = clean_name
        self.srcdst = srcdst or "in"
        self.type = op_type
        self.width = width
        self.offset = offset

    @property
    def is_reg(self) -> bool:
        return self.name == "v"

    @property
    def is_acc(self) -> bool:
        return self.name == "acc"

    @property
    def is_imm(self) -> bool:
        return self.name == "imm"

    @property
    def is_float_imm(self) -> bool:
        return self.type in ("f32", "f64")

    @property
    def is_signed_imm(self) -> bool:
        return self.type in ("i8", "i16", "i32", "i64")

    @property
    def is_unsigned_imm(self) -> bool:
        return self.type in ("u1", "u2", "u8", "u16", "u32", "u64")

    @property
    def is_id(self) -> bool:
        return self.name in (
            "method_id",
            "type_id",
            "field_id",
            "string_id",
            "literalarray_id",
        )

    @property
    def is_dst(self) -> bool:
        return self.srcdst in ("inout", "out")

    @property
    def is_src(self) -> bool:
        return self.srcdst in ("inout", "in")


def parse_acc_sig(sig: str) -> List[IsaOperand]:
    res: List[IsaOperand] = []
    if "->" in sig:
        m = re.search(r"inout:(\w+)->(\w+)", sig)
        if not m:
            fail_gen(f"Unexpected accumulator signature: {sig}")
        res.append(IsaOperand("acc", "out", m.group(2)))
        res.append(IsaOperand("acc", "in", m.group(1)))
    elif ":" in sig:
        m = re.search(r"(\w+):(\w+)", sig)
        if not m:
            fail_gen(f"Unexpected accumulator signature: {sig}")
        srcdst, ty = m.group(1), m.group(2)
        if srcdst == "inout":
            res.append(IsaOperand("acc", "out", ty))
            res.append(IsaOperand("acc", "in", ty))
        else:
            res.append(IsaOperand("acc", srcdst, ty))
    elif sig != "none":
        fail_gen(f"Unexpected accumulator signature: {sig}")
    return res


def parse_op_sig(sig: str) -> Tuple[str, str, str]:
    parts = sig.split(":")
    if len(parts) == 1:
        return parts[0], "in", "none"
    if len(parts) == 2:
        return parts[0], "in", parts[1]
    if len(parts) == 3:
        return parts[0], parts[1], parts[2]
    fail_gen(f"Unexpected operand signature: {sig}")


@dataclass(frozen=True)
class IsaPrefix:
    name: str
    description: str
    opcode_idx: int
    is_public: bool


class IsaInstruction:
    def __init__(
        self,
        raw: Dict[str, Any],
        opcode_idx_byte: int,
        is_public: bool,
        fmt: IsaFormat,
        prefix: Optional[IsaPrefix],
    ) -> None:
        self.raw = raw
        self.sig: str = raw["sig"]
        self.acc: str = raw.get("acc", "none")
        self.format = fmt
        self.prefix = prefix
        self.is_public = is_public
        if prefix is not None:
            self.opcode_idx = (opcode_idx_byte << 8) | prefix.opcode_idx
        else:
            self.opcode_idx = opcode_idx_byte

        self.mnemonic = self.sig.split(" ")[0]
        self.stripped_mnemonic = self.mnemonic.split(".")[0]
        mn = self.mnemonic.replace(".", "_")
        self.opcode = mn if fmt.pretty == "none" else f"{mn}_{fmt.pretty}"
        self.emitter_name = mnemonic_to_camel(self.mnemonic)
        self.exceptions: List[str] = list(raw.get("exceptions", []))

        # Explicit operands
        self.operands: List[IsaOperand] = []
        if " " in self.sig:
            _, ops_part = self.sig.split(" ", 1)
            raw_ops = ops_part.split(", ")
            id_total = sum(
                1 for rop in raw_ops if parse_op_sig(rop)[0].endswith("id")
            )
            id_seq = 1
            for rop in raw_ops:
                oname, srcdst, otype = parse_op_sig(rop)
                key = oname
                if oname.endswith("id"):
                    key = "id"
                    if id_total > 1:
                        key += str(id_seq)
                        id_seq += 1
                enc = fmt.encoding[key]
                self.operands.append(
                    IsaOperand(oname, srcdst, otype, enc.width, enc.offset)
                )

        # Acc + operands
        acc_ops = parse_acc_sig(self.acc)
        for op in self.operands:
            if op.is_dst and op.is_src:
                acc_ops.append(
                    IsaOperand(op.name, "out", op.type, op.width, op.offset)
                )
                acc_ops.append(
                    IsaOperand(op.name, "in", op.type, op.width, op.offset)
                )
            else:
                acc_ops.append(op)
        self.acc_and_operands = acc_ops

        acc_read = any(o.is_acc and o.is_src for o in acc_ops)
        acc_write = any(o.is_acc and o.is_dst for o in acc_ops)
        acc_none = not any(o.is_acc for o in acc_ops)

        base_props = list(raw.get("properties") or [])
        add_props: List[str] = []
        if acc_write:
            add_props.append("acc_write")
        if acc_read:
            add_props.append("acc_read")
        if acc_none:
            add_props.append("acc_none")
        self.properties = base_props + add_props

        real_filter = [
            p
            for p in self.properties
            if p not in ("acc_write", "acc_read", "acc_none")
        ]
        if acc_write:
            real_filter.append("acc_write")
        if acc_read:
            real_filter.append("acc_read")
        if acc_none:
            real_filter.append("acc_none")
        self.real_properties = real_filter

    @property
    def is_jump(self) -> bool:
        return "jump" in self.properties

    @property
    def is_conditional(self) -> bool:
        return "conditional" in self.properties

    @property
    def is_range_0(self) -> bool:
        return "range_0" in self.properties

    @property
    def is_range_1(self) -> bool:
        return "range_1" in self.properties

    @property
    def is_range_instruction(self) -> bool:
        return self.is_range_0 or self.is_range_1

    @property
    def is_return_instruction(self) -> bool:
        return "return" in self.properties

    @property
    def is_unconditional_throw_instruction(self) -> bool:
        return (
            self.raw.get("prefix") == "throw"
            and "conditional_throw" not in self.properties
        )


def mnemonic_to_camel(mnemonic: str) -> str:
    return "".join(
        "Wide" if p == "64" else p.capitalize() for p in mnemonic.split(".")
    )


class PandaIsaModel:
    def __init__(self, data: Dict[str, Any]) -> None:
        self.data = data
        self.version: str = str(data["version"])
        self.min_version: str = str(data["min_version"])
        self.api_version_map: List[Tuple[int, str]] = [
            (int(pair[0]), str(pair[1])) for pair in data["api_version_map"]
        ]
        self.incompatible_version: List[str] = [
            str(v) for v in data["incompatible_version"]
        ]
        self.properties: List[Dict[str, str]] = list(data["properties"]) + [
            {
                "tag": "acc_none",
                "description": "Doesn't use accumulator register.",
            },
            {
                "tag": "acc_read",
                "description": "Use accumulator as a first source operand.",
            },
            {
                "tag": "acc_write",
                "description": "Use accumulator as a destination operand.",
            },
        ]
        self.exceptions: List[Dict[str, str]] = list(data["exceptions"])

        # Prefixes (public first, then unassigned from max downward, sorted by opcode_idx)
        occupied_pref: set[int] = set()
        prefs_pub: List[IsaPrefix] = []
        prefs_priv: List[IsaPrefix] = []
        for rp in data.get("prefixes", []):
            if rp.get("opcode_idx") is not None:
                op = int(rp["opcode_idx"])
                occupied_pref.add(op)
                prefs_pub.append(
                    IsaPrefix(rp["name"], rp.get("description", ""), op, True)
                )
        for rp in data.get("prefixes", []):
            if rp.get("opcode_idx") is None:
                op = max(set(range(256)) - occupied_pref)
                occupied_pref.add(op)
                prefs_priv.append(
                    IsaPrefix(rp["name"], rp.get("description", ""), op, False)
                )
        self.prefixes: List[IsaPrefix] = sorted(
            prefs_pub + prefs_priv, key=lambda p: p.opcode_idx
        )
        self.prefixes_hash: Dict[str, IsaPrefix] = {
            p.name: p for p in self.prefixes
        }

        # Expand group instructions per format
        expanded: List[Dict[str, Any]] = []
        self.format_hash: Dict[str, IsaFormat] = {}
        for g in data.get("groups", []):
            g_base = {k: v for k, v in g.items() if k != "instructions"}
            for ins in g.get("instructions", []):
                merged = dict(g_base)
                for k, v in ins.items():
                    if (
                        k in merged
                        and isinstance(merged[k], list)
                        and isinstance(v, list)
                    ):
                        # Ruby Array#| preserves order while deduplicating
                        seen_u: List[Any] = list(merged[k])
                        for elem in v:
                            if elem not in seen_u:
                                seen_u.append(elem)
                        merged[k] = seen_u
                    else:
                        merged[k] = v
                fmts = merged["format"]
                opc_list = merged.get("opcode_idx")
                if opc_list is not None and len(opc_list) != len(fmts):
                    fail_gen("format and opcode_idx arrays should have equal size")
                for f_idx, fname in enumerate(fmts):
                    if fname not in self.format_hash:
                        self.format_hash[fname] = IsaFormat(fname)
                    entry = dict(merged)
                    entry["format"] = fname
                    entry["opcode_idx"] = (
                        opc_list[f_idx] if opc_list is not None else None
                    )
                    expanded.append(entry)

        occupied_by_pref: Dict[str, set[int]] = {}
        ins_pub: List[IsaInstruction] = []
        ins_priv: List[IsaInstruction] = []
        for raw_i in expanded:
            if raw_i["opcode_idx"] is not None:
                pkey = raw_i.get("prefix") or "non_prefixed"
                op_b = int(raw_i["opcode_idx"])
                occupied_by_pref.setdefault(pkey, set()).add(op_b)
                pref_obj = (
                    self.prefixes_hash[raw_i["prefix"]]
                    if raw_i.get("prefix")
                    else None
                )
                ins_pub.append(
                    IsaInstruction(
                        raw_i,
                        op_b,
                        True,
                        self.format_hash[raw_i["format"]],
                        pref_obj,
                    )
                )
        for raw_i in expanded:
            if raw_i["opcode_idx"] is None:
                pkey = raw_i.get("prefix") or "non_prefixed"
                occ = occupied_by_pref.setdefault(pkey, set())
                op_b = min(set(range(256)) - occ)
                occ.add(op_b)
                pref_obj = (
                    self.prefixes_hash[raw_i["prefix"]]
                    if raw_i.get("prefix")
                    else None
                )
                ins_priv.append(
                    IsaInstruction(
                        raw_i,
                        op_b,
                        False,
                        self.format_hash[raw_i["format"]],
                        pref_obj,
                    )
                )
        self.instructions: List[IsaInstruction] = sorted(
            ins_pub + ins_priv, key=lambda x: x.opcode_idx
        )

        # Unique formats sorted by pretty
        seen_pretty: Dict[str, IsaFormat] = {}
        for f in self.format_hash.values():
            if f.pretty not in seen_pretty:
                seen_pretty[f.pretty] = f
        self.formats: List[IsaFormat] = sorted(
            seen_pretty.values(), key=lambda f: f.pretty
        )

        # Unique instruction per format.pretty sorted by format.pretty
        seen_ins_fmt: Dict[str, IsaInstruction] = {}
        for i in self.instructions:
            if i.format.pretty not in seen_ins_fmt:
                seen_ins_fmt[i.format.pretty] = i
        self.insns_uniq_sort_fmts: List[IsaInstruction] = sorted(
            seen_ins_fmt.values(), key=lambda i: i.format.pretty
        )

        # Group by mnemonic preserving first-seen instruction order
        self.mnemonic_groups: Dict[str, List[IsaInstruction]] = {}
        for i in self.instructions:
            self.mnemonic_groups.setdefault(i.mnemonic, []).append(i)

    def invalid_non_prefixed_bounds(self) -> Tuple[int, int]:
        lo = max(i.opcode_idx for i in self.instructions if i.prefix is None) + 1
        hi = min(p.opcode_idx for p in self.prefixes) - 1
        return lo, hi

    def invalid_prefixes_bounds(self) -> Tuple[int, int]:
        priv = [p.opcode_idx for p in self.prefixes if not p.is_public]
        max_inv = min(priv) if priv else 256
        lo = max(p.opcode_idx for p in self.prefixes if p.is_public) + 1
        return lo, max_inv - 1


@dataclass
class EmitterArgSig:
    name: str
    c_type: str
    width: int


def compute_emitter_signature(
    group: Sequence[IsaInstruction], is_jump: bool
) -> List[EmitterArgSig]:
    sig = [
        EmitterArgSig(
            name=enc.name,
            c_type="",
            width=((enc.width + 7) // 8) * 8,
        )
        for enc in group[0].format.encoding.values()
    ]
    for insn in group:
        for idx, op in enumerate(insn.operands):
            sig[idx].width = max(op.width, sig[idx].width)
            if op.is_signed_imm or op.is_float_imm:
                if is_jump:
                    sig[idx].c_type = "const Label &"
                    sig[idx].name = "label"
                else:
                    sig[idx].c_type = f"int{sig[idx].width}_t"
            else:
                sig[idx].c_type = f"uint{sig[idx].width}_t"
    return sig


# ---------------------------------------------------------------------------
# Pure-Python generators for all 12 former Ruby ERB targets
# ---------------------------------------------------------------------------


def gen_source_lang_enum_h(isa_data: Dict[str, Any]) -> str:
    plugins_list = isa_data.get("plugins") or []
    plugins: List[Tuple[str, Dict[str, str]]] = []
    for p_entry in plugins_list:
        if isinstance(p_entry, dict) and p_entry:
            lang = next(iter(p_entry.keys()))
            val = p_entry[lang] or {}
            short_lang = "JAVA_8" if lang == "JAVA" else lang
            opts = {"lang_enum": f"panda::panda_file::SourceLang::{short_lang}"}
            if isinstance(val, dict) and "lang_enum_id" in val:
                opts["lang_enum_id"] = str(val["lang_enum_id"])
            plugins.append((lang, opts))

    lines = [
        "/**",
        " * Copyright (c) 2021-2022 Huawei Device Co., Ltd.",
        ' * Licensed under the Apache License, Version 2.0 (the "License");',
        " * you may not use this file except in compliance with the License.",
        " * You may obtain a copy of the License at",
        " *",
        " * http://www.apache.org/licenses/LICENSE-2.0",
        " *",
        " * Unless required by applicable law or agreed to in writing, software",
        ' * distributed under the License is distributed on an "AS IS" BASIS,',
        " * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.",
        " * See the License for the specific language governing permissions and",
        " * limitations under the License.",
        " */",
        "",
        "#ifndef LIBPANDAFILE_SOURCE_LANG_ENUM_H",
        "#define LIBPANDAFILE_SOURCE_LANG_ENUM_H",
        "",
        "namespace panda::panda_file {",
        "",
        "enum class SourceLang : uint8_t {",
    ]
    for plang, popts in plugins:
        short = "JAVA_8" if plang == "JAVA" else plang
        lines.append(f"    {short} = {popts.get('lang_enum_id', '0')},")
    lines.extend(
        [
            "    ECMASCRIPT = 0,",
            "    PANDA_ASSEMBLY = 1,",
            "    JAVASCRIPT = 2,",
            "    TYPESCRIPT = 3,",
            "    ARKTS = 4",
            "};",
            "",
            "constexpr SourceLang DEFUALT_SOURCE_LANG = SourceLang::ECMASCRIPT;",
            "",
            f"constexpr uint8_t LANG_COUNT = {len(plugins) + 1};",
            "",
            "constexpr std::array<SourceLang, panda::panda_file::LANG_COUNT> LANG_ITERATOR = {",
        ]
    )
    for _, popts in plugins:
        lines.append(f"    {popts['lang_enum']},")
    lines.extend(
        [
            "    panda::panda_file::SourceLang::PANDA_ASSEMBLY",
            "};",
            "",
            "static constexpr size_t GetLangArrIndex(panda_file::SourceLang lang)",
            "{",
            "    for (size_t index = 0; index < panda::panda_file::LANG_ITERATOR.size(); ++index) {",
            "        if (panda::panda_file::LANG_ITERATOR[index] == lang) {",
            "            return index;",
            "        }",
            "    }",
            "",
            "    UNREACHABLE();",
            "    return 0;",
            "}",
            "",
            "inline std::ostream &operator<<(std::ostream &stream, SourceLang lang)",
            "{",
            "    switch (lang) {",
        ]
    )
    for plang, popts in plugins:
        if plang == "ECMASCRIPT":
            pname = "ECMAScript"
        elif plang == "JAVA":
            pname = "Java 8"
        else:
            pname = plang.replace("_", " ").capitalize()
        lines.extend(
            [
                f"        case {popts['lang_enum']}:",
                f'            stream << "{pname}";',
                "            break;",
            ]
        )
    lines.extend(
        [
            "        case panda::panda_file::SourceLang::ECMASCRIPT:",
            '            stream << "ECMAScript";',
            "            break;",
            "        case panda::panda_file::SourceLang::PANDA_ASSEMBLY:",
            '            stream << "Panda Assembly";',
            "            break;",
            "        case panda::panda_file::SourceLang::JAVASCRIPT:",
            '            stream << "JavaScript";',
            "            break;",
            "        case panda::panda_file::SourceLang::TYPESCRIPT:",
            '            stream << "TypeScript";',
            "            break;",
            "        case panda::panda_file::SourceLang::ARKTS:",
            '            stream << "ArkTS";',
            "            break;",
            "        default:",
            "            UNREACHABLE();",
            "    }",
            "    return stream;",
            "}",
            "",
            "// NOLINTNEXTLINE(cppcoreguidelines-macro-usage)",
            "#define LANG_ENUM_LIST   \\",
        ]
    )
    for _, popts in plugins:
        lines.append(f"    {popts['lang_enum']}, \\")
    lines.extend(
        [
            "    panda::panda_file::SourceLang::PANDA_ASSEMBLY",
            "",
            "}  // namespace panda::panda_file",
            "",
            "#endif  // LIBPANDAFILE_SOURCE_LANG_ENUM_H",
            "",
        ]
    )
    return "\n".join(lines)


def gen_type_h(types_data: Dict[str, Any]) -> str:
    types = sorted(types_data["types"], key=lambda t: int(t["code"]))
    lines = [
        "/*",
        " * Copyright (c) 2021-2022 Huawei Device Co., Ltd.",
        ' * Licensed under the Apache License, Version 2.0 (the "License");',
        " * you may not use this file except in compliance with the License.",
        " * You may obtain a copy of the License at",
        " *",
        " * http://www.apache.org/licenses/LICENSE-2.0",
        " *",
        " * Unless required by applicable law or agreed to in writing, software",
        ' * distributed under the License is distributed on an "AS IS" BASIS,',
        " * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.",
        " * See the License for the specific language governing permissions and",
        " * limitations under the License.",
        " */",
        "",
        "// Autogenerated file -- DO NOT EDIT!",
        "",
        "#ifndef LIBPANDAFILE_TYPE_H_",
        "#define LIBPANDAFILE_TYPE_H_",
        "",
        "namespace panda::panda_file {",
        "",
        "class Type {",
        "public:",
        "    enum class TypeId : uint8_t {",
    ]
    for t in types:
        lines.append(f"        {t['name'].upper()} = 0x{int(t['code']):x},")
    lines.extend(
        [
            "    };",
            "",
            "    static_assert(TypeId::I8 < TypeId::I16);",
            "    static_assert(TypeId::I16 < TypeId::I32);",
            "    static_assert(TypeId::I32 < TypeId::I64);",
            "    static_assert(TypeId::I64 < TypeId::REFERENCE);",
            "",
            "    static_assert(TypeId::U8 < TypeId::U16);",
            "    static_assert(TypeId::U16 < TypeId::U32);",
            "    static_assert(TypeId::U32 < TypeId::U64);",
            "    static_assert(TypeId::U64 < TypeId::REFERENCE);",
            "",
            "    static_assert(TypeId::I32 < TypeId::F64);",
            "    static_assert(TypeId::U32 < TypeId::F64);",
            "    static_assert(TypeId::F64 < TypeId::REFERENCE);",
            "",
            "    constexpr explicit Type(TypeId id) : type_(id) {}",
            "",
            "    constexpr bool IsPrimitive() const {",
            "        return type_ != TypeId::REFERENCE;",
            "    }",
            "",
            "    constexpr bool IsReference() const {",
            "        return type_ == TypeId::REFERENCE;",
            "    }",
            "",
            "    constexpr uint8_t GetEncoding() const {",
            "        return static_cast<uint8_t>(type_);",
            "    }",
            "",
            "    constexpr bool IsSigned() const {",
            "        switch (type_) {",
        ]
    )
    for t in types:
        val = "true" if "signed" in (t.get("properties") or []) else "false"
        lines.append(f"        case TypeId::{t['name'].upper()}:")
        lines.append(f"            return {val};")
    lines.extend(
        [
            "        }",
            "",
            "        UNREACHABLE_CONSTEXPR();",
            "    }",
            "",
            "    constexpr size_t GetBitWidth() const {",
            "        switch (type_) {",
        ]
    )
    for t in types:
        w = int(t["width"]) if t.get("width") else 0
        lines.append(f"        case TypeId::{t['name'].upper()}: {{")
        lines.append(f"            constexpr size_t BITWIDTH = {w};")
        lines.append("            return BITWIDTH;")
        lines.append("        }")
    lines.extend(
        [
            "        }",
            "",
            "        UNREACHABLE_CONSTEXPR();",
            "    }",
            "",
        ]
    )
    for fn_name, prop in (
        ("IsNumeric", "numeric"),
        ("IsFloat", "float"),
        ("IsIntegral", "integral"),
    ):
        lines.append(f"    constexpr bool {fn_name}() const {{")
        lines.append("        switch (type_) {")
        for t in types:
            val = "true" if prop in (t.get("properties") or []) else "false"
            lines.append(f"        case TypeId::{t['name'].upper()}:")
            lines.append(f"            return {val};")
        lines.extend(
            [
                "        }",
                "",
                "        UNREACHABLE_CONSTEXPR();",
                "    }",
                "",
            ]
        )
    lines.extend(
        [
            "    constexpr bool IsVoid() const {",
            "        return type_ == TypeId::VOID;",
            "    }",
            "",
            "    static const char* GetSignatureByTypeId(Type type) {",
            "        auto id = type.GetId();",
            "        switch (id) {",
            "        case panda_file::Type::TypeId::VOID:",
            '            return "V";',
            "        case panda_file::Type::TypeId::U1:",
            '            return "Z";',
            "        case panda_file::Type::TypeId::I8:",
            '            return "B";',
            "        case panda_file::Type::TypeId::U8:",
            '            return "H";',
            "        case panda_file::Type::TypeId::I16:",
            '            return "S";',
            "        case panda_file::Type::TypeId::U16:",
            '            return "C";',
            "        case panda_file::Type::TypeId::I32:",
            '            return "I";',
            "        case panda_file::Type::TypeId::U32:",
            '            return "U";',
            "        case panda_file::Type::TypeId::I64:",
            '            return "J";',
            "        case panda_file::Type::TypeId::U64:",
            '            return "Q";',
            "        case panda_file::Type::TypeId::F32:",
            '            return "F";',
            "        case panda_file::Type::TypeId::F64:",
            '            return "D";',
            "        case panda_file::Type::TypeId::REFERENCE:",
            '            return "L";',
            "        case panda_file::Type::TypeId::TAGGED:",
            '            return "A";',
            "        default:",
            "            UNREACHABLE();",
            "        }",
            "    }",
            "",
            "    static Type GetTypeIdBySignature(char signature) {",
            "        switch (signature) {",
            "        case 'V':",
            "            return Type(panda_file::Type::TypeId::VOID);",
            "        case 'Z':",
            "            return Type(panda_file::Type::TypeId::U1);",
            "        case 'B':",
            "            return Type(panda_file::Type::TypeId::I8);",
            "        case 'H':",
            "            return Type(panda_file::Type::TypeId::U8);",
            "        case 'S':",
            "            return Type(panda_file::Type::TypeId::I16);",
            "        case 'C':",
            "            return Type(panda_file::Type::TypeId::U16);",
            "        case 'I':",
            "            return Type(panda_file::Type::TypeId::I32);",
            "        case 'U':",
            "            return Type(panda_file::Type::TypeId::U32);",
            "        case 'F':",
            "            return Type(panda_file::Type::TypeId::F32);",
            "        case 'D':",
            "            return Type(panda_file::Type::TypeId::F64);",
            "        case 'J':",
            "            return Type(panda_file::Type::TypeId::I64);",
            "        case 'Q':",
            "            return Type(panda_file::Type::TypeId::U64);",
            "        case 'A':",
            "            return Type(panda_file::Type::TypeId::TAGGED);",
            "        case 'L':",
            "        case '[':",
            "            return Type(panda_file::Type::TypeId::REFERENCE);",
            "        default:",
            "            UNREACHABLE();",
            "        }",
            "    }",
            "",
            "    /*",
            "     * For field types following encoding is used:",
            "     *",
        ]
    )
    for t in types:
        fe = int(t["code"]) - 2
        if fe >= 0:
            lines.append(f"     * {t['name']}: 0x{fe:x},")
    lines.extend(
        [
            "     */",
            "    constexpr uint8_t GetFieldEncoding() const {",
            "        return GetEncoding() - static_cast<uint8_t>(TypeId::U1);",
            "    }",
            "",
            "    constexpr TypeId GetId() const {",
            "        return type_;",
            "    }",
            "",
            "    constexpr bool operator==(const Type &other) const {",
            "        return type_ == other.type_;",
            "    }",
            "",
            "    constexpr bool operator!=(const Type &other) const {",
            "        return type_ != other.type_;",
            "    }",
            "",
            "    static constexpr Type GetTypeFromFieldEncoding(uint32_t field_encoding) {",
            "        uint8_t ref_encoding = Type(TypeId::REFERENCE).GetFieldEncoding();",
            "        uint8_t last_encoding = Type(TypeId::TAGGED).GetFieldEncoding();",
            "        if (field_encoding == last_encoding) {",
            "            return Type(TypeId::TAGGED);",
            "        }",
            "        if (field_encoding > last_encoding || field_encoding == ref_encoding) {",
            "            // The case when field's type encoding is >= sizeof(Header).",
            "            // It means the field_encoding is a reference type which refers to Class or ForeignClass",
            "            // See file_format.md FieldType paragraph",
            "            return Type(TypeId::REFERENCE);",
            "        }",
            "",
            "        return Type(static_cast<TypeId>(field_encoding + static_cast<uint8_t>(TypeId::U1)));",
            "    }",
            "",
            "    friend std::ostream &operator<<(std::ostream &stream, const Type &type) {",
            "        switch (type.type_) {",
        ]
    )
    for t in types:
        asm_name = t.get("asm_name") or t["name"]
        lines.append(f"        case TypeId::{t['name'].upper()}:")
        lines.append(f'            stream << "{asm_name}";')
        lines.append("            break;")
    lines.extend(
        [
            "        }",
            "        return stream;",
            "    }",
            "",
            "private:",
            "    TypeId type_;",
            "};",
            "",
            "}  // namespace panda::panda_file",
            "",
            "#endif  // LIBPANDAFILE_TYPE_H_",
            "",
        ]
    )
    return "\n".join(lines)


def gen_file_format_version_h(isa: PandaIsaModel) -> str:
    cur_parts = isa.version.split(".")
    cur_ver = ", ".join(cur_parts)
    cur_api = cur_parts[0]
    min_ver = ", ".join(isa.min_version.split("."))

    lines = [
        "/**",
        " * Copyright (c) 2021-2025 Huawei Device Co., Ltd.",
        ' * Licensed under the Apache License, Version 2.0 (the "License");',
        " * you may not use this file except in compliance with the License.",
        " * You may obtain a copy of the License at",
        " *",
        " * http://www.apache.org/licenses/LICENSE-2.0",
        " *",
        " * Unless required by applicable law or agreed to in writing, software",
        ' * distributed under the License is distributed on an "AS IS" BASIS,',
        " * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.",
        " * See the License for the specific language governing permissions and",
        " * limitations under the License.",
        " */",
        "",
        "#ifndef LIBPANDAFILE_FILE_FORMAT_VERSION_H",
        "#define LIBPANDAFILE_FILE_FORMAT_VERSION_H",
        "",
        "#include <array>",
        "#include <string>",
        "#include <sstream>",
        "#include <iomanip>",
        "#include <set>",
        "",
        '#include "file.h"',
        '#include "utils/const_value.h"',
        "",
        "namespace panda::panda_file {",
        "constexpr uint8_t API_12 = 12;",
        'const std::string SUB_API_VERSION_1 = "beta1";',
        'const std::string SUB_API_VERSION_2 = "beta2";',
        "const std::string DEFAULT_SUB_API_VERSION = SUB_API_VERSION_1;",
        "",
        f"constexpr std::array<uint8_t, File::VERSION_SIZE> version {{{cur_ver}}};",
        f"constexpr std::array<uint8_t, File::VERSION_SIZE> minVersion {{{min_ver}}};",
        "const std::set<std::array<uint8_t, File::VERSION_SIZE>> incompatibleVersion {",
    ]
    for av in isa.incompatible_version:
        lines.append(f"    {{{', '.join(av.split('.'))}}},")
    lines.extend(
        [
            "};",
            "",
            "std::string GetVersion(const std::array<uint8_t, File::VERSION_SIZE> &version);",
            "",
            "PANDA_PUBLIC_API bool IsVersionLessOrEqual(const std::array<uint8_t, File::VERSION_SIZE> &currrent_version,",
            "                                           const std::array<uint8_t, File::VERSION_SIZE> &target_version);",
            "",
            "inline void PrintBytecodeVersion()",
            "{",
            "    std::stringstream ss;",
            "",
            "    ss << \"Bytecode version \" << GetVersion(version) << '\\n';",
            "    ss << \"Minimum supported bytecode version \" << GetVersion(minVersion) << '\\n';",
            "",
            "    std::cout << ss.str() << std::endl;",
            "}",
            "",
            "const std::map<uint8_t, std::array<uint8_t, File::VERSION_SIZE>> api_version_map {",
            f"    {{0, {{{cur_ver}}}}},",
        ]
    )
    for api_num, ver_s in isa.api_version_map:
        lines.append(f"    {{{api_num}, {{{', '.join(ver_s.split('.'))}}}}},")
    lines.extend(
        [
            f"    {{{cur_api}, {{{cur_ver}}}}}",
            "};",
            "",
            "inline void PrintSupportedApi() {",
            "    static constexpr size_t WIDTH = 20;  // set output width",
            '    std::cout << "Supported apis and corresponding file versions:" << std::endl;',
            '    std::cout << std::setw(WIDTH) << "api" << std::setw(WIDTH) << "file version" << std::endl;',
            "    for (const auto &[legal_api, file_version] : api_version_map) {",
            "        if (legal_api == 0) {",
            "            continue;",
            "        } else {",
            "            std::cout << std::setw(WIDTH) << static_cast<uint32_t>(legal_api);",
            "        }",
            "        std::cout << std::setw(WIDTH) << GetVersion(file_version) << std::endl;",
            "    }",
            "}",
            "",
            "inline std::optional<const std::array<uint8_t, File::VERSION_SIZE>> GetVersionByApi(uint8_t api, std::string subApi)",
            "{",
            "    if (api == API_12 && (subApi == SUB_API_VERSION_1 || subApi == SUB_API_VERSION_2)) {",
            "        return std::array<uint8_t, File::VERSION_SIZE> {12, 0, 2, 0};",
            "    }",
            "",
            "    const auto iter = api_version_map.find(api);",
            "    if (iter == api_version_map.end()) {",
            "        // if there is no corresponding api version, the default branch is current version.",
            "        return version;",
            "    }",
            "    return iter->second;",
            "}",
            "",
            "}  // namespace panda::panda_file",
            "",
            "#endif",
            "",
        ]
    )
    return "\n".join(lines)


def gen_bytecode_instruction_enum_gen_h(isa: PandaIsaModel) -> str:
    lines = [
        "/**",
        " * Copyright (c) 2021-2026 Huawei Device Co., Ltd.",
        ' * Licensed under the Apache License, Version 2.0 (the "License");',
        " * you may not use this file except in compliance with the License.",
        " * You may obtain a copy of the License at",
        " *",
        " * http://www.apache.org/licenses/LICENSE-2.0",
        " *",
        " * Unless required by applicable law or agreed to in writing, software",
        ' * distributed under the License is distributed on an "AS IS" BASIS,',
        " * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.",
        " * See the License for the specific language governing permissions and",
        " * limitations under the License.",
        " */",
        "",
        "#include <cstdint>",
        "",
        "enum class Format : uint8_t {",
    ]
    for fmt in isa.formats:
        lines.append(f"    {fmt.pretty.upper()},")
    lines.extend(["};", "", "enum class Opcode {"])
    for i in isa.instructions:
        lines.append(f"    {i.opcode.upper()} = {i.opcode_idx},")
    lines.append(f"    LAST = {isa.instructions[-1].opcode.upper()}")
    lines.extend(["};", "", "enum Flags : uint32_t {"])
    for idx, f in enumerate(isa.properties):
        lines.append(f"    {f['tag'].upper()} = 0x{1 << idx:x},")
    lines.extend(["};", "", "enum Exceptions : uint32_t {"])
    for idx, f in enumerate(isa.exceptions):
        lines.append(f"    {f['tag'].upper()} = 0x{1 << idx:x},")
    lines.extend(["};", ""])
    return "\n".join(lines)


def gen_bytecode_emitter_def_gen_h(isa: PandaIsaModel) -> str:
    lines = [
        "/*",
        " * Copyright (c) 2021-2022 Huawei Device Co., Ltd.",
        ' * Licensed under the Apache License, Version 2.0 (the "License");',
        " * you may not use this file except in compliance with the License.",
        " * You may obtain a copy of the License at",
        " *",
        " * http://www.apache.org/licenses/LICENSE-2.0",
        " *",
        " * Unless required by applicable law or agreed to in writing, software",
        ' * distributed under the License is distributed on an "AS IS" BASIS,',
        " * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.",
        " * See the License for the specific language governing permissions and",
        " * limitations under the License.",
        " */",
        "",
        "// Autogenerated file -- DO NOT EDIT!",
        "",
    ]
    for group in isa.mnemonic_groups.values():
        sig = compute_emitter_signature(group, group[0].is_jump)
        sig_str = ", ".join(f"{o.c_type} {o.name}" for o in sig)
        lines.append(f"void {group[0].emitter_name}({sig_str});")
    lines.append("")
    return "\n".join(lines)


def gen_bytecode_emitter_gen_h(isa: PandaIsaModel) -> str:
    opcode_type = "BytecodeInstruction::Opcode"
    format_type = "BytecodeInstruction::Format"

    lines = [
        "/*",
        " * Copyright (c) 2021-2022 Huawei Device Co., Ltd.",
        ' * Licensed under the Apache License, Version 2.0 (the "License");',
        " * you may not use this file except in compliance with the License.",
        " * You may obtain a copy of the License at",
        " *",
        " * http://www.apache.org/licenses/LICENSE-2.0",
        " *",
        " * Unless required by applicable law or agreed to in writing, software",
        ' * distributed under the License is distributed on an "AS IS" BASIS,',
        " * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.",
        " * See the License for the specific language governing permissions and",
        " * limitations under the License.",
        " */",
        "",
        "// Autogenerated file -- DO NOT EDIT!",
        "",
        "template <Format format, typename It, typename... Types>",
        "static size_t Emit(It out, Types... args) { // NOLINT(readability-function-size)",
        "    size_t insn_len = 0;",
        "",
    ]
    for i in isa.insns_uniq_sort_fmts:
        fmt = i.format
        offsets = [0] + sorted(op.offset for op in i.operands) + [fmt.size * 8]
        lines.extend(
            [
                "    // Disable check due to clang-tidy bug https://bugs.llvm.org/show_bug.cgi?id=32203",
                "    // NOLINTNEXTLINE(readability-braces-around-statements, bugprone-suspicious-semicolon)",
                f"    if constexpr (format == Format::{fmt.pretty.upper()}) {{",
                f"        constexpr size_t SIZE = {fmt.size};",
                f"        constexpr std::array<uint8_t, {len(offsets)}> OFF{{{', '.join(str(x) for x in offsets)}}};",
                "        static_assert(OFF.size() == sizeof...(args) + 1);",
                "        std::array<uint8_t, SIZE> buf{};",
                "        Span<uint8_t> buf_sp(buf);",
                "        Span<const uint8_t> off_sp(OFF);",
                "        EmitImpl(buf_sp, off_sp, args...);",
                "        std::copy(buf.begin(), buf.end(), out);",
                "        insn_len = SIZE;",
                "    }",
                "",
            ]
        )
    lines.extend(["    return insn_len;", "}", ""])

    for group in isa.mnemonic_groups.values():
        first = group[0]
        sig = compute_emitter_signature(group, first.is_jump)
        sig_str = ", ".join(f"{o.c_type} {o.name}" for o in sig)
        method_args = [o.name for o in sig]
        lines.append("// NOLINTNEXTLINE(misc-definitions-in-headers)")
        lines.append(f"void BytecodeEmitter::{first.emitter_name}({sig_str}) {{")
        if first.is_jump:
            jmp_args = [f"{opcode_type}::{first.opcode.upper()}"] + method_args[:-1] + ["0"]
            fmt_full = f"{format_type}::{first.format.pretty.upper()}"
            lines.append("    branches_.insert(std::make_pair(pc_, label));")
            lines.append(
                f"    pc_ += Emit<{fmt_full}>(std::back_inserter(bytecode_), {', '.join(jmp_args)});"
            )
        elif len(group) == 1:
            call_args = [f"{opcode_type}::{first.opcode.upper()}"] + method_args
            fmt_full = f"{format_type}::{first.format.pretty.upper()}"
            lines.append(
                f"    pc_ += Emit<{fmt_full}>(std::back_inserter(bytecode_), {', '.join(call_args)});"
            )
        else:
            bitlen_vars: List[str] = []
            for arg in sig:
                v = f"{arg.name}_bitlen"
                bitlen_vars.append(v)
                if arg.c_type.startswith("u"):
                    lines.append(f"    auto {v} = GetBitLengthUnsigned({arg.name});")
                else:
                    lines.append(f"    auto {v} = GetBitLengthSigned({arg.name});")
            for insn in group:
                conds = [
                    f"{bitlen_vars[idx]} <= BitImmSize::BITSIZE_{op.width}"
                    for idx, op in enumerate(insn.operands)
                ]
                fmt_full = f"{format_type}::{insn.format.pretty.upper()}"
                opc_full = f"{opcode_type}::{insn.opcode.upper()}"
                lines.append("")
                lines.append(f"    if ({' && '.join(conds)}) {{")
                lines.append(
                    f"        pc_ += Emit<{fmt_full}>(std::back_inserter(bytecode_), {opc_full}, {', '.join(method_args)});"
                )
                lines.append("        return;")
                lines.append("    }")
        lines.append("}")
        lines.append("")

    lines.extend(
        [
            "",
            "/* static */",
            "// NOLINTNEXTLINE(readability-function-size,misc-definitions-in-headers)",
            f"size_t BytecodeEmitter::GetSizeByOpcode({opcode_type} opcode) {{",
            "    switch (opcode) {",
        ]
    )
    for insn in isa.instructions:
        lines.append(f"    case {opcode_type}::{insn.opcode.upper()}:")
        lines.append(
            f"       return {insn.format.size};  // NOLINT(readability-magic-numbers)"
        )
    lines.extend(
        [
            "    default:",
            "        UNREACHABLE();",
            "        return 0;",
            "    }",
            "}",
            "",
            "template <Format format, typename OffsT>",
            "static void UpdateBranchByFormat(uint8_t *insn, OffsT offs) { // NOLINT(readability-function-size)",
        ]
    )

    seen_jmp_fmt: Dict[str, IsaInstruction] = {}
    for insn in isa.instructions:
        if insn.is_jump and insn.format.pretty not in seen_jmp_fmt:
            seen_jmp_fmt[insn.format.pretty] = insn
    for insn in sorted(seen_jmp_fmt.values(), key=lambda x: x.format.pretty):
        fmt = insn.format
        offsets = [max(op.offset for op in insn.operands), fmt.size * 8]
        lines.extend(
            [
                "    // Disable check due to clang-tidy bug https://bugs.llvm.org/show_bug.cgi?id=32203",
                "    // NOLINTNEXTLINE(readability-braces-around-statements, bugprone-suspicious-semicolon)",
                f"    if constexpr (format == Format::{fmt.pretty.upper()}) {{",
                f"        constexpr size_t SIZE = {fmt.size};",
                f"        constexpr std::array<uint8_t, {len(offsets)}> OFF{{{', '.join(str(x) for x in offsets)}}};",
                "        Span<const uint8_t> off_sp(OFF);",
                "        Span<uint8_t> insn_sp(insn, SIZE);",
                "        EmitImpl(insn_sp, off_sp, offs);",
                "        return;",
                "    }",
                "",
            ]
        )
    lines.extend(
        [
            "    UNREACHABLE();",
            "}",
            "",
            "/* static */",
            "// NOLINTNEXTLINE(misc-definitions-in-headers)",
            "void BytecodeEmitter::UpdateBranchOffs(uint8_t *insn, int32_t offs) {",
            "    auto opcode = BytecodeInstruction(insn).GetOpcode();",
            "    switch (opcode) {",
        ]
    )
    for insn in isa.instructions:
        if insn.is_jump:
            lines.append(f"    case {opcode_type}::{insn.opcode.upper()}:")
            lines.append(
                f"        UpdateBranchByFormat<{format_type}::{insn.format.pretty.upper()}>(insn, offs);"
            )
            lines.append("        return;")
    lines.extend(
        [
            "    default:",
            "        UNREACHABLE();",
            "    }",
            "}",
            "",
            "/* static */",
            "// NOLINTNEXTLINE(misc-definitions-in-headers)",
            f"BytecodeEmitter::BitImmSize BytecodeEmitter::GetBitImmSizeByOpcode({opcode_type} opcode) {{",
            "    switch (opcode) {",
        ]
    )
    for insn in isa.instructions:
        if insn.is_jump:
            imm_w = next(op.width for op in insn.operands if op.is_imm)
            lines.append(f"    case {opcode_type}::{insn.opcode.upper()}:")
            lines.append(
                f"        return BytecodeEmitter::BitImmSize::BITSIZE_{imm_w};"
            )
    lines.extend(
        [
            "    default:",
            "        UNREACHABLE();",
            "        return BytecodeEmitter::BitImmSize::BITSIZE_32;  // Any return value will do, we are broken here anyway.",
            "    }",
            "}",
            "",
            "/* static */",
            "// NOLINTNEXTLINE(misc-definitions-in-headers)",
            f"{opcode_type} BytecodeEmitter::RevertConditionCode({opcode_type} opcode) {{",
            "    switch (opcode) {",
        ]
    )
    cc_inv = {
        "JEQ": "JNE",
        "JNE": "JEQ",
        "JLT": "JGE",
        "JGE": "JLT",
        "JGT": "JLE",
        "JLE": "JGT",
    }
    for insn in isa.instructions:
        if insn.is_conditional:
            pref = (
                f"{insn.prefix.name.upper()}_"
                if (insn.format.prefixed and insn.prefix is not None)
                else ""
            )
            op_up = insn.opcode.upper()
            if pref and op_up.startswith(pref):
                op_up = op_up[len(pref) :]
            head3 = op_up[:3]
            inv_op = (
                f"{pref}{cc_inv[head3]}{op_up[3:]}"
                if head3 in cc_inv
                else "LAST"
            )
            lines.append(f"    case {opcode_type}::{insn.opcode.upper()}:")
            lines.append(f"        return {opcode_type}::{inv_op};")
    lines.extend(
        [
            "    default:",
            "        UNREACHABLE();",
            f"        return {opcode_type}::LAST;  // Any return value will do, we are broken here anyway.",
            "    }",
            "}",
            "",
            "/* static */",
            "// NOLINTNEXTLINE(misc-definitions-in-headers)",
            f"{opcode_type} BytecodeEmitter::GetLongestJump({opcode_type} opcode) {{",
            "    switch (opcode) {",
        ]
    )
    for group in isa.mnemonic_groups.values():
        if group[0].is_jump:
            for i in group:
                lines.append(f"    case {opcode_type}::{i.opcode.upper()}:")
            lines.append(f"        return {opcode_type}::{group[-1].opcode.upper()};")
    lines.extend(
        [
            "    default:",
            "        UNREACHABLE();",
            f"        return {opcode_type}::LAST;  // Any return value will do, we are broken here anyway.",
            "    }",
            "}",
            "",
            "/* static */",
            "// // NOLINTNEXTLINE(readability-function-size,misc-definitions-in-headers)",
            f"{opcode_type} BytecodeEmitter::GetSuitableJump({opcode_type} opcode, BytecodeEmitter::BitImmSize width) {{",
            "    switch (opcode) {",
        ]
    )
    jmp_w_list = [32, 16, 8, 4]
    for group in isa.mnemonic_groups.values():
        insn = group[0]
        if insn.is_jump:
            lines.append(f"    case {opcode_type}::{insn.opcode.upper()}:")
            lines.append("        switch (width) {")
            suit_ind = 0
            for w in jmp_w_list:
                prev_idx = suit_ind - 1
                prev_ins = (
                    group[prev_idx] if -len(group) <= prev_idx < len(group) else None
                )
                if prev_ins is not None:
                    prev_w = next(op.width for op in prev_ins.operands if op.is_imm)
                    if w == prev_w:
                        if w != jmp_w_list[0]:
                            ret_op = (
                                "LAST"
                                if suit_ind == 0
                                else group[suit_ind].opcode.upper()
                            )
                            lines.append(
                                f"            return {opcode_type}::{ret_op};"
                            )
                        suit_ind -= 1
                lines.append(
                    f"        case BytecodeEmitter::BitImmSize::BITSIZE_{w}:"
                )
            ret_op = "LAST" if suit_ind == 0 else group[suit_ind].opcode.upper()
            lines.append(f"            return {opcode_type}::{ret_op};")
            lines.append("        }")
            lines.append("        break;")
    lines.extend(
        [
            "    default:",
            "        UNREACHABLE();",
            f"        return {opcode_type}::LAST;  // Any return value will do, we are broken here anyway.",
            "    }",
            "    UNREACHABLE();",
            f"    return {opcode_type}::LAST;  // Any return value will do, we are broken here anyway.",
            "}",
            "",
        ]
    )
    return "\n".join(lines)


def gen_bytecode_instruction_inl_gen_h(isa: PandaIsaModel) -> str:
    min_pref = min(p.opcode_idx for p in isa.prefixes)
    inv_np_lo, inv_np_hi = isa.invalid_non_prefixed_bounds()
    inv_pf_lo, inv_pf_hi = isa.invalid_prefixes_bounds()

    lines = [
        "/*",
        " * Copyright (c) 2021-2022 Huawei Device Co., Ltd.",
        ' * Licensed under the Apache License, Version 2.0 (the "License");',
        " * you may not use this file except in compliance with the License.",
        " * You may obtain a copy of the License at",
        " *",
        " * http://www.apache.org/licenses/LICENSE-2.0",
        " *",
        " * Unless required by applicable law or agreed to in writing, software",
        ' * distributed under the License is distributed on an "AS IS" BASIS,',
        " * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.",
        " * See the License for the specific language governing permissions and",
        " * limitations under the License.",
        " */",
        "",
        "/* static */",
        "template<const BytecodeInstMode Mode>",
        "constexpr bool BytecodeInst<Mode>::HasId(Format format, size_t idx) {",
        "    switch (format) {",
    ]
    for i in isa.insns_uniq_sort_fmts:
        n = sum(1 for op in i.operands if op.is_id)
        if n == 0:
            continue
        lines.append(f"    case Format::{i.format.pretty.upper()}:")
        lines.append(f"        return idx < {n};")
    lines.extend(
        [
            "    default: {",
            "        return false;",
            "    }",
            "    }",
            "",
            "    UNREACHABLE_CONSTEXPR();",
            "}",
            "",
            "/* static */",
            "template<const BytecodeInstMode Mode>",
            "constexpr bool BytecodeInst<Mode>::HasVReg(Format format, size_t idx) {",
            "    switch (format) {",
        ]
    )
    for i in isa.insns_uniq_sort_fmts:
        n = sum(1 for op in i.operands if op.is_reg)
        if n == 0:
            continue
        lines.append(f"    case Format::{i.format.pretty.upper()}:")
        lines.append(f"        return idx < {n};  // NOLINT(readability-magic-numbers)")
    lines.extend(
        [
            "    default: {",
            "        return false;",
            "    }",
            "    }",
            "",
            "    UNREACHABLE_CONSTEXPR();",
            "}",
            "",
            "/* static */",
            "template<const BytecodeInstMode Mode>",
            "constexpr bool BytecodeInst<Mode>::HasImm(Format format, size_t idx) {",
            "    switch (format) {",
        ]
    )
    for i in isa.insns_uniq_sort_fmts:
        n = sum(1 for op in i.operands if op.is_imm)
        if n == 0:
            continue
        lines.append(f"    case Format::{i.format.pretty.upper()}:")
        lines.append(f"        return idx < {n};")
    lines.extend(
        [
            "    default: {",
            "        return false;",
            "    }",
            "    }",
            "",
            "    UNREACHABLE_CONSTEXPR();",
            "}",
            "",
            "/* static */",
            "template<const BytecodeInstMode Mode>",
            "constexpr size_t BytecodeInst<Mode>::Size(Format format) {  // NOLINTNEXTLINE(readability-function-size)",
            "    switch (format) {",
        ]
    )
    for fmt in isa.formats:
        lines.extend(
            [
                f"    case Format::{fmt.pretty.upper()}: {{",
                f"        constexpr size_t SIZE = {fmt.size};",
                "        return SIZE;",
                "    }",
            ]
        )
    lines.extend(
        [
            "    }",
            "",
            "    UNREACHABLE_CONSTEXPR();",
            "}",
            "",
            "template <const BytecodeInstMode Mode>",
            "template <typename BytecodeInst<Mode>::Format format, size_t idx /* = 0 */>",
            "inline BytecodeId BytecodeInst<Mode>::GetId() const {",
            '    static_assert(HasId(format, idx), "Instruction doesn\'t have id operand with such index");',
            "",
        ]
    )
    for i in isa.insns_uniq_sort_fmts:
        id_ops = [op for op in i.operands if op.is_id]
        if not id_ops:
            continue
        offsets = [op.offset for op in id_ops]
        widths = [op.width for op in id_ops]
        lines.extend(
            [
                "    // Disable check due to clang-tidy bug https://bugs.llvm.org/show_bug.cgi?id=32203",
                "    // NOLINTNEXTLINE(readability-braces-around-statements, bugprone-suspicious-semicolon)",
                f"    if (format == Format::{i.format.pretty.upper()}) {{",
            ]
        )
        if len(offsets) == 1:
            lines.append(
                f"        return BytecodeId(static_cast<uint32_t>(Read<{offsets[0]}, {widths[0]}>()));"
            )
        else:
            n = len(offsets)
            lines.append(
                f"        constexpr std::array<size_t, {n}> OFFSETS{{{', '.join(str(x) for x in offsets)}}};"
            )
            lines.append(
                f"        constexpr std::array<size_t, {n}> WIDTHS{{{', '.join(str(x) for x in widths)}}};"
            )
            lines.append(
                "        return BytecodeId(static_cast<uint32_t>(Read<OFFSETS[idx], WIDTHS[idx]>()));"
            )
        lines.extend(["    }", ""])
    lines.extend(
        [
            "    UNREACHABLE();",
            "}",
            "",
            "template <const BytecodeInstMode Mode>",
            "inline void BytecodeInst<Mode>::UpdateId(BytecodeId new_id, uint32_t idx /* = 0 */) {",
            "    Format format = GetFormat();",
            '    ASSERT_PRINT(HasId(format, idx), "Instruction doesn\'t have imm operand with such index");',
            "",
            "    if (!HasId(format, idx)) {",
            "        return;",
            "    }",
            "",
        ]
    )
    for i in isa.insns_uniq_sort_fmts:
        id_ops = [op for op in i.operands if op.is_id]
        if not id_ops:
            continue
        n = len(id_ops)
        offsets = [op.offset for op in id_ops]
        widths = [op.width for op in id_ops]
        lines.extend(
            [
                "    // Disable check due to clang-tidy bug https://bugs.llvm.org/show_bug.cgi?id=32203",
                "    // NOLINTNEXTLINE(readability-braces-around-statements, bugprone-suspicious-semicolon)",
                f"    if (format == Format::{i.format.pretty.upper()}) {{",
                f"        constexpr std::array<size_t, {n}> OFFSETS{{{', '.join(str(x) for x in offsets)}}};",
                f"        constexpr std::array<size_t, {n}> WIDTHS{{{', '.join(str(x) for x in widths)}}};",
                "        this->Write(new_id.AsRawValue(), OFFSETS[idx] / 8, WIDTHS[idx] / 8);",
                "        return;",
                "    }",
                "",
            ]
        )
    lines.extend(
        [
            "    UNREACHABLE();",
            "}",
            "",
            "template<const BytecodeInstMode Mode>",
            "inline BytecodeId BytecodeInst<Mode>::GetId(size_t idx /* = 0 */) const {",
            "    Format format = GetFormat();",
            '    ASSERT_PRINT(HasId(format, idx), "Instruction doesn\'t have id operand with such index");',
            "",
            "    if (!HasId(format, idx)) {",
            "        return {};",
            "    }",
            "",
            "    switch (format) {",
        ]
    )
    for i in isa.insns_uniq_sort_fmts:
        id_ops = [op for op in i.operands if op.is_id]
        if not id_ops:
            continue
        n = len(id_ops)
        offsets = [op.offset for op in id_ops]
        widths = [op.width for op in id_ops]
        lines.extend(
            [
                f"    case Format::{i.format.pretty.upper()}: {{",
                f"        constexpr std::array<size_t, {n}> OFFSETS{{{', '.join(str(x) for x in offsets)}}};",
                f"        constexpr std::array<size_t, {n}> WIDTHS{{{', '.join(str(x) for x in widths)}}};",
                "        return BytecodeId(static_cast<uint32_t>(Read64(OFFSETS[idx], WIDTHS[idx])));",
                "    }",
            ]
        )
    lines.extend(
        [
            "    default: {",
            "        break;",
            "    }",
            "    }",
            "",
            "    UNREACHABLE();",
            "}",
            "",
            "template <const BytecodeInstMode Mode>",
            "template <typename BytecodeInst<Mode>::Format format, size_t idx /* = 0 */>",
            '__attribute__ ((visibility("hidden")))',
            "ALWAYS_INLINE inline uint16_t BytecodeInst<Mode>::GetVReg() const {  // NOLINTNEXTLINE(readability-function-size)",
            '    static_assert(HasVReg(format, idx), "Instruction doesn\'t have vreg operand with such index");',
            "",
        ]
    )
    for i in isa.insns_uniq_sort_fmts:
        reg_ops = [op for op in i.operands if op.is_reg]
        if not reg_ops:
            continue
        n = len(reg_ops)
        offsets = [op.offset for op in reg_ops]
        widths = [op.width for op in reg_ops]
        lines.extend(
            [
                "    // Disable check due to clang-tidy bug https://bugs.llvm.org/show_bug.cgi?id=32203",
                "    // NOLINTNEXTLINE(readability-braces-around-statements, bugprone-suspicious-semicolon)",
                f"    if constexpr (format == Format::{i.format.pretty.upper()}) {{",
                f"        constexpr std::array<size_t, {n}> OFFSETS{{{', '.join(str(x) for x in offsets)}}};",
                f"        constexpr std::array<size_t, {n}> WIDTHS{{{', '.join(str(x) for x in widths)}}};",
                "        return static_cast<uint16_t>(Read<OFFSETS[idx], WIDTHS[idx]>());",
                "    }",
                "",
            ]
        )
    lines.extend(
        [
            "    UNREACHABLE();",
            "}",
            "",
            "template<const BytecodeInstMode Mode>",
            '__attribute__ ((visibility("hidden")))',
            "ALWAYS_INLINE inline uint16_t BytecodeInst<Mode>::GetVReg(size_t idx /* = 0 */) const {  // NOLINTNEXTLINE(readability-function-size)",
            "    Format format = GetFormat();",
            '    ASSERT_PRINT(HasVReg(format, idx), "Instruction doesn\'t have vreg operand with such index");',
            "",
            "    if (!HasVReg(format, idx)) {",
            "        return 0;",
            "    }",
            "",
            "    switch (format) {",
        ]
    )
    for i in isa.insns_uniq_sort_fmts:
        reg_ops = [op for op in i.operands if op.is_reg]
        if not reg_ops:
            continue
        n = len(reg_ops)
        offsets = [op.offset for op in reg_ops]
        widths = [op.width for op in reg_ops]
        lines.extend(
            [
                f"    case Format::{i.format.pretty.upper()}: {{",
                f"        constexpr std::array<size_t, {n}> OFFSETS{{{', '.join(str(x) for x in offsets)}}};",
                f"        constexpr std::array<size_t, {n}> WIDTHS{{{', '.join(str(x) for x in widths)}}};",
                f"        if (idx > {n - 1}) {{",
                "            break;",
                "        }",
                "        return static_cast<uint16_t>(Read64(OFFSETS[idx], WIDTHS[idx]));",
                "    }",
            ]
        )
    lines.extend(
        [
            "    default: {",
            "        break;",
            "    }",
            "    }",
            "",
            "    UNREACHABLE();",
            "}",
            "",
            "template <const BytecodeInstMode Mode>",
            "template <typename BytecodeInst<Mode>::Format format, size_t idx /* = 0 */, bool is_signed /* = true */>",
            "inline auto BytecodeInst<Mode>::GetImm() const {  // NOLINTNEXTLINE(readability-function-size)",
            '    static_assert(HasImm(format, idx), "Instruction doesn\'t have imm operand with such index");',
            "",
        ]
    )
    for i in isa.insns_uniq_sort_fmts:
        imm_ops = [op for op in i.operands if op.is_imm]
        if not imm_ops:
            continue
        n = len(imm_ops)
        offsets = [op.offset for op in imm_ops]
        widths = [op.width for op in imm_ops]
        lines.extend(
            [
                "    // Disable check due to clang-tidy bug https://bugs.llvm.org/show_bug.cgi?id=32203",
                "    // NOLINTNEXTLINE(readability-braces-around-statements, bugprone-suspicious-semicolon)",
                f"    if constexpr (format == Format::{i.format.pretty.upper()}) {{",
                f"        constexpr std::array<size_t, {n}> OFFSETS{{{', '.join(str(x) for x in offsets)}}};",
                f"        constexpr std::array<size_t, {n}> WIDTHS{{{', '.join(str(x) for x in widths)}}};",
                "        return Read<OFFSETS[idx], WIDTHS[idx], is_signed>();",
                "    }",
                "",
            ]
        )
    lines.extend(
        [
            "    UNREACHABLE();",
            "}",
            "",
            "template <const BytecodeInstMode Mode>",
            "inline auto BytecodeInst<Mode>::GetImmCount() const {",
            "    Format format = GetFormat();",
            "    auto idx = 0;",
            '    ASSERT_PRINT(HasImm(format, idx), "Instruction has no imm operand");',
            "",
            "    if (!HasImm(format, idx)) {",
            "        return static_cast<size_t>(0);",
            "    }",
            "",
            "    switch (format) {",
        ]
    )
    for i in isa.insns_uniq_sort_fmts:
        n = sum(1 for op in i.operands if op.is_imm)
        if n == 0:
            continue
        lines.extend(
            [
                "",
                f"    case Format::{i.format.pretty.upper()}: {{",
                f"        return static_cast<size_t>({n});",
                "    }",
            ]
        )
    lines.extend(
        [
            "    default: {",
            "        break;",
            "    }",
            "    }",
            "",
            "    UNREACHABLE();",
            "}",
            "",
            "template<const BytecodeInstMode Mode>",
            "inline auto BytecodeInst<Mode>::GetImm64(size_t idx /* = 0 */) const {",
            "    Format format = GetFormat();",
            '    ASSERT_PRINT(HasImm(format, idx), "Instruction doesn\'t have imm operand with such index");',
            "",
            "    if (!HasImm(format, idx)) {",
            "        return static_cast<int64_t>(0);",
            "    }",
            "",
            "    switch (format) {",
        ]
    )
    for i in isa.insns_uniq_sort_fmts:
        imm_ops = [op for op in i.operands if op.is_imm]
        if not imm_ops:
            continue
        n = len(imm_ops)
        offsets = [op.offset for op in imm_ops]
        widths = [op.width for op in imm_ops]
        lines.extend(
            [
                f"    case Format::{i.format.pretty.upper()}: {{",
                f"        constexpr std::array<size_t, {n}> OFFSETS{{{', '.join(str(x) for x in offsets)}}};",
                f"        constexpr std::array<size_t, {n}> WIDTHS{{{', '.join(str(x) for x in widths)}}};",
                "        return Read64<true>(OFFSETS[idx], WIDTHS[idx]);",
                "    }",
            ]
        )
    lines.extend(
        [
            "    default: {",
            "        break;",
            "    }",
            "    }",
            "",
            "    UNREACHABLE();",
            "}",
            "",
            "template<const BytecodeInstMode Mode>",
            "inline auto BytecodeInst<Mode>::GetImmData(size_t idx /* = 0 */) const {",
            "    Format format = GetFormat();",
            '    ASSERT_PRINT(HasImm(format, idx), "Instruction doesn\'t have imm operand with such index");',
            "",
            "    if (!HasImm(format, idx)) {",
            "        return static_cast<int64_t>(0);",
            "    }",
            "",
            "    int64_t imm = 0;",
            "",
            "    switch (GetOpcode()) {",
        ]
    )
    for inst in isa.instructions:
        imm_count = 0
        lines.append(f"    case BytecodeInst<Mode>::Opcode::{inst.opcode.upper()}:")
        fmt_up = inst.format.pretty.upper()
        for op in inst.operands:
            if op.is_imm:
                if op.is_float_imm:
                    lines.extend(
                        [
                            f"        if (idx == {imm_count}) {{",
                            "            // Note: If the immediate value is a floating-point number,",
                            "            // converting it to int64_t may result in precision loss.",
                            f"            imm = static_cast<int64_t>(GetImm<BytecodeInstruction::Format::{fmt_up}, {imm_count}, true>());",
                            "        }",
                        ]
                    )
                elif op.is_signed_imm:
                    lines.extend(
                        [
                            f"        if (idx == {imm_count}) {{",
                            f"            imm = static_cast<int64_t>(GetImm<BytecodeInstruction::Format::{fmt_up}, {imm_count}, true>());",
                            "        }",
                        ]
                    )
                elif op.is_unsigned_imm:
                    lines.extend(
                        [
                            f"        if (idx == {imm_count}) {{",
                            f"            imm = static_cast<int64_t>(GetImm<BytecodeInstruction::Format::{fmt_up}, {imm_count}, false>());",
                            "        }",
                        ]
                    )
                else:
                    fail_gen(f"Incorrect imm type {op.type}")
                imm_count += 1
        lines.append("        break;")
    lines.extend(
        [
            "    default:",
            "        break;",
            "    }",
            "",
            "    return imm;",
            "}",
            "",
            "template <const BytecodeInstMode Mode>",
            "inline typename BytecodeInst<Mode>::Opcode BytecodeInst<Mode>::GetOpcode() const {",
            "    uint8_t primary = GetPrimaryOpcode();",
            f"    if (primary >= {min_pref}) {{  // NOLINT(readability-magic-numbers)",
            "        uint8_t secondary = GetSecondaryOpcode();",
            "        return static_cast<BytecodeInst::Opcode>((secondary << 8U) | primary);  // NOLINT(hicpp-signed-bitwise)",
            "    }",
            "    return static_cast<BytecodeInst::Opcode>(primary);",
            "}",
            "",
            "template <const BytecodeInstMode Mode>",
            "inline uint8_t BytecodeInst<Mode>::GetSecondaryOpcode() const {",
            f"    ASSERT(GetPrimaryOpcode() >= {min_pref});  // NOLINT(readability-magic-numbers)",
            "    return ReadByte(1);",
            "}",
            "",
            "/* static */",
            "template <const BytecodeInstMode Mode>",
            "constexpr uint8_t BytecodeInst<Mode>::GetMinPrefixOpcodeIndex() {",
            f"    return {min_pref};  // NOLINT(readability-magic-numbers)",
            "}",
            "",
            "template <const BytecodeInstMode Mode>",
            "inline bool BytecodeInst<Mode>::IsPrefixed() const {",
            f"    return GetPrimaryOpcode() >= {min_pref};  // NOLINT(readability-magic-numbers)",
            "}",
            "",
            "template <const BytecodeInstMode Mode>",
            "inline typename BytecodeInst<Mode>::Format BytecodeInst<Mode>::GetFormat() const {  // NOLINT(readability-function-size)",
            "    return GetFormat(GetOpcode());",
            "}",
            "",
            "/* static */",
            "template <const BytecodeInstMode Mode>",
            "constexpr typename BytecodeInst<Mode>::Format BytecodeInst<Mode>::GetFormat(Opcode opcode) {  // NOLINT(readability-function-size)",
            "    switch(opcode) {",
        ]
    )
    for i in isa.instructions:
        lines.append(f"    case BytecodeInst<Mode>::Opcode::{i.opcode.upper()}:")
        lines.append(
            f"        return BytecodeInst<Mode>::Format::{i.format.pretty.upper()};"
        )
    lines.extend(
        [
            "    default:",
            "        break;",
            "    }",
            "",
            "    UNREACHABLE();",
            "}",
            "",
            "// NOLINTNEXTLINE(readability-function-size)",
            "template<const BytecodeInstMode Mode> inline bool BytecodeInst<Mode>::HasFlag(Flags flag) const {",
            "    switch(GetOpcode()) {",
        ]
    )
    for i in isa.instructions:
        flag_arr = [f"Flags::{p.upper()}" for p in i.real_properties] or ["0"]
        lines.append(f"    case BytecodeInst<Mode>::Opcode::{i.opcode.upper()}:")
        lines.append(
            f"        return (({' | '.join(flag_arr)}) & flag) == flag;  // NOLINT(hicpp-signed-bitwise)"
        )
    lines.extend(
        [
            "    default:",
            "        return false;",
            "    }",
            "",
            "    UNREACHABLE();",
            "}",
            "",
            "// NOLINTNEXTLINE(readability-function-size)",
            "template<const BytecodeInstMode Mode> inline bool BytecodeInst<Mode>::IsIdMatchFlag(size_t idx, Flags flag) const {",
            "    switch(GetOpcode()) {",
        ]
    )
    for i in isa.instructions:
        ids = [
            f"Flags::{p.upper()}"
            for p in i.real_properties
            if p.upper() in ("STRING_ID", "METHOD_ID", "LITERALARRAY_ID")
        ]
        lines.append(f"    case BytecodeInst<Mode>::Opcode::{i.opcode.upper()}: {{")
        if not ids:
            lines.append("        return false;")
            lines.append("    }")
        else:
            lines.append(
                f"        constexpr std::array<Flags, {len(ids)}> ids_array {{ {', '.join(ids)} }};"
            )
            lines.append("        return ids_array[idx] == flag;")
            lines.append("    }")
    lines.extend(
        [
            "    default:",
            "        return false;",
            "    }",
            "}",
            "",
            "// NOLINTNEXTLINE(readability-function-size)",
            "template<const BytecodeInstMode Mode> inline bool BytecodeInst<Mode>::IsThrow(Exceptions exception) const {",
            "    switch(GetOpcode()) {",
        ]
    )
    for i in isa.instructions:
        exc_arr = [f"Exceptions::{p.upper()}" for p in i.exceptions] or ["0"]
        lines.append(f"    case BytecodeInst<Mode>::Opcode::{i.opcode.upper()}:")
        lines.append(
            f"        return (({' | '.join(exc_arr)}) & exception) == exception;  // NOLINT(hicpp-signed-bitwise)"
        )
    lines.extend(
        [
            "    default:",
            "        return false;",
            "    }",
            "",
            "    UNREACHABLE();",
            "}",
            "",
            "// NOLINTNEXTLINE(readability-function-size)",
            "template<const BytecodeInstMode Mode> inline bool BytecodeInst<Mode>::CanThrow() const {",
            "    switch(GetOpcode()) {",
        ]
    )
    for i in isa.instructions:
        can_t = "true" if i.exceptions != ["x_none"] else "false"
        lines.append(f"    case BytecodeInst<Mode>::Opcode::{i.opcode.upper()}:")
        lines.append(f"        return {can_t};")
    lines.extend(
        [
            "    default:",
            "        return false;",
            "    }",
            "",
            "    UNREACHABLE();",
            "}",
            "",
            "// NOLINTNEXTLINE(readability-function-size)",
            "template<const BytecodeInstMode Mode> std::ostream& operator<<(std::ostream& os, const BytecodeInst<Mode>& inst) {",
            "    switch(inst.GetOpcode()) {",
        ]
    )
    for inst in isa.instructions:
        imm_c = 0
        reg_c = 0
        id_c = 0
        fmt_up = inst.format.pretty.upper()
        lines.append(f"    case BytecodeInst<Mode>::Opcode::{inst.opcode.upper()}:")
        lines.append(f'        os << "{inst.mnemonic}";')
        sep = " "
        for op in inst.operands:
            if op.is_imm:
                if op.is_float_imm:
                    op_str = f'"{sep}" << bit_cast<double>(inst.template GetImm<BytecodeInst<Mode>::Format::{fmt_up}, {imm_c}, true>())'
                elif op.is_unsigned_imm:
                    op_str = f'"{sep}" << inst.template GetImm<BytecodeInst<Mode>::Format::{fmt_up}, {imm_c}, false>()'
                elif op.is_signed_imm:
                    op_str = f'"{sep}" << inst.template GetImm<BytecodeInst<Mode>::Format::{fmt_up}, {imm_c}, true>()'
                else:
                    fail_gen(f"Incorrect imm type {op.type}")
                imm_c += 1
            elif op.is_reg:
                op_str = f'"{sep}v" << inst.template GetVReg<BytecodeInst<Mode>::Format::{fmt_up}, {reg_c}>()'
                reg_c += 1
            elif op.is_id:
                op_str = f'"{sep}id" << inst.template GetId<BytecodeInst<Mode>::Format::{fmt_up}, {id_c}>()'
                id_c += 1
            else:
                continue
            lines.append(f"        os << {op_str};")
            sep = ", "
        lines.append("        break;")
    lines.extend(
        [
            "    }",
            "    return os;",
            "}",
            "",
            "template<const BytecodeInstMode Mode> // NOLINTNEXTLINE(readability-function-size)",
            "std::ostream& operator<<(std::ostream& os, const typename BytecodeInst<Mode>::Opcode& op)",
            "{",
            "    switch(op) {",
        ]
    )
    for inst in isa.instructions:
        lines.extend(
            [
                f"    case BytecodeInst<Mode>::Opcode::{inst.opcode.upper()}:",
                f'        os << "{inst.opcode.upper()}";',
                "        break;",
            ]
        )
    lines.extend(
        [
            "    default:",
            '        os << "(unknown opcode:) " << static_cast<uint16_t>(op);',
            "        break;",
            "",
            "    }",
            "    return os;",
            "}",
            "",
            "template <const BytecodeInstMode Mode>",
            "inline bool BytecodeInst<Mode>::IsPrimaryOpcodeValid() const",
            "{",
            "    auto opcode = GetPrimaryOpcode();",
            "    // NOLINTNEXTLINE(readability-magic-numbers)",
            f"    if (((opcode >= {inv_np_lo}) &&",
            "        // NOLINTNEXTLINE(readability-magic-numbers)",
            f"        (opcode <= {inv_np_hi})) ||",
            "        // NOLINTNEXTLINE(readability-magic-numbers)",
            f"        ((opcode >= {inv_pf_lo}) &&",
            "        // NOLINTNEXTLINE(readability-magic-numbers)",
            f"        (opcode <= {inv_pf_hi}))) {{",
            "        // NOLINTNEXTLINE(readability-simplify-boolean-expr)",
            "        return false;",
            "    }",
            "    return true;",
            "}",
            "",
            "// NOLINTNEXTLINE(readability-function-size)",
            "template<const BytecodeInstMode Mode> inline size_t BytecodeInst<Mode>::GetLiteralIndex() const {",
            "    switch(GetOpcode()) {",
        ]
    )
    for i in isa.instructions:
        count = -1
        for p in i.real_properties:
            fu = p.upper()
            if fu in ("STRING_ID", "METHOD_ID", "LITERALARRAY_ID"):
                count += 1
            if fu == "LITERALARRAY_ID":
                break
        lines.extend(
            [
                f"    case BytecodeInst<Mode>::Opcode::{i.opcode.upper()}:",
                f"        return {count};",
                "        break;",
            ]
        )
    lines.extend(
        [
            "    default:",
            "        return -1;",
            "        break;",
            "    }",
            "}",
            "",
            "template<const BytecodeInstMode Mode>",
            "inline bool BytecodeInst<Mode>::IsJumpInstruction() const {",
            "    switch(GetOpcode()) {",
        ]
    )
    for i in isa.instructions:
        if i.is_jump:
            lines.append(f"    case BytecodeInst<Mode>::Opcode::{i.opcode.upper()}:")
            lines.append("        return true;")
    lines.extend(
        [
            "    default:",
            "        return false;",
            "    }",
            "",
            "    UNREACHABLE();",
            "}",
            "",
            "template<const BytecodeInstMode Mode>",
            "inline bool BytecodeInst<Mode>::IsRangeInstruction() const {",
            "    switch (GetOpcode()) {",
        ]
    )
    for i in isa.instructions:
        if i.is_range_instruction:
            lines.append(f"    case BytecodeInst<Mode>::Opcode::{i.opcode.upper()}:")
            lines.append("        return true;")
    lines.extend(
        [
            "    default:",
            "        return false;",
            "    }",
            "    UNREACHABLE();",
            "}",
            "",
            "template <const BytecodeInstMode Mode>",
            "inline std::optional<uint64_t> BytecodeInst<Mode>::GetLastVReg() const {",
            "    Format format = GetFormat();",
            '    ASSERT_PRINT(HasVReg(format, 0), "Instruction doesn\'t have VReg operand with such index");',
            "",
            "    if (!HasVReg(format, 0)) {",
            "        return std::nullopt;",
            "    }",
            "",
            "    switch (format) {",
        ]
    )
    for i in isa.insns_uniq_sort_fmts:
        n = sum(1 for op in i.operands if op.is_reg)
        if n == 0:
            continue
        fmt_up = i.format.pretty.upper()
        lines.extend(
            [
                f"    case Format::{fmt_up}: {{",
                f"        return GetVReg<BytecodeInstruction::Format::{fmt_up}, {n - 1}>();",
                "    }",
            ]
        )
    lines.extend(
        [
            "    default: {",
            "        break;",
            "    }",
            "    }",
            "",
            "    UNREACHABLE();",
            "}",
            "",
            "template <const BytecodeInstMode Mode>",
            "inline std::optional<uint64_t> BytecodeInst<Mode>::GetRangeInsLastRegIdx() const {",
            "    // For the range instruction, where A stores the number of registers",
            "    // The actual register index needs to handle 2 cases: B~B+A-1 / B~B+A",
            "    // range_0 is B~B+A-1",
            "    // range_1 is B~B+A",
            "    size_t count = GetImmCount();",
            "    if (count == 0) {",
            "        return std::nullopt;",
            "    }",
            "    int64_t range_reg_num = GetImmData(count - 1);",
            "    switch (GetOpcode()) {",
        ]
    )
    for i in isa.instructions:
        if i.is_range_0:
            lines.extend(
                [
                    f"    case BytecodeInst<Mode>::Opcode::{i.opcode.upper()}:",
                    "        if (range_reg_num > 0) {",
                    "            return SafeAdd(GetLastVReg().value(), range_reg_num - 1);",
                    "        }",
                    "        return GetLastVReg();",
                ]
            )
        if i.is_range_1:
            lines.extend(
                [
                    f"    case BytecodeInst<Mode>::Opcode::{i.opcode.upper()}:",
                    "        return SafeAdd(GetLastVReg().value(), range_reg_num);",
                ]
            )
    lines.extend(
        [
            "    default:",
            "        return std::nullopt;",
            "    }",
            "    UNREACHABLE();",
            "}",
            "",
            "template<const BytecodeInstMode Mode>",
            "inline bool BytecodeInst<Mode>::IsReturnOrThrowInstruction() const {",
            "    switch (GetOpcode()) {",
        ]
    )
    for i in isa.instructions:
        if i.is_return_instruction or i.is_unconditional_throw_instruction:
            lines.append(f"    case BytecodeInst<Mode>::Opcode::{i.opcode.upper()}:")
            lines.append("        return true;")
    lines.extend(
        [
            "    default:",
            "        return false;",
            "    }",
            "    UNREACHABLE();",
            "}",
        ]
    )
    # Note: bytecode_instruction-inl_gen.h.erb has no trailing newline at EOF!
    return "\n".join(lines)


def gen_isa_bridge_emit_dispatch_h(isa: PandaIsaModel) -> str:
    c_ranges = {
        "uint8_t": ("0", "0xff"),
        "uint16_t": ("0", "0xffff"),
        "uint32_t": ("0", "0xffffffffLL"),
        "int8_t": ("-0x80", "0x7f"),
        "int16_t": ("-0x8000", "0x7fff"),
        "int32_t": ("(-0x7fffffff-1)", "0x7fffffff"),
    }
    lines = [
        "// Autogenerated file -- DO NOT EDIT!",
        "// Dispatch switch for isa_emitter_emit(): maps opcode to BytecodeEmitter method.",
        "",
        "",
        "switch (static_cast<Inst::Opcode>(opcode)) {",
    ]
    for group in isa.mnemonic_groups.values():
        first = group[0]
        is_jump = first.is_jump
        sig = compute_emitter_signature(group, is_jump)
        call_args = [
            f"e->labels[static_cast<uint32_t>(args[{idx}])]"
            if o.c_type == "const Label &"
            else f"static_cast<{o.c_type}>(args[{idx}])"
            for idx, o in enumerate(sig)
        ]
        for insn in group:
            lines.append(f"case Inst::Opcode::{insn.opcode.upper()}:")
        if is_jump:
            lines.append(
                f"    if (num_args < {len(sig)}) return ISA_EMIT_TOO_FEW_ARGS;"
            )
            for idx, o in enumerate(sig):
                if o.c_type == "const Label &":
                    continue
                r = c_ranges.get(o.c_type)
                if r:
                    lines.append(
                        f"    if (args[{idx}] < {r[0]} || args[{idx}] > {r[1]}) return ISA_EMIT_OPERAND_OUT_OF_RANGE;"
                    )
            last_i = len(sig) - 1
            lines.append(f"    if (args[{last_i}] < 0 ||")
            lines.append(
                f"        static_cast<size_t>(args[{last_i}]) >= e->labels.size()) return ISA_EMIT_INVALID_LABEL;"
            )
        elif sig:
            lines.append(
                f"    if (num_args < {len(sig)}) return ISA_EMIT_TOO_FEW_ARGS;"
            )
            for idx, o in enumerate(sig):
                r = c_ranges.get(o.c_type)
                if r:
                    lines.append(
                        f"    if (args[{idx}] < {r[0]} || args[{idx}] > {r[1]}) return ISA_EMIT_OPERAND_OUT_OF_RANGE;"
                    )
        lines.append(
            f"    e->emitter.{first.emitter_name}({', '.join(call_args)});"
        )
        lines.append("    return ISA_EMIT_OK;")
    lines.extend(["default:", "    return ISA_EMIT_UNKNOWN_OPCODE;", "}", ""])
    return "\n".join(lines)


def gen_isa_bridge_valid_opcode_h(isa: PandaIsaModel) -> str:
    lines = [
        "// Autogenerated file -- DO NOT EDIT!",
        "// Opcode validity check, generated from isa.yaml (audited fix: decode must",
        "// return an error on unassigned opcodes instead of aborting in GetFormat).",
        "",
        "/* Returns 1 if `opcode` is assigned in the vendored ISA table, else 0. */",
        "static int isa_opcode_is_valid(uint16_t opcode) {",
        "    switch (opcode) {",
    ]
    for insn in isa.instructions:
        lines.append(f"    case {insn.opcode_idx}:")
    lines.extend(
        [
            "        return 1;",
            "    default:",
            "        return 0;",
            "    }",
            "}",
            "",
        ]
    )
    return "\n".join(lines)


def gen_isa_oracle_decode_rs(isa: PandaIsaModel) -> str:
    lines = [
        "// Autogenerated file -- DO NOT EDIT!",
        "// Generated from isa.yaml via scripts/panda_codegen.py (`scripts/vendor-gen.py`).",
        "",
        "/// Decode a single instruction from raw bytes via C FFI (`erek_abc_isa_sys`),",
        "/// retained exclusively as the differential test oracle against",
        "/// [`erek_abc::isa::Bytecode::decode_modern`].",
        "///",
        "/// # Safety",
        "///",
        "/// `ptr` must point to at least `isa_get_size_by_opcode(opcode)` readable",
        "/// bytes, and `opcode` must have been obtained from `isa_get_opcode(ptr)`.",
        "pub unsafe fn oracle_decode_one(",
        "    ptr: *const u8,",
        "    opcode: u16,",
        ") -> Option<(erek_abc::isa::Bytecode, Option<i64>)> {",
        "    use erek_abc::isa::{Bytecode, EntityId, Imm, Label, Reg};",
        "    match opcode as u32 {",
    ]
    for mnemonic, group in isa.mnemonic_groups.items():
        vname = mnemonic_to_camel(mnemonic)
        is_jump = group[0].is_jump
        ops = group[0].operands
        opc_lits = " | ".join(str(i.opcode_idx) for i in group)
        lines.append(f"        {opc_lits} => {{")
        if not ops:
            lines.append("            let _ = ptr;")
            lines.append(f"            Some((Bytecode::{vname}, None))")
        else:
            t_idx = {"reg": 0, "imm": 0, "id": 0}
            field_exprs: List[str] = []
            raw_imm_expr: Optional[str] = None
            for op in ops:
                kind = "reg" if op.is_reg else ("imm" if op.is_imm else "id")
                tidx = t_idx[kind]
                t_idx[kind] += 1
                if is_jump and op.is_imm:
                    raw_imm_expr = (
                        f"unsafe {{ erek_abc_isa_sys::isa_get_imm64(ptr, {tidx}) }}"
                    )
                    field_exprs.append("Label(0)")
                elif op.is_reg:
                    field_exprs.append(
                        f"Reg(unsafe {{ erek_abc_isa_sys::isa_get_vreg(ptr, {tidx}) }} as u16)"
                    )
                elif op.is_id:
                    field_exprs.append(
                        f"EntityId(unsafe {{ erek_abc_isa_sys::isa_get_id(ptr, {tidx}) }})"
                    )
                else:
                    field_exprs.append(
                        f"Imm(unsafe {{ erek_abc_isa_sys::isa_get_imm_data(ptr, {tidx}) }})"
                    )
            if is_jump and raw_imm_expr is not None:
                lines.append(f"            let raw_imm = {raw_imm_expr};")
                lines.append(
                    f"            Some((Bytecode::{vname}({', '.join(field_exprs)}), Some(raw_imm)))"
                )
            else:
                lines.append(
                    f"            Some((Bytecode::{vname}({', '.join(field_exprs)}), None))"
                )
        lines.append("        }")
    lines.extend(["        _ => None,", "    }", "}", ""])
    return "\n".join(lines)


def gen_insn_ctor_rs(isa: PandaIsaModel) -> str:
    sorted_groups = sorted(isa.mnemonic_groups.items(), key=lambda kv: kv[0])
    lines = [
        "// Autogenerated file -- DO NOT EDIT!",
        "// Generated from isa.yaml via scripts/panda_codegen.py (`scripts/vendor-gen.py`).",
        "",
        "/// Every pandasm mnemonic the ISA knows (sorted), for the parser's",
        "/// instruction-spec table.",
        "pub(crate) const MNEMONICS: &[&str] = &[",
    ]
    for mnemonic, _ in sorted_groups:
        lines.append(f'    "{mnemonic}",')
    lines.extend(
        [
            "];",
            "",
            "/// A zero-valued instruction of the given mnemonic (operand introspection).",
            "pub(crate) fn dummy(mnemonic: &str) -> Option<Bytecode> {",
            "    Some(match mnemonic {",
        ]
    )
    for mnemonic, group in sorted_groups:
        vname = mnemonic_to_camel(mnemonic)
        is_jump = group[0].is_jump
        zero_args = [
            "Label(0)"
            if (is_jump and op.is_imm)
            else ("Reg(0)" if op.is_reg else ("EntityId(0)" if op.is_id else "Imm(0)"))
            for op in group[0].operands
        ]
        lines.append(
            f'        "{mnemonic}" => insn::{vname}::new({", ".join(zero_args)}),'
        )
    lines.extend(
        [
            "        _ => return None,",
            "    })",
            "}",
            "",
            "/// Construct a [`Bytecode`] instruction from a pandasm mnemonic and parsed",
            "/// raw operands, validating operand count and kinds.",
            "pub(crate) fn construct(mnemonic: &str, ops: &[RawOperand]) -> Option<Bytecode> {",
            "    Some(match mnemonic {",
        ]
    )
    for mnemonic, group in sorted_groups:
        vname = mnemonic_to_camel(mnemonic)
        is_jump = group[0].is_jump
        ins_ops = group[0].operands
        if not ins_ops:
            lines.append(
                f'        "{mnemonic}" if ops.is_empty() => insn::{vname}::new(),'
            )
        else:
            pats: List[str] = []
            ctor_args: List[str] = []
            for idx, op in enumerate(ins_ops):
                vn = f"a{idx}"
                if is_jump and op.is_imm:
                    pats.append(f"L({vn})")
                    ctor_args.append(f"Label({vn})")
                elif op.is_reg:
                    pats.append(f"R({vn})")
                    ctor_args.append(f"Reg({vn})")
                elif op.is_id:
                    pats.append(f"E({vn})")
                    ctor_args.append(f"EntityId({vn})")
                else:
                    pats.append(f"I({vn})")
                    ctor_args.append(f"Imm({vn})")
            lines.extend(
                [
                    f'        "{mnemonic}" => {{',
                    f"            let [{', '.join(pats)}] = *ops else {{ return None }};",
                    f"            insn::{vname}::new({', '.join(ctor_args)})",
                    "        }",
                ]
            )
    lines.extend(["        _ => return None,", "    })", "}", ""])
    return "\n".join(lines)


INVERT_JUMP_MNEMONIC: Dict[str, str] = {
    "jeqz": "jnez",
    "jnez": "jeqz",
    "jstricteqz": "jnstricteqz",
    "jnstricteqz": "jstricteqz",
    "jeqnull": "jnenull",
    "jnenull": "jeqnull",
    "jstricteqnull": "jnstricteqnull",
    "jnstricteqnull": "jstricteqnull",
    "jequndefined": "jneundefined",
    "jneundefined": "jequndefined",
    "jstrictequndefined": "jnstrictequndefined",
    "jnstrictequndefined": "jstrictequndefined",
    "jeq": "jne",
    "jne": "jeq",
    "jstricteq": "jnstricteq",
    "jnstricteq": "jstricteq",
    "jlt": "jge",
    "jge": "jlt",
    "jgt": "jle",
    "jle": "jgt",
    "jltz": "jgez",
    "jgez": "jltz",
    "jgtz": "jlez",
    "jlez": "jgtz",
}


def decode_raw_bits_expr_rs(op: IsaOperand) -> str:
    off = op.offset
    w = op.width
    byte_off = off // 8
    bit_off = off % 8
    if w == 4:
        if bit_off not in (0, 4):
            fail_gen(f"bad 4-bit offset {off}")
        return (
            f"b[{byte_off}] & 0x0f"
            if bit_off == 0
            else f"(b[{byte_off}] >> 4) & 0x0f"
        )
    if bit_off != 0:
        fail_gen(f"unaligned {w}-bit offset {off}")
    if w == 8:
        return f"b[{byte_off}]"
    if w == 16:
        return f"u16::from_le_bytes([b[{byte_off}], b[{byte_off + 1}]])"
    if w == 32:
        return f"u32::from_le_bytes([b[{byte_off}], b[{byte_off + 1}], b[{byte_off + 2}], b[{byte_off + 3}]])"
    if w == 64:
        return (
            f"u64::from_le_bytes([b[{byte_off}], b[{byte_off + 1}], b[{byte_off + 2}], b[{byte_off + 3}], "
            f"b[{byte_off + 4}], b[{byte_off + 5}], b[{byte_off + 6}], b[{byte_off + 7}]])"
        )
    fail_gen(f"unsupported operand width {w}")


def decode_operand_expr_rs(op: IsaOperand, is_jump: bool) -> str:
    raw = decode_raw_bits_expr_rs(op)
    w = op.width
    if is_jump and op.is_imm:
        if w == 4:
            return f"((((({raw}) as i8) << 4) >> 4) as i64)"[1:-1]
        if w in (8, 16, 32):
            return f"(({raw}) as i{w}) as i64"
        fail_gen(f"unsupported jump imm width {w}")
    if op.is_reg:
        return f"Reg(({raw}) as u16)"
    if op.is_id:
        return f"EntityId(({raw}) as u32)"
    if op.is_signed_imm or op.is_float_imm:
        if w == 4:
            return f"Imm(((((({raw}) as i8) << 4) >> 4) as i64))".replace(
                "(((((", "(((("
            ).replace(")) as i64))", ") as i64)")
        if w in (8, 16, 32):
            return f"Imm((({raw}) as i{w}) as i64)"
        if w == 64:
            return f"Imm(({raw}) as i64)"
        fail_gen(f"unsupported signed/float imm width {w}")
    if op.is_unsigned_imm:
        return f"Imm(({raw}) as i64)"
    fail_gen(f"unknown operand category {op.name}:{op.type}")


def operand_fits_cond_rs(var_expr: str, op: IsaOperand, width: int) -> Optional[str]:
    if op.is_reg:
        return None if width >= 16 else f"{var_expr}.0 <= {(1 << width) - 1}"
    if op.is_id:
        return None if width >= 32 else f"{var_expr}.0 <= {(1 << width) - 1}"
    if op.is_unsigned_imm:
        return (
            None
            if width >= 64
            else f"{var_expr}.0 >= 0 && {var_expr}.0 <= {(1 << width) - 1}"
        )
    if op.is_signed_imm:
        if width >= 64:
            return None
        min_v = -(1 << (width - 1))
        max_v = (1 << (width - 1)) - 1
        return f"{var_expr}.0 >= {min_v} && {var_expr}.0 <= {max_v}"
    if op.is_float_imm:
        if width >= 64:
            return None
        if width == 32:
            return f"{var_expr}.0 >= i32::MIN as i64 && {var_expr}.0 <= i32::MAX as i64"
        fail_gen(f"unsupported float imm width {width}")
    fail_gen(f"unknown operand kind {op.name}")


def pack_operand_stmt_rs(buf_ident: str, var_expr: str, op: IsaOperand) -> str:
    off = op.offset
    w = op.width
    byte_off = off // 8
    bit_off = off % 8
    raw_val = f"{var_expr}.0"
    if w == 4:
        if bit_off not in (0, 4):
            fail_gen(f"bad 4-bit offset {off}")
        shift_part = (
            f"({raw_val} as u8) & 0x0f"
            if bit_off == 0
            else f"(({raw_val} as u8) & 0x0f) << 4"
        )
        return f"{buf_ident}[{byte_off}] |= {shift_part};"
    if bit_off != 0:
        fail_gen(f"unaligned {w}-bit offset {off}")
    if w == 8:
        return f"{buf_ident}[{byte_off}] = {raw_val} as u8;"
    if w in (16, 32, 64):
        bsize = w // 8
        return f"{buf_ident}[{byte_off}..{byte_off + bsize}].copy_from_slice(&({raw_val} as u{w}).to_le_bytes());"
    fail_gen(f"unsupported pack width {w}")


def entity_kind_variant_rs(name: str) -> str:
    return "".join(p.capitalize() for p in name.split("_"))


def gen_bytecode_rs(isa: PandaIsaModel) -> str:
    prop_bit_by_tag = {f["tag"]: (1 << i) for i, f in enumerate(isa.properties)}
    exc_bit_by_tag = {f["tag"]: (1 << i) for i, f in enumerate(isa.exceptions)}

    for mnemonic, group in isa.mnemonic_groups.items():
        first = group[0]
        for ins in group:
            if ins.real_properties != first.real_properties:
                fail_gen(f"Inconsistent properties in {mnemonic}")
            if ins.exceptions != first.exceptions:
                fail_gen(f"Inconsistent exceptions in {mnemonic}")
            if ins.is_range_instruction != first.is_range_instruction:
                fail_gen(f"Inconsistent range in {mnemonic}")
            if (
                ins.is_return_instruction or ins.is_unconditional_throw_instruction
            ) != (
                first.is_return_instruction or first.is_unconditional_throw_instruction
            ):
                fail_gen(f"Inconsistent ret/throw in {mnemonic}")

    max_operands = max(
        (len(g[0].operands) for g in isa.mnemonic_groups.values()), default=1
    )
    max_id_operands = max(
        max(
            (
                sum(1 for op in g[0].operands if op.is_id)
                for g in isa.mnemonic_groups.values()
            ),
            default=1,
        ),
        1,
    )
    min_prefix_opcode = min(p.opcode_idx for p in isa.prefixes)

    jmp_imm32_insn = next(
        (
            i
            for i in isa.mnemonic_groups["jmp"]
            if i.operands[0].width == 32 and not i.format.prefixed
        ),
        None,
    )
    if jmp_imm32_insn is None:
        fail_gen("Missing jmp imm32 instruction in isa.yaml")
    nop_insn = isa.mnemonic_groups["nop"][0]
    if nop_insn.format.prefixed:
        fail_gen("Missing unprefixed nop instruction in isa.yaml")

    lines = [
        "// Autogenerated file -- DO NOT EDIT!",
        "// Generated from isa.yaml via scripts/panda_codegen.py (`scripts/vendor-gen.py`).",
        "",
        "// ============================================================================",
        "// Operand types",
        "// ============================================================================",
        "",
        "/// Virtual register operand (field width: 4/8/16 bit).",
        "#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]",
        "pub struct Reg(pub u16);",
        "",
        "impl std::fmt::Display for Reg {",
        "    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {",
        '        write!(f, "v{}", self.0)',
        "    }",
        "}",
        "",
        "/// Immediate operand (signed 64-bit to cover all widths).",
        "#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]",
        "pub struct Imm(pub i64);",
        "",
        "impl std::fmt::Display for Imm {",
        "    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {",
        '        write!(f, "{}", self.0)',
        "    }",
        "}",
        "",
        "/// Constant pool entity ID (method_id / string_id / literalarray_id / etc.).",
        "#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]",
        "pub struct EntityId(pub u32);",
        "",
        "impl std::fmt::Display for EntityId {",
        "    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {",
        '        write!(f, "{}", self.0)',
        "    }",
        "}",
        "",
        "/// Instruction index handle for jump targets.",
        "///",
        "/// In decoded bytecode, the inner value is the index of the target",
        "/// instruction in the returned slice. When constructing instructions",
        "/// for encoding, the inner value is the target instruction index in",
        "/// the input slice.",
        "#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]",
        "pub struct Label(pub u32);",
        "",
        "impl std::fmt::Display for Label {",
        "    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {",
        '        write!(f, "label_{}", self.0)',
        "    }",
        "}",
        "",
        "// ============================================================================",
        "// Property flags",
        "// ============================================================================",
        "",
        "bitflags::bitflags! {",
        "    /// Property flags for [`Bytecode::has_flag`].",
        "    ///",
        "    /// Values match the C++ `BytecodeInstruction::Flags` enum generated from `isa.yaml`.",
        "    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]",
        "    pub struct BytecodeFlags: u32 {",
    ]
    for idx, f in enumerate(isa.properties):
        lines.append(f"        const {f['tag'].upper()} = 0x{1 << idx:x};")
    lines.extend(
        [
            "    }",
            "}",
            "",
            "// ============================================================================",
            "// Exception types",
            "// ============================================================================",
            "",
            "bitflags::bitflags! {",
            "    /// Exception type masks for [`Bytecode::is_throw_ex`].",
            "    ///",
            "    /// Values match the C++ `Exceptions` enum generated from `isa.yaml`.",
            "    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]",
            "    pub struct ExceptionType: u32 {",
        ]
    )
    for idx, f in enumerate(isa.exceptions):
        lines.append(f"        const {f['tag'].upper()} = 0x{1 << idx:x};")
    lines.extend(
        [
            "    }",
            "}",
            "",
            "// ============================================================================",
            "// Bytecode enum & pure-Rust ISA codec tables",
            "// ============================================================================",
            "",
            "/// Minimum primary byte value that introduces a 2-byte prefixed opcode.",
            f"pub const MIN_PREFIX_OPCODE: u8 = {min_prefix_opcode};",
            "",
            "/// Opcode byte for unconditional 32-bit jump (`jmp imm32`).",
            f"pub const JMP_IMM32_OPCODE: u8 = 0x{jmp_imm32_insn.opcode_idx:02x};",
            "",
            "/// Opcode byte for 1-byte `nop` instruction.",
            f"pub const NOP_OPCODE: u8 = 0x{nop_insn.opcode_idx:02x};",
            "",
            "/// Role of an entity operand, taken from the vendored ISA signatures.",
            "#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]",
            "pub enum EntityKind {",
        ]
    )
    seen_ek: List[str] = []
    for insn in isa.instructions:
        for op in insn.operands:
            if op.is_id and op.name not in seen_ek:
                seen_ek.append(op.name)
    for ek in seen_ek:
        lines.append(f"    {entity_kind_variant_rs(ek)},")
    lines.extend(
        [
            "}",
            "",
            "/// One decoded operand with its ISA signature role.",
            "///",
            "/// Produced by [`Bytecode::operands`]; unlike [`Bytecode::entity_operands`]",
            "/// this retains every operand (registers, immediates, entities, jump labels)",
            "/// in signature order — the canonical view used by the pandasm cross-check.",
            "#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]",
            "pub enum Operand {",
            "    /// Virtual register (frame slot index; arguments start at `num_vregs`).",
            "    Reg(u16),",
            "    /// Plain immediate (float immediates carry the raw value bits).",
            "    Imm(i64),",
            "    /// Constant-pool entity reference (raw encoded index + role).",
            "    Entity(EntityKind, u32),",
            "    /// Jump target instruction index within the decoded method body.",
            "    Label(u32),",
            "}",
            "",
            "/// Pure-Rust single-instruction decode failure reason.",
            "#[derive(Clone, Copy, Debug, PartialEq, Eq)]",
            "pub enum ModernDecodeFault {",
            "    /// Unassigned primary or prefixed opcode.",
            "    InvalidOpcode,",
            "    /// Input slice ends before the full opcode or operand payload.",
            "    Truncated,",
            "}",
            "",
            "/// Pure-Rust entity-ID slot lookup failure reason.",
            "#[derive(Clone, Copy, Debug, PartialEq, Eq)]",
            "pub enum ModernEntitySlotFault {",
            "    /// Empty slice, unassigned opcode, or truncated instruction bytes.",
            "    InvalidInstruction,",
            "    /// Instruction has no entity-ID operand at the requested ordinal.",
            "    MissingOperand,",
            "}",
            "",
            "/// Wide-displacement (`> i16`) encoding strategy for a jump mnemonic.",
            "#[derive(Clone, Copy, Debug, PartialEq, Eq)]",
            "pub enum WideJumpKind {",
            "    /// Direct 5-byte `op_imm32 rel32` instruction (`jmp`, `jeqz`, `jnez`).",
            "    NativeImm32(u8),",
            "    /// 7-byte trampoline: `inv_op_imm8 +7; jmp_imm32 (target - (pc + 2))`.",
            "    InvertImm8(u8),",
            "    /// 8-byte trampoline: `inv_op_v8_imm8 reg, +8; jmp_imm32 (target - (pc + 3))`.",
            "    InvertV8Imm8(u8),",
            "}",
            "",
            "/// Pure-Rust jump encoding metadata extracted from a [`Bytecode`] jump variant.",
            "#[derive(Clone, Copy, Debug, PartialEq, Eq)]",
            "pub struct JumpEncodeMeta {",
            "    /// Target instruction index in the input slice.",
            "    pub target: Label,",
            "    /// Optional 8-bit register operand (`jeq`, `jne`, `jstricteq`, `jnstricteq`).",
            "    pub reg: Option<u8>,",
            "    /// Primary opcode for the 8-bit displacement form (`2` bytes without `reg`, `3` bytes with `reg`).",
            "    pub op_imm8: u8,",
            "    /// Primary opcode for the 16-bit displacement form (`3` bytes without `reg`, `4` bytes with `reg`).",
            "    pub op_imm16: u8,",
            "    /// Strategy when displacement exceeds `i16::MIN..=i16::MAX`.",
            "    pub wide: WideJumpKind,",
            "}",
            "",
            "/// Pure-Rust pre-encoded instruction classification for linear branch relaxation.",
            "#[derive(Clone, Copy, Debug, PartialEq, Eq)]",
            "pub enum EncodeInsnKind {",
            "    /// Non-jump instruction pre-packed in its minimal legal format (`len <= 16`).",
            "    Fixed {",
            "        bytes: [u8; 16],",
            "        len: u8,",
            "    },",
            "    /// Jump instruction whose byte width (`2..=8`) is resolved during branch relaxation.",
            "    Jump(JumpEncodeMeta),",
            "}",
            "",
            "/// Decoded ArkCompiler bytecode instruction.",
            "///",
            "/// Each variant represents a mnemonic (e.g. `Mov` merges `MOV_V4_V4`,",
            "/// `MOV_V8_V8`, `MOV_V16_V16`). Operands are stored as decoded typed fields.",
            "#[derive(Clone, Copy, PartialEq, Eq, Hash)]",
            "pub enum Bytecode {",
        ]
    )
    for mnemonic, group in isa.mnemonic_groups.items():
        vname = mnemonic_to_camel(mnemonic)
        is_jump = group[0].is_jump
        ops = group[0].operands
        fields = [
            "Label"
            if (is_jump and op.is_imm)
            else ("Reg" if op.is_reg else ("EntityId" if op.is_id else "Imm"))
            for op in ops
        ]
        opcodes_hex = "/".join(f"0x{i.opcode_idx:04x}" for i in group)
        lines.append(f"    /// `{mnemonic}` (opcodes: {opcodes_hex})")
        if not fields:
            lines.append(f"    {vname},")
        else:
            lines.append(f"    {vname}({', '.join(fields)}),")
    lines.extend(
        [
            "}",
            "",
            "// ============================================================================",
            "// Bytecode methods",
            "// ============================================================================",
            "",
            "impl Bytecode {",
            "    /// Maximum number of explicit operands carried by any ISA instruction.",
            f"    pub const MAX_OPERANDS: usize = {max_operands};",
            "",
            "    /// Maximum number of entity-ID operands carried by any ISA instruction.",
            f"    pub const MAX_ENTITY_OPERANDS: usize = {max_id_operands};",
            "",
            "    /// Stack-allocated entity operands in signature order (`(items, len)`),",
            "    /// avoiding heap allocation in hot loops.",
            "    #[inline]",
            "    pub const fn entity_operands_inline(",
            "        &self,",
            "    ) -> ([(EntityKind, EntityId); Self::MAX_ENTITY_OPERANDS], usize) {",
            "        let dummy = (EntityKind::MethodId, EntityId(0));",
            "        let mut out = [dummy; Self::MAX_ENTITY_OPERANDS];",
            "        match *self {",
        ]
    )
    for mnemonic, group in isa.mnemonic_groups.items():
        ops = group[0].operands
        id_pairs = [(op, idx) for idx, op in enumerate(ops) if op.is_id]
        if not id_pairs:
            continue
        pats = [f"id{idx}" if op.is_id else "_" for idx, op in enumerate(ops)]
        lines.append(
            f"            Bytecode::{mnemonic_to_camel(mnemonic)}({', '.join(pats)}) => {{"
        )
        for slot_i, (op, orig_i) in enumerate(id_pairs):
            lines.append(
                f"                out[{slot_i}] = (EntityKind::{entity_kind_variant_rs(op.name)}, id{orig_i});"
            )
        lines.append(f"                (out, {len(id_pairs)})")
        lines.append("            }")
    lines.extend(
        [
            "            _ => (out, 0),",
            "        }",
            "    }",
            "",
            "    /// Entity operands in signature order, retaining their individual roles.",
            "    /// Values are raw encoded operands, not resolved file offsets.",
            "    pub fn entity_operands(&self) -> Vec<(EntityKind, EntityId)> {",
            "        let (arr, n) = self.entity_operands_inline();",
            "        arr[..n].to_vec()",
            "    }",
            "",
            "    /// Stack-allocated operands in ISA signature order (`(items, len)`),",
            "    /// avoiding heap allocation in hot loops.",
            "    #[inline]",
            "    pub const fn operands_inline(&self) -> ([Operand; Self::MAX_OPERANDS], usize) {",
            "        let mut out = [Operand::Imm(0); Self::MAX_OPERANDS];",
            "        match *self {",
        ]
    )
    for mnemonic, group in isa.mnemonic_groups.items():
        vname = mnemonic_to_camel(mnemonic)
        is_jump = group[0].is_jump
        ops = group[0].operands
        if not ops:
            continue
        pats = [f"a{idx}" for idx in range(len(ops))]
        lines.append(f"            Bytecode::{vname}({', '.join(pats)}) => {{")
        for idx, op in enumerate(ops):
            if is_jump and op.is_imm:
                expr = f"Operand::Label(a{idx}.0)"
            elif op.is_reg:
                expr = f"Operand::Reg(a{idx}.0)"
            elif op.is_id:
                expr = f"Operand::Entity(EntityKind::{entity_kind_variant_rs(op.name)}, a{idx}.0)"
            else:
                expr = f"Operand::Imm(a{idx}.0)"
            lines.append(f"                out[{idx}] = {expr};")
        lines.append(f"                (out, {len(ops)})")
        lines.append("            }")
    lines.extend(
        [
            "            _ => (out, 0),",
            "        }",
            "    }",
            "",
            "    /// All operands in ISA signature order, retaining per-operand roles.",
            "    pub fn operands(&self) -> Vec<Operand> {",
            "        let (arr, n) = self.operands_inline();",
            "        arr[..n].to_vec()",
            "    }",
            "",
            "    /// Representative opcode for this mnemonic (largest format).",
            "    ///",
            "    /// Used internally for FFI differential checks and emitter dispatch.",
            "    /// All opcodes in a mnemonic group share the same properties, so the",
            "    /// specific value does not matter.",
            "    #[inline]",
            "    pub const fn representative_opcode(&self) -> u16 {",
            "        match self {",
        ]
    )
    for mnemonic, group in isa.mnemonic_groups.items():
        vname = mnemonic_to_camel(mnemonic)
        # Ruby Enumerable#max_by returns the FIRST element achieving the maximum
        largest = group[0]
        for cand in group[1:]:
            if cand.format.size > largest.format.size:
                largest = cand
        suf = "" if not group[0].operands else "(..)"
        lines.append(f"            Bytecode::{vname}{suf} => {largest.opcode_idx},")
    lines.extend(
        [
            "        }",
            "    }",
            "",
            '    /// Mnemonic name (e.g. `"mov"`, `"jmp"`).',
            "    #[inline]",
            "    pub const fn mnemonic(&self) -> &'static str {",
            "        match self {",
        ]
    )
    for mnemonic, group in isa.mnemonic_groups.items():
        vname = mnemonic_to_camel(mnemonic)
        suf = "" if not group[0].operands else "(..)"
        lines.append(f'            Bytecode::{vname}{suf} => "{mnemonic}",')
    lines.extend(
        [
            "        }",
            "    }",
            "",
            "    // === Pure-Rust Classification (zero FFI) ===",
            "",
            "    /// Full ISA property bitmask for this instruction.",
            "    #[inline]",
            "    pub const fn flags(&self) -> BytecodeFlags {",
            "        let bits = match self {",
        ]
    )
    for mnemonic, group in isa.mnemonic_groups.items():
        vname = mnemonic_to_camel(mnemonic)
        f_bits = 0
        for p in group[0].real_properties:
            f_bits |= prop_bit_by_tag[p]
        suf = "" if not group[0].operands else "(..)"
        lines.append(f"            Bytecode::{vname}{suf} => 0x{f_bits:x},")
    lines.extend(
        [
            "        };",
            "        BytecodeFlags::from_bits_retain(bits)",
            "    }",
            "",
            "    /// Full ISA exception bitmask for this instruction.",
            "    #[inline]",
            "    pub const fn exception_mask(&self) -> ExceptionType {",
            "        let bits = match self {",
        ]
    )
    for mnemonic, group in isa.mnemonic_groups.items():
        vname = mnemonic_to_camel(mnemonic)
        e_bits = 0
        for e in group[0].exceptions:
            e_bits |= exc_bit_by_tag[e]
        suf = "" if not group[0].operands else "(..)"
        lines.append(f"            Bytecode::{vname}{suf} => 0x{e_bits:x},")
    lines.extend(
        [
            "        };",
            "        ExceptionType::from_bits_retain(bits)",
            "    }",
            "",
            "    /// Check if this instruction is a jump.",
            "    #[inline]",
            "    pub const fn is_jump(&self) -> bool {",
            "        self.has_flag(BytecodeFlags::JUMP)",
            "    }",
            "",
            "    /// Check if this instruction can throw an exception.",
            "    #[inline]",
            "    pub const fn can_throw(&self) -> bool {",
            "        match self {",
        ]
    )
    for mnemonic, group in isa.mnemonic_groups.items():
        if group[0].exceptions != ["x_none"]:
            vname = mnemonic_to_camel(mnemonic)
            suf = "" if not group[0].operands else "(..)"
            lines.append(f"            Bytecode::{vname}{suf} => true,")
    lines.extend(
        [
            "            _ => false,",
            "        }",
            "    }",
            "",
            "    /// Check if this instruction is a block terminator.",
            "    #[inline]",
            "    pub const fn is_terminator(&self) -> bool {",
            "        self.has_flag(BytecodeFlags::RETURN)",
            "            || self.has_flag(BytecodeFlags::JUMP)",
            "            || self.is_throw_ex(ExceptionType::X_THROW)",
            "    }",
            "",
            "    /// Check if this instruction has a specific property flag.",
            "    #[inline]",
            "    pub const fn has_flag(&self, flag: BytecodeFlags) -> bool {",
            "        self.flags().contains(flag)",
            "    }",
            "",
            "    /// Check if this instruction is a range instruction.",
            "    #[inline]",
            "    pub const fn is_range(&self) -> bool {",
            "        match self {",
        ]
    )
    for mnemonic, group in isa.mnemonic_groups.items():
        if group[0].is_range_instruction:
            vname = mnemonic_to_camel(mnemonic)
            suf = "" if not group[0].operands else "(..)"
            lines.append(f"            Bytecode::{vname}{suf} => true,")
    lines.extend(
        [
            "            _ => false,",
            "        }",
            "    }",
            "",
            "    /// Check if this instruction is a return or unconditional throw.",
            "    #[inline]",
            "    pub const fn is_return_or_throw(&self) -> bool {",
            "        match self {",
        ]
    )
    for mnemonic, group in isa.mnemonic_groups.items():
        if (
            group[0].is_return_instruction
            or group[0].is_unconditional_throw_instruction
        ):
            vname = mnemonic_to_camel(mnemonic)
            suf = "" if not group[0].operands else "(..)"
            lines.append(f"            Bytecode::{vname}{suf} => true,")
    lines.extend(
        [
            "            _ => false,",
            "        }",
            "    }",
            "",
            "    /// Check if this instruction is a suspend point (generator/async yield).",
            "    #[inline]",
            "    pub const fn is_suspend(&self) -> bool {",
            "        self.has_flag(BytecodeFlags::SUSPEND)",
            "    }",
            "",
            "    /// Check if this instruction throws a specific exception type.",
            "    #[inline]",
            "    pub const fn is_throw_ex(&self, mask: ExceptionType) -> bool {",
            "        self.exception_mask().contains(mask)",
            "    }",
            "",
            "    // === Emitter support ===",
            "",
            "    /// Extract opcode and operand values for the C++ oracle emitter.",
            "    ///",
            "    /// Returns `(opcode, args, num_args)` where `args` contains operand values",
            "    /// as `i64` in instruction operand order. For jump instructions, the",
            "    /// Label operand holds the label ID.",
            f"    pub fn emit_args(&self) -> (u16, [i64; {max_operands}], usize) {{",
            "        let op = self.representative_opcode();",
            f"        let mut args = [0i64; {max_operands}];",
            "        let n = match *self {",
        ]
    )
    for mnemonic, group in isa.mnemonic_groups.items():
        vname = mnemonic_to_camel(mnemonic)
        is_jump = group[0].is_jump
        ops = group[0].operands
        if not ops:
            lines.append(f"            Bytecode::{vname} => 0,")
        else:
            pat_vars = [f"a{idx}" for idx in range(len(ops))]
            lines.append(
                f"            Bytecode::{vname}({', '.join(pat_vars)}) => {{"
            )
            for idx, op in enumerate(ops):
                vn = f"a{idx}"
                if (is_jump and op.is_imm) or op.is_reg or op.is_id:
                    lines.append(f"                args[{idx}] = {vn}.0 as i64;")
                else:
                    lines.append(f"                args[{idx}] = {vn}.0;")
            lines.append(f"                {len(ops)}")
            lines.append("            }")
    lines.extend(
        [
            "        };",
            "        (op, args, n)",
            "    }",
            "",
            "    /// Set the jump target label.",
            "    #[inline]",
            "    pub fn set_label(&mut self, label: Label) {",
            "        match self {",
        ]
    )
    for mnemonic, group in isa.mnemonic_groups.items():
        if not group[0].is_jump:
            continue
        ops = group[0].operands
        lbl_idx = next((idx for idx, op in enumerate(ops) if op.is_imm), None)
        if lbl_idx is None:
            continue
        pats = ["l" if idx == lbl_idx else "_" for idx in range(len(ops))]
        lines.append(
            f"            Bytecode::{mnemonic_to_camel(mnemonic)}({', '.join(pats)}) => *l = label,"
        )
    lines.extend(
        [
            "            _ => {}",
            "        }",
            "    }",
            "",
            "    /// Jump target [`Label`] if this instruction is a jump, `None` otherwise.",
            "    #[inline]",
            "    pub const fn jump_label(&self) -> Option<Label> {",
            "        match *self {",
        ]
    )
    for mnemonic, group in isa.mnemonic_groups.items():
        if not group[0].is_jump:
            continue
        ops = group[0].operands
        lbl_idx = next((idx for idx, op in enumerate(ops) if op.is_imm), None)
        if lbl_idx is None:
            continue
        pats = ["l" if idx == lbl_idx else "_" for idx in range(len(ops))]
        lines.append(
            f"            Bytecode::{mnemonic_to_camel(mnemonic)}({', '.join(pats)}) => Some(l),"
        )
    lines.extend(
        [
            "            _ => None,",
            "        }",
            "    }",
            "",
            "    /// Index of the label operand in [`emit_args`](Self::emit_args) output.",
            "    ///",
            "    /// Returns `Some(idx)` for jump instructions, `None` otherwise.",
            "    #[inline]",
            "    pub const fn jump_label_arg_index(&self) -> Option<usize> {",
            "        match self {",
        ]
    )
    for mnemonic, group in isa.mnemonic_groups.items():
        if not group[0].is_jump:
            continue
        ops = group[0].operands
        lbl_idx = next((idx for idx, op in enumerate(ops) if op.is_imm), None)
        if lbl_idx is None:
            continue
        lines.append(
            f"            Bytecode::{mnemonic_to_camel(mnemonic)}(..) => Some({lbl_idx}),"
        )
    lines.extend(
        [
            "            _ => None,",
            "        }",
            "    }",
            "}",
            "",
            "// ============================================================================",
            "// Pure-Rust Modern ISA Decode, Entity Slot Lookup & Encode Classification",
            "// ============================================================================",
            "",
            "/// Read the 1- or 2-byte modern (`24.0.0.0`) opcode at `bytes[0..]`.",
            "#[inline]",
            "fn read_modern_opcode(bytes: &[u8]) -> Result<u16, ModernDecodeFault> {",
            "    let Some(&b0) = bytes.first() else {",
            "        return Err(ModernDecodeFault::Truncated);",
            "    };",
            "    if b0 >= MIN_PREFIX_OPCODE {",
            "        let Some(&b1) = bytes.get(1) else {",
            "            return Err(ModernDecodeFault::Truncated);",
            "        };",
            "        Ok(((b1 as u16) << 8) | (b0 as u16))",
            "    } else {",
            "        Ok(b0 as u16)",
            "    }",
            "}",
            "",
            "/// Look up the `(byte_offset, byte_width)` of the `ordinal`-th entity-ID operand",
            "/// in the modern (`24.0.0.0`) instruction starting at `bytes`.",
            "///",
            "/// Validates both opcode assignment and full instruction byte length before",
            "/// inspecting operand slots.",
            "pub fn modern_entity_id_slot(bytes: &[u8], ordinal: u32) -> Result<(usize, u8), ModernEntitySlotFault> {",
            "    let opcode = read_modern_opcode(bytes).map_err(|_| ModernEntitySlotFault::InvalidInstruction)?;",
            "    match opcode {",
        ]
    )
    for insn in isa.instructions:
        size = insn.format.size
        id_ops = [op for op in insn.operands if op.is_id]
        lines.extend(
            [
                f"        {insn.opcode_idx} => {{",
                f"            if bytes.len() < {size} {{",
                "                return Err(ModernEntitySlotFault::InvalidInstruction);",
                "            }",
            ]
        )
        if not id_ops:
            lines.append("            let _ = ordinal;")
            lines.append("            Err(ModernEntitySlotFault::MissingOperand)")
        else:
            lines.append("            match ordinal {")
            for idx, op in enumerate(id_ops):
                if op.offset % 8 != 0 or op.width not in (8, 16, 32):
                    fail_gen(f"unaligned entity id in {insn.opcode}")
                lines.append(
                    f"                {idx} => Ok(({op.offset // 8}, {op.width // 8})),"
                )
            lines.append("                _ => Err(ModernEntitySlotFault::MissingOperand),")
            lines.append("            }")
        lines.append("        }")
    lines.extend(
        [
            "        _ => Err(ModernEntitySlotFault::InvalidInstruction),",
            "    }",
            "}",
            "",
            "impl Bytecode {",
            "    /// Pure-Rust modern (`24.0.0.0`) single-instruction decoder.",
            "    ///",
            "    /// Returns `(instruction, byte_len, raw_jump_offset)` where jump operands",
            "    /// hold placeholder `Label(0)` and `raw_jump_offset` carries the signed",
            "    /// byte displacement relative to the start of the instruction.",
            "    pub fn decode_modern(bytes: &[u8]) -> Result<(Self, usize, Option<i64>), ModernDecodeFault> {",
            "        let opcode = read_modern_opcode(bytes)?;",
            "        match opcode {",
        ]
    )
    for insn in isa.instructions:
        vname = mnemonic_to_camel(insn.mnemonic)
        size = insn.format.size
        is_jump = insn.is_jump
        ops = insn.operands
        lines.extend(
            [
                f"            {insn.opcode_idx} => {{",
                f"                let Some(b) = bytes.get(..{size}) else {{",
                "                    return Err(ModernDecodeFault::Truncated);",
                "                };",
            ]
        )
        if not ops:
            lines.append("                let _ = b;")
            lines.append(f"                Ok((Bytecode::{vname}, {size}, None))")
        else:
            field_exprs = []
            jump_expr: Optional[str] = None
            for op in ops:
                if is_jump and op.is_imm:
                    jump_expr = decode_operand_expr_rs(op, True)
                    field_exprs.append("Label(0)")
                else:
                    field_exprs.append(decode_operand_expr_rs(op, False))
            if is_jump and jump_expr is not None:
                lines.append(f"                let raw_imm = {jump_expr};")
                lines.append(
                    f"                Ok((Bytecode::{vname}({', '.join(field_exprs)}), {size}, Some(raw_imm)))"
                )
            else:
                lines.append(
                    f"                Ok((Bytecode::{vname}({', '.join(field_exprs)}), {size}, None))"
                )
        lines.append("            }")
    lines.extend(
        [
            "            _ => Err(ModernDecodeFault::InvalidOpcode),",
            "        }",
            "    }",
            "",
            "    /// Pure-Rust instruction encoder & jump classifier.",
            "    ///",
            "    /// Validates every non-label operand against the mnemonic's maximum legal",
            "    /// storage width (`Err(())` on overflow/underflow) and packs non-jump",
            "    /// instructions into their narrowest legal ISA format, matching upstream",
            "    /// `BytecodeEmitter` format selection bit-for-bit.",
            '    #[allow(clippy::too_many_lines, reason = "generated per-mnemonic dispatch")]',
            "    pub fn classify_for_encode(&self) -> Result<EncodeInsnKind, ()> {",
            "        match *self {",
        ]
    )
    for mnemonic, group in isa.mnemonic_groups.items():
        vname = mnemonic_to_camel(mnemonic)
        first = group[0]
        ops = first.operands
        sorted_group = sorted(group, key=lambda ins: ins.format.size)
        if first.is_jump:
            for ins in sorted_group:
                if ins.format.prefixed:
                    fail_gen(f"prefixed jump unsupported: {ins.opcode}")
            ins8 = next(
                (
                    ins
                    for ins in sorted_group
                    if next(op for op in ins.operands if op.is_imm).width == 8
                ),
                None,
            )
            ins16 = next(
                (
                    ins
                    for ins in sorted_group
                    if next(op for op in ins.operands if op.is_imm).width == 16
                ),
                None,
            )
            ins32 = next(
                (
                    ins
                    for ins in sorted_group
                    if next(op for op in ins.operands if op.is_imm).width == 32
                ),
                None,
            )
            if ins8 is None or ins16 is None:
                fail_gen(f"missing imm8/imm16 jump in {mnemonic}")
            if ins32 is not None:
                wide_expr = f"WideJumpKind::NativeImm32(0x{ins32.opcode_idx:02x})"
            else:
                inv_mnem = INVERT_JUMP_MNEMONIC.get(mnemonic)
                if inv_mnem is None:
                    fail_gen(f"No inverted mnemonic for jump {mnemonic}")
                inv_ins8 = next(
                    (
                        ins
                        for ins in isa.mnemonic_groups[inv_mnem]
                        if next(op for op in ins.operands if op.is_imm).width == 8
                    ),
                    None,
                )
                if inv_ins8 is None or inv_ins8.format.prefixed:
                    fail_gen(f"Missing imm8 inverted jump for {inv_mnem}")
                if len(ops) == 1:
                    wide_expr = f"WideJumpKind::InvertImm8(0x{inv_ins8.opcode_idx:02x})"
                elif len(ops) == 2 and ops[0].is_reg and ops[0].width == 8:
                    wide_expr = (
                        f"WideJumpKind::InvertV8Imm8(0x{inv_ins8.opcode_idx:02x})"
                    )
                else:
                    fail_gen(f"Unexpected jump signature for {mnemonic}")
            if len(ops) == 1 and ops[0].is_imm:
                lines.extend(
                    [
                        f"            Bytecode::{vname}(target) => Ok(EncodeInsnKind::Jump(JumpEncodeMeta {{",
                        "                target,",
                        "                reg: None,",
                        f"                op_imm8: 0x{ins8.opcode_idx:02x},",
                        f"                op_imm16: 0x{ins16.opcode_idx:02x},",
                        f"                wide: {wide_expr},",
                        "            })),",
                    ]
                )
            elif len(ops) == 2 and ops[0].is_reg and ops[1].is_imm:
                lines.extend(
                    [
                        f"            Bytecode::{vname}(reg, target) => {{",
                        "                if reg.0 > 0xff {",
                        "                    return Err(());",
                        "                }",
                        "                Ok(EncodeInsnKind::Jump(JumpEncodeMeta {",
                        "                    target,",
                        "                    reg: Some(reg.0 as u8),",
                        f"                    op_imm8: 0x{ins8.opcode_idx:02x},",
                        f"                    op_imm16: 0x{ins16.opcode_idx:02x},",
                        f"                    wide: {wide_expr},",
                        "                }))",
                        "            }",
                    ]
                )
            else:
                fail_gen(f"Unsupported jump operand layout in {mnemonic}")
        elif not ops:
            ins = sorted_group[0]
            lines.extend(
                [
                    f"            Bytecode::{vname} => {{",
                    "                let mut bytes = [0u8; 16];",
                    f"                bytes[0] = 0x{ins.opcode_idx & 0xff:02x};",
                ]
            )
            if ins.format.prefixed:
                lines.append(
                    f"                bytes[1] = 0x{(ins.opcode_idx >> 8) & 0xff:02x};"
                )
            lines.extend(
                [
                    "                Ok(EncodeInsnKind::Fixed {",
                    "                    bytes,",
                    f"                    len: {ins.format.size},",
                    "                })",
                    "            }",
                ]
            )
        else:
            pat_vars = [f"a{idx}" for idx in range(len(ops))]
            widest_checks = []
            for idx, op in enumerate(ops):
                max_w = max(ins.operands[idx].width for ins in sorted_group)
                cond = operand_fits_cond_rs(f"a{idx}", op, max_w)
                if cond:
                    widest_checks.append(cond)
            lines.append(
                f"            Bytecode::{vname}({', '.join(pat_vars)}) => {{"
            )
            if widest_checks:
                lines.extend(
                    [
                        f"                if !({' && '.join(widest_checks)}) {{",
                        "                    return Err(());",
                        "                }",
                    ]
                )
            for ins in sorted_group[:-1]:
                fit_conds = []
                for idx, op in enumerate(ins.operands):
                    max_w = max(g_ins.operands[idx].width for g_ins in sorted_group)
                    if op.width == max_w:
                        continue
                    cond = operand_fits_cond_rs(f"a{idx}", op, op.width)
                    if cond:
                        fit_conds.append(cond)
                cond_s = "true" if not fit_conds else " && ".join(fit_conds)
                lines.extend(
                    [
                        f"                if {cond_s} {{",
                        "                    let mut bytes = [0u8; 16];",
                        f"                    bytes[0] = 0x{ins.opcode_idx & 0xff:02x};",
                    ]
                )
                if ins.format.prefixed:
                    lines.append(
                        f"                    bytes[1] = 0x{(ins.opcode_idx >> 8) & 0xff:02x};"
                    )
                for idx, op in enumerate(ins.operands):
                    lines.append(
                        f"                    {pack_operand_stmt_rs('bytes', f'a{idx}', op)}"
                    )
                lines.extend(
                    [
                        "                    return Ok(EncodeInsnKind::Fixed {",
                        "                        bytes,",
                        f"                        len: {ins.format.size},",
                        "                    });",
                        "                }",
                    ]
                )
            ins = sorted_group[-1]
            lines.extend(
                [
                    "                let mut bytes = [0u8; 16];",
                    f"                bytes[0] = 0x{ins.opcode_idx & 0xff:02x};",
                ]
            )
            if ins.format.prefixed:
                lines.append(
                    f"                bytes[1] = 0x{(ins.opcode_idx >> 8) & 0xff:02x};"
                )
            for idx, op in enumerate(ins.operands):
                lines.append(
                    f"                {pack_operand_stmt_rs('bytes', f'a{idx}', op)}"
                )
            lines.extend(
                [
                    "                Ok(EncodeInsnKind::Fixed {",
                    "                    bytes,",
                    f"                    len: {ins.format.size},",
                    "                })",
                    "            }",
                ]
            )
    lines.extend(
        [
            "        }",
            "    }",
            "",
            "}",
            "",
            "// ============================================================================",
            "// Display / Debug",
            "// ============================================================================",
            "",
            "impl core::fmt::Display for Bytecode {",
            "    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {",
            '        write!(f, "{}", self.mnemonic())?;',
            "        match self {",
        ]
    )
    for mnemonic, group in isa.mnemonic_groups.items():
        vname = mnemonic_to_camel(mnemonic)
        is_jump = group[0].is_jump
        ops = group[0].operands
        if not ops:
            lines.append(f"            Bytecode::{vname} => Ok(()),")
        else:
            pat_vars = [f"a{idx}" for idx in range(len(ops))]
            fmt_parts = []
            for idx, op in enumerate(ops):
                vn = f"a{idx}"
                if is_jump and op.is_imm:
                    fmt_parts.append(f'write!(f, " label_{{}}", {vn}.0)')
                elif op.is_reg:
                    fmt_parts.append(f'write!(f, " v{{}}", {vn}.0)')
                elif op.is_id:
                    fmt_parts.append(f'write!(f, " id:{{}}", {vn}.0)')
                else:
                    fmt_parts.append(f'write!(f, " {{}}", {vn}.0)')
            lines.append(
                f"            Bytecode::{vname}({', '.join(pat_vars)}) => {{"
            )
            for p in fmt_parts[:-1]:
                lines.append(f"                {p}?;")
            lines.append(f"                {fmt_parts[-1]}")
            lines.append("            }")
    lines.extend(
        [
            "        }",
            "    }",
            "}",
            "",
            "impl core::fmt::Debug for Bytecode {",
            "    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {",
            '        write!(f, "Bytecode({self})")',
            "    }",
            "}",
            "",
            "// ============================================================================",
            "// Per-mnemonic constructor structs",
            "// ============================================================================",
            "",
            "/// Per-mnemonic constructor types.",
            "///",
            "/// Each struct has a `new(...)` method that returns a [`Bytecode`] value.",
            "/// Jump instructions accept [`Label`] instead of [`Imm`] for the offset operand.",
            "pub mod insn {",
            "    use super::*;",
            "",
        ]
    )
    for mnemonic, group in isa.mnemonic_groups.items():
        vname = mnemonic_to_camel(mnemonic)
        is_jump = group[0].is_jump
        ops = group[0].operands
        params = [
            f"a{idx}: Label"
            if (is_jump and op.is_imm)
            else (
                f"a{idx}: Reg"
                if op.is_reg
                else (f"a{idx}: EntityId" if op.is_id else f"a{idx}: Imm")
            )
            for idx, op in enumerate(ops)
        ]
        args_list = ", ".join(f"a{idx}" for idx in range(len(ops)))
        lines.append(f"    pub struct {vname};")
        lines.append(f"    impl {vname} {{")
        if not params:
            lines.extend(
                [
                    "        #[inline]",
                    "        pub const fn new() -> Bytecode {",
                    f"            Bytecode::{vname}",
                    "        }",
                ]
            )
        else:
            lines.extend(
                [
                    "        #[inline]",
                    f"        pub const fn new({', '.join(params)}) -> Bytecode {{",
                    f"            Bytecode::{vname}({args_list})",
                    "        }",
                ]
            )
        lines.append("    }")
        lines.append("")
    lines.extend(["}", ""])
    return "\n".join(lines)
