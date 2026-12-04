//! Deterministic (`N20`) string, identifier, `BigInt`, `RegExp`, and `SLD` literal
//! pool interner backed by [`erek_hbc_file::HbcBuilder`].

use std::collections::{BTreeMap, BTreeSet};

use erek_hbc_file::{HbcBigInt, HbcBuilder, HbcVersion, SldValue};
use erek_hbc_isa::{BigIntId, ShapeId, StringId};
use erek_ir::{Const, ConstId, FuncId, Module, Op, PropKey, SuperKey, Sym};

use crate::error::LowerError;

/// Deterministic (`N20`) pool interner over [`HbcBuilder`].
///
/// Pre-classifies identifier-referenced [`Sym`]s up front so every [`Sym`] is
/// interned at most once into the `.hbc` string table without `String` vs
/// `Identifier` duplication, while preserving lone UTF-16 surrogates (`ADR-09`)
/// and arbitrary-precision `BigInt` payloads losslessly.
pub(crate) struct PoolInterner {
    /// Builder targeting `HbcVersion::V99`.
    pub builder: HbcBuilder,
    /// Pre-scanned flag per `Sym::index()` indicating identifier usage.
    is_ident_sym: Vec<bool>,
    /// Cached `StringId` per `Sym::index()`.
    sym_to_str: Vec<Option<StringId>>,
    /// Synthetic UTF-8 strings not originating from `Module::sym` (sorted `BTreeMap` for `N20`).
    synth_strings: BTreeMap<String, (StringId, bool)>,
    /// Cached `BigIntId` per `Sym` (`BTreeMap` for `N20`).
    bigint_cache: BTreeMap<Sym, BigIntId>,
}

impl PoolInterner {
    /// Construct a new [`PoolInterner`] targeting `HbcVersion::V99` and pre-scanning
    /// `module` for identifier-positioned [`Sym`]s.
    pub fn new(module: &Module) -> Self {
        let sym_len = module.sym.len();
        let mut is_ident_sym = vec![false; sym_len];
        let mark = |flags: &mut [bool], s: Sym| {
            if let Some(slot) = flags.get_mut(s.index()) {
                *slot = true;
            }
        };

        for func in &module.functions {
            mark(&mut is_ident_sym, func.name);
            for &bb in &func.blocks {
                let Some(block) = module.block(bb) else {
                    continue;
                };
                for &iid in &block.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::LoadProp { name, .. }
                        | Op::StoreProp { name, .. }
                        | Op::StoreOwnPropName { name, .. }
                        | Op::DefineMethod { name, .. }
                        | Op::TryGetGlobal { name, .. }
                        | Op::StoreGlobal { name, .. }
                        | Op::StoreGlobalRecord { name, .. }
                        | Op::TryStoreGlobal { name, .. }
                        | Op::ThrowUndefinedIfHoleWithName { name, .. } => {
                            mark(&mut is_ident_sym, *name);
                        }
                        Op::TestProp {
                            key: PropKey::Name(name),
                            ..
                        }
                        | Op::LoadSuper {
                            key: SuperKey::Name(name),
                            ..
                        }
                        | Op::StoreSuper {
                            key: SuperKey::Name(name),
                            ..
                        } => {
                            mark(&mut is_ident_sym, *name);
                        }
                        Op::CreatePrivateNames { names, .. } => {
                            if let Some(Const::ArrayLiteral(items)) = module.consts.get(*names) {
                                for &cid in items {
                                    if let Some(Const::String(s)) = module.consts.get(cid) {
                                        mark(&mut is_ident_sym, *s);
                                    }
                                }
                            }
                        }
                        Op::AllocObject { shape } => {
                            if let Some(Const::ObjectLiteral { keys, .. }) =
                                module.consts.get(*shape)
                            {
                                for &k_cid in keys {
                                    if let Some(Const::String(s)) = module.consts.get(k_cid) {
                                        mark(&mut is_ident_sym, *s);
                                    }
                                }
                            }
                        }
                        Op::DefineClass(data) | Op::DefineSendableClass(data) => {
                            if let Some(Const::ArrayLiteral(items)) =
                                module.consts.get(data.members)
                            {
                                for &cid in items {
                                    if let Some(Const::String(s)) = module.consts.get(cid) {
                                        mark(&mut is_ident_sym, *s);
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        Self {
            builder: HbcBuilder::new(HbcVersion::V99),
            is_ident_sym,
            sym_to_str: vec![None; sym_len],
            synth_strings: BTreeMap::new(),
            bigint_cache: BTreeMap::new(),
        }
    }

    fn intern_raw_str(&mut self, s: &str, is_ident: bool) -> StringId {
        if let Some(&(existing_id, was_ident)) = self.synth_strings.get(s)
            && (was_ident || !is_ident)
        {
            return existing_id;
        }
        let sid = if is_ident {
            self.builder.add_identifier(s)
        } else {
            self.builder.add_string(s)
        };
        self.synth_strings.insert(s.to_owned(), (sid, is_ident));
        sid
    }

    /// Intern `sym` as a string or identifier (promoting to `Identifier` if `force_ident`
    /// or pre-scanned as an identifier).
    pub fn intern_sym(&mut self, module: &Module, sym: Sym, force_ident: bool) -> StringId {
        if let Some(Some(existing)) = self.sym_to_str.get(sym.index()) {
            return *existing;
        }
        let is_ident = force_ident || self.is_ident_sym.get(sym.index()).copied().unwrap_or(false);

        let id = if let Some(s) = module.sym.as_str(sym) {
            self.intern_raw_str(s, is_ident)
        } else if let Some(units) = module.sym.utf16_units(sym) {
            self.builder.add_utf16_string(&units, is_ident)
        } else {
            self.intern_raw_str("", is_ident)
        };

        if let Some(slot) = self.sym_to_str.get_mut(sym.index()) {
            *slot = Some(id);
        }
        id
    }

    /// Intern a static/synthetic `&str` literal (`Identifier` when `is_ident` is `true`),
    /// sharing any matching [`Sym`] already in `module.sym`.
    pub fn intern_str_lit(&mut self, module: &Module, s: &str, is_ident: bool) -> StringId {
        if let Some(&(sid, was_ident)) = self.synth_strings.get(s)
            && (was_ident || !is_ident)
        {
            return sid;
        }
        if let Some(sym) = module.sym.get(s) {
            let sym_is_ident = self.is_ident_sym.get(sym.index()).copied().unwrap_or(false);
            if sym_is_ident || !is_ident {
                return self.intern_sym(module, sym, is_ident);
            }
            if self
                .sym_to_str
                .get(sym.index())
                .copied()
                .flatten()
                .is_none()
            {
                return self.intern_sym(module, sym, true);
            }
        }
        self.intern_raw_str(s, is_ident)
    }

    /// Intern a `Const::BigInt(sym)` literal into `bigIntTable` (`v89+`).
    pub fn intern_bigint(
        &mut self,
        module: &Module,
        sym: Sym,
        func_id: FuncId,
    ) -> Result<BigIntId, LowerError> {
        if let Some(&id) = self.bigint_cache.get(&sym) {
            return Ok(id);
        }
        let resolved = module.sym.resolve(sym);
        let le_bytes = resolved
            .and_then(parse_bigint_to_signed_le_bytes)
            .ok_or_else(|| LowerError::UnsupportedInstruction {
                func: func_id,
                message: format!("malformed BigInt constant {resolved:?}"),
            })?;
        let id = self.builder.add_bigint_bytes(le_bytes)?;
        self.bigint_cache.insert(sym, id);
        Ok(id)
    }

    /// Attempt to convert a scalar [`ConstId`] into a V1 [`SldValue`] for `literalValueBuffer`.
    pub fn try_const_to_sld_value(&mut self, module: &Module, cid: ConstId) -> Option<SldValue> {
        match module.consts.get(cid)? {
            Const::Undefined => Some(SldValue::Undefined),
            Const::Null | Const::LitNull(_) => Some(SldValue::Null),
            Const::Bool(b) => Some(SldValue::Bool(*b)),
            Const::Int8(b) => Some(SldValue::Integer(i32::from(*b))),
            Const::Int32(v) => Some(SldValue::Integer(*v as i32)),
            Const::Float32(bits) => {
                let f = f64::from(f32::from_bits(*bits));
                Some(SldValue::Number(f.to_bits()))
            }
            Const::Number(bits) => Some(SldValue::Number(*bits)),
            Const::String(sym) => {
                let sid = self.intern_sym(module, *sym, false);
                Some(SldValue::String(sid))
            }
            Const::Hole
            | Const::Int64(_)
            | Const::UInt64(_)
            | Const::Accessor(_)
            | Const::MethodAffiliate(_)
            | Const::BuiltinTypeIndex(_)
            | Const::EtsImplements(_)
            | Const::BigInt(_)
            | Const::ArrayLiteral(_)
            | Const::TypedArrayLiteral { .. }
            | Const::ObjectLiteral { .. }
            | Const::LiteralBufferRef(_)
            | Const::MethodRef { .. } => None,
        }
    }

    /// Attempt to encode an object literal `(keys, values)` into a V1 `ShapeTable` +
    /// `literalValueBuffer` pair `(ShapeId, val_buf_idx)`.
    ///
    /// Returns `Ok(None)` when `keys` is empty, exceeds `256` properties, contains duplicate
    /// keys, `"__proto__"`, ECMAScript array indices, or non-`SldValue` entries, allowing
    /// `isel` to fall back cleanly to `NewObject` + `PutNewOwnById` / `PutOwnByVal`.
    pub fn try_encode_v1_object_literal(
        &mut self,
        module: &Module,
        keys: &[ConstId],
        values: &[ConstId],
    ) -> Result<Option<(ShapeId, u32)>, LowerError> {
        if keys.is_empty() || keys.len() != values.len() || keys.len() > 256 {
            return Ok(None);
        }
        let mut seen_syms = BTreeSet::new();
        let mut sld_keys = Vec::with_capacity(keys.len());
        let mut sld_vals = Vec::with_capacity(values.len());

        for (&k_cid, &v_cid) in keys.iter().zip(values.iter()) {
            let Some(Const::String(k_sym)) = module.consts.get(k_cid) else {
                return Ok(None);
            };
            let k_sym = *k_sym;
            if !seen_syms.insert(k_sym) {
                return Ok(None);
            }
            let Some(k_str) = module.sym.as_str(k_sym) else {
                return Ok(None);
            };
            if k_str == "__proto__" || parse_ecma_array_index(k_str).is_some() {
                return Ok(None);
            }
            let Some(sld_v) = self.try_const_to_sld_value(module, v_cid) else {
                return Ok(None);
            };
            let k_sid = self.intern_sym(module, k_sym, true);
            sld_keys.push(SldValue::String(k_sid));
            sld_vals.push(sld_v);
        }

        let (shape_id, val_off) = self.builder.add_v1_object_literal(&sld_keys, &sld_vals)?;
        Ok(Some((shape_id, val_off)))
    }
}

/// Parse an ECMAScript canonical array index (`"0"` .. `"4294967294"`, i.e. `0 .. u32::MAX - 1`).
#[must_use]
pub(crate) fn parse_ecma_array_index(s: &str) -> Option<u32> {
    if s.is_empty() || s.len() > 10 {
        return None;
    }
    if s.len() > 1 && s.starts_with('0') {
        return None;
    }
    if !s.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let idx: u32 = s.parse().ok()?;
    (idx < u32::MAX).then_some(idx)
}

/// Decode `Op::AllocRegExp::flags` bitmask (`g=1, i=2, m=4, s=8, u=16, y=32, d=64, v=128`)
/// into canonical alphabetical ECMAScript `RegExp.prototype.flags` string (`"dgimsuvy"`).
#[must_use]
pub(crate) fn decode_regexp_flags_string(flags: u32) -> String {
    let mut out = String::with_capacity(8);
    // Alphabetical order matching `RegExp.prototype.flags`: d, g, i, m, s, u, v, y.
    const FLAG_TABLE: &[(u32, char)] = &[
        (1 << 6, 'd'),
        (1 << 0, 'g'),
        (1 << 1, 'i'),
        (1 << 2, 'm'),
        (1 << 3, 's'),
        (1 << 4, 'u'),
        (1 << 7, 'v'),
        (1 << 5, 'y'),
    ];
    for &(mask, ch) in FLAG_TABLE {
        if (flags & mask) != 0 {
            out.push(ch);
        }
    }
    out
}

/// Parse a decimal or `0x`/`0o`/`0b`-prefixed `BigInt` string (with optional leading
/// `+`/`-` and trailing `n`) into Hermes's minimal signed little-endian two's-complement
/// byte vector (`"0"` -> `Vec::new()`).
#[must_use]
pub(crate) fn parse_bigint_to_signed_le_bytes(raw: &str) -> Option<Vec<u8>> {
    let trimmed = raw.trim();
    let s = trimmed.strip_suffix('n').unwrap_or(trimmed);
    if s.is_empty() {
        return None;
    }
    // Fast path for signed 128-bit decimals.
    if let Ok(v128) = s.parse::<i128>() {
        return Some(HbcBigInt::from_i128(v128).raw_bytes);
    }

    let (neg, body) = if let Some(rest) = s.strip_prefix('-') {
        (true, rest)
    } else if let Some(rest) = s.strip_prefix('+') {
        (false, rest)
    } else {
        (false, s)
    };
    if body.is_empty() {
        return None;
    }

    let (radix, digits_str): (u32, &str) =
        if let Some(hex) = body.strip_prefix("0x").or_else(|| body.strip_prefix("0X")) {
            (16, hex)
        } else if let Some(oct) = body.strip_prefix("0o").or_else(|| body.strip_prefix("0O")) {
            (8, oct)
        } else if let Some(bin) = body.strip_prefix("0b").or_else(|| body.strip_prefix("0B")) {
            (2, bin)
        } else {
            (10, body)
        };

    // Accumulate unsigned magnitude in little-endian base-256 bytes (`O(N^2)` over digit length).
    let mut mag: Vec<u8> = Vec::new();
    let mut saw_digit = false;
    for ch in digits_str.chars() {
        if ch == '_' {
            continue;
        }
        let digit = ch.to_digit(radix)?;
        saw_digit = true;
        let mut carry = u64::from(digit);
        for b in &mut mag {
            let acc = u64::from(*b) * u64::from(radix) + carry;
            *b = (acc & 0xFF) as u8;
            carry = acc >> 8;
        }
        while carry > 0 {
            mag.push((carry & 0xFF) as u8);
            carry >>= 8;
        }
    }
    if !saw_digit {
        return None;
    }

    while mag.last() == Some(&0) {
        mag.pop();
    }
    if mag.is_empty() {
        return Some(Vec::new());
    }

    if !neg {
        // Positive two's-complement: append `0x00` sign byte if MSB bit 7 is set.
        if (mag[mag.len() - 1] & 0x80) != 0 {
            mag.push(0x00);
        }
        Some(mag)
    } else {
        // Negative two's-complement: invert all bytes + 1, then ensure MSB bit 7 is 1
        // and trim redundant `0xFF` sign-extension bytes.
        let mut carry = 1u16;
        for b in &mut mag {
            let inv = u16::from(!*b) + carry;
            *b = (inv & 0xFF) as u8;
            carry = inv >> 8;
        }
        if carry != 0 {
            mag.push(carry as u8);
        } else if (mag[mag.len() - 1] & 0x80) == 0 {
            mag.push(0xFF);
        }
        while mag.len() > 1 && mag[mag.len() - 1] == 0xFF && (mag[mag.len() - 2] & 0x80) != 0 {
            mag.pop();
        }
        Some(mag)
    }
}
