//! Produce an encodable [`erek_abc_file::MethodBody`] from a lowered function.
//!
//! [`lower_function`](crate::lower_function) emits entity operands whose
//! raw values are module-scoped IR identities (never source-file offsets —
//! `design/ir.md` §1, `design/decisions.md` `ADR-01`, `#50` `R3-D2`):
//!
//! - `StringId` operands carry the raw [`Sym`] arena index;
//! - `MethodId` operands carry the module function-table index
//!   ([`FuncId`]) of the referenced method;
//! - `LiteralarrayId` operands carry the [`ConstId`] of the literal shape.
//!
//! `erek_abc_file::encode` first encodes `MethodBody.code` (`MethodCode::Decoded`)
//! via `erek_abc_isa::encode` (where every entity operand occupies a 16-bit
//! `id:u16` slot) and then relocates those slots through `MethodBody.entities`
//! (`MethodEntities`: `(kind, local_id) → EntityRef`) and
//! `Builder::relocate_code_id`. Because module-wide [`Sym`] / [`FuncId`] /
//! [`ConstId`] arenas in large `--merge-abc` bundles routinely exceed `65,536`
//! entries (#32), `relocate_and_compact_entities_in_place` compacts each
//! method's raw IR entity IDs in-place into deduplicated method-local `u16`
//! indices (`0, 1, 2, …` per [`EntityKind`] in first-appearance order) while
//! populating [`erek_abc_file::MethodEntities`] directly:
//!
//! - a [`Sym`] resolves by MUTF-8 CONTENT to an interned [`erek_abc_file::StringId`]
//!   of the file (`EntityRef::String`), using a borrowed byte-keyed
//!   `hashbrown::HashTable<u32>` (`#72`) with zero per-string heap allocations
//!   for ASCII, BMP, and raw lossy MUTF-8 entries, and preserving optional wire
//!   `source_offset` provenance when present on existing method bodies;
//! - a [`FuncId`] resolves by function-table position to its dense
//!   [`erek_abc_file::MethodIdx`] (`File::all_methods()` order is the lift's
//!   function-table reservation order by construction);
//! - a [`ConstId`] literal shape resolves BY TAG-EXACT CONTENT (`#57` `R3-H9`)
//!   to the smallest matching [`erek_abc_file::LiteralArrayIdx`] via a flat,
//!   hash-consed shape interner (`O(N)` time, `O(1)` call stack).
//!
//! An entity that cannot be traced this way (a symbol with no equal-content
//! string in the file, an out-of-range function-table index, a shape no
//! literal array matches, or an untraceable catch exception class) is a hard
//! [`LowerError::UntraceableEntity`], a single method referencing more than
//! `65,536` distinct entities of one kind is a hard
//! [`LowerError::EntityIndexOverflow`], and any ISA/visitor operand-count
//! mismatch is a release-active [`LowerError::EntityOperandMismatch`] (`R3-M9`).

use std::borrow::Cow;
use std::collections::HashMap;
use std::hash::{BuildHasher, RandomState};
use std::sync::Arc;

use erek_abc_file::{
    CatchBlock, EntityRef, File, LiteralArrayIdx, LiteralValue, MethodBody, MethodCode,
    MethodEntities, MethodIdx, StringId, StringPool, TryBlock,
};
use erek_abc_isa::{Bytecode, EntityId, EntityKind};
use erek_ir::{Const, ConstId, FuncId, LitMethodKind, Module, Sym, TypedArrayTag};
use hashbrown::HashTable;
use rayon::prelude::*;

use crate::layout::{LayoutResult, LoweredTryBlock};
use crate::{LowerError, LowerOptions, lower_function_with_options};

/// Build an encodable [`MethodBody`] for a lowered function.
///
/// `file` is the source file the module was lifted from: it provides the
/// string table, the method table, and the literal-array table the IR
/// entities must resolve against.
///
/// When lowering an entire module, prefer constructing [`EntityResolver`]
/// once (or calling [`lower_module_bodies`]) rather than calling this
/// per-function wrapper in a loop (#29).
///
/// Every entity operand of every emitted bytecode must be traceable to a
/// file entity; otherwise [`LowerError::UntraceableEntity`] is returned.
pub fn to_method_body(
    module: &Module,
    func_id: FuncId,
    result: &LayoutResult,
    file: &File,
) -> Result<MethodBody, LowerError> {
    EntityResolver::new(module, file).to_method_body(func_id, result)
}

/// Lower every function in `module` in parallel and relocate its entity
/// operands in-place through a single shared [`EntityResolver`] (#29, `#84`).
///
/// Bodyless functions (`blocks.is_empty()`) yield `None`; errors are
/// deterministic (the lowest [`FuncId`]'s error wins, matching sequential
/// `0..module.functions.len()` lowering).
pub fn lower_module_bodies(
    module: &Module,
    file: &File,
    options: LowerOptions,
) -> Result<Vec<Option<MethodBody>>, LowerError> {
    let resolver = EntityResolver::new(module, file);
    let results: Vec<Result<Option<MethodBody>, LowerError>> = (0..module.functions.len())
        .into_par_iter()
        .map(|i| {
            let func_id = FuncId::new(i as u32);
            let Some(func) = module.func(func_id) else {
                return Ok(None);
            };
            if func.blocks.is_empty() {
                return Ok(None);
            }
            let layout = lower_function_with_options(module, func_id, options)?;
            let body = resolver.into_method_body(func_id, layout)?;
            Ok(Some(body))
        })
        .collect();
    results.into_iter().collect()
}

/// Borrowed byte-keyed MUTF-8 index over a [`StringPool`] (`#72`).
///
/// Stores raw `StringId` `u32` indices in a `hashbrown::HashTable<u32>`.
/// Entries whose MUTF-8 wire bytes borrow directly from `StringPool` (99.9%+:
/// ASCII, BMP including PUA, and raw lone-surrogate MUTF-8) incur zero
/// per-string heap allocations; only entries requiring `C0 80` NUL or 6-byte
/// CESU-8 astral expansion store `(id, Box<[u8]>)` in `owned_mutf8` (sorted by
/// `id`). First-appearance (`or_insert`) tie-breaking is preserved.
pub(crate) struct StringMutf8Index {
    hasher: RandomState,
    table: HashTable<u32>,
    owned_mutf8: Vec<(u32, Box<[u8]>)>,
}

impl StringMutf8Index {
    pub(crate) fn build(pool: &StringPool) -> Self {
        let hasher = RandomState::new();
        let len = pool.len();
        let mut table = HashTable::with_capacity(len);
        let mut owned_mutf8: Vec<(u32, Box<[u8]>)> = Vec::new();

        for i in 0..len {
            let id = i as u32;
            let sid = StringId::new(id);
            let Some(cow) = pool.to_mutf8_bytes(sid) else {
                continue;
            };
            let hash = hasher.hash_one(cow.as_ref());
            let already_present = table
                .find(hash, |&existing_id| {
                    Self::bytes_of(pool, &owned_mutf8, existing_id) == Some(cow.as_ref())
                })
                .is_some();
            if already_present {
                continue;
            }
            if let Cow::Owned(vec) = cow {
                owned_mutf8.push((id, vec.into_boxed_slice()));
            }
            table.insert_unique(hash, id, |&existing_id| {
                hasher.hash_one(Self::bytes_of(pool, &owned_mutf8, existing_id).unwrap_or(&[]))
            });
        }

        Self {
            hasher,
            table,
            owned_mutf8,
        }
    }

    #[inline]
    fn bytes_of<'p>(
        pool: &'p StringPool,
        owned_mutf8: &'p [(u32, Box<[u8]>)],
        id: u32,
    ) -> Option<&'p [u8]> {
        if !owned_mutf8.is_empty()
            && let Ok(pos) = owned_mutf8.binary_search_by_key(&id, |(k, _)| *k)
        {
            return Some(&owned_mutf8[pos].1);
        }
        let sid = StringId::new(id);
        if let Some(raw) = pool.raw_mutf8(sid) {
            Some(raw)
        } else {
            pool.resolve(sid).map(str::as_bytes)
        }
    }

    pub(crate) fn get(&self, pool: &StringPool, target: &[u8]) -> Option<StringId> {
        let hash = self.hasher.hash_one(target);
        self.table
            .find(hash, |&id| {
                Self::bytes_of(pool, &self.owned_mutf8, id) == Some(target)
            })
            .map(|&id| StringId::new(id))
    }
}

/// Hash-consed flat shape identifier (eliminates recursive `Drop`, `Hash`, and
/// `PartialEq` across arbitrarily deep nested literal arrays).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct ShapeId(u32);

/// Tag-exact, non-recursive canonical element of a literal-array shape (`#57`
/// `R3-H9`), keeping `Integer8` / `Integer` / `Float` / `Double` / `Accessor` /
/// `MethodAffiliate` / `BuiltinTypeIndex` / `EtsImplements` / `LitMethodKind` /
/// `LiteralBufferIndex` / `TypedArrayTag` distinct.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum FlatLitElem {
    Bool(bool),
    Int8(u8),
    Int32(u32),
    Float32(u32),
    Double(u64),
    String(Sym),
    EtsImplements(Sym),
    MethodRef { func: FuncId, kind: LitMethodKind },
    Accessor(u8),
    MethodAffiliate(u16),
    BuiltinTypeIndex(u8),
    LitNull(u8),
    Array(ShapeId),
    LiteralBufferRef(ShapeId),
    ArrayU1(Arc<[bool]>),
    ArrayU8(Arc<[u8]>),
    ArrayI8(Arc<[i8]>),
    ArrayU16(Arc<[u16]>),
    ArrayI16(Arc<[i16]>),
    ArrayU32(Arc<[u32]>),
    ArrayI32(Arc<[i32]>),
    ArrayU64(Arc<[u64]>),
    ArrayI64(Arc<[i64]>),
    ArrayF32(Arc<[u32]>),
    ArrayF64(Arc<[u64]>),
    ArrayString(Arc<[Sym]>),
}

/// Detached reverse entity index over a base [`File`]'s initial string, method,
/// and literal-array tables (`#72`, `#84`, `#103`).
///
/// Stores only `u32` `StringId` indices (borrowed against the append-only
/// [`StringPool`] at lookup time), optional wire `source_offset` provenance,
/// method count, and a module-wide `ConstId -> Option<LiteralArrayIdx>` table
/// precomputed iteratively in `O(|LiteralArrays| + |ConstPool|)` so every
/// literal-shape lookup resolves in `O(1)` worst-case time while dropping
/// intermediate `Vec<FlatLitElem>` interner allocations upfront.
pub(crate) struct BaseEntityIndex {
    string_index: StringMutf8Index,
    string_source_offsets: HashMap<StringId, u32>,
    method_count: usize,
    const_to_min_index: Vec<Option<LiteralArrayIdx>>,
    lit_shapes: Vec<Option<ShapeId>>,
}

impl BaseEntityIndex {
    pub(crate) fn from_file(module: &Module, file: &File) -> Self {
        let string_index = StringMutf8Index::build(&file.strings);

        let mut string_source_offsets: HashMap<StringId, u32> = HashMap::new();
        let mut method_count = 0usize;
        for (_, method) in file.all_methods() {
            method_count += 1;
            if let Some(body) = &method.body {
                for entity in body.entities.values() {
                    if let EntityRef::String {
                        id,
                        source_offset: Some(off),
                    } = *entity
                    {
                        string_source_offsets
                            .entry(id)
                            .and_modify(|cur| *cur = (*cur).min(off))
                            .or_insert(off);
                    }
                }
            }
        }

        let num_lits = file.literal_arrays.len();
        let (const_to_min_index, lit_shapes) = if num_lits == 0 || module.consts.is_empty() {
            (Vec::new(), Vec::new())
        } else {
            let mut shape_interner: HashMap<Vec<FlatLitElem>, ShapeId> =
                HashMap::with_capacity(num_lits);
            let mut shape_to_min_index: HashMap<ShapeId, LiteralArrayIdx> =
                HashMap::with_capacity(num_lits);
            // `0` = unvisited, `1` = active on workstack, `2` = finished (`lit_shapes` holds result).
            let mut state: Vec<u8> = vec![0; num_lits];
            let mut lit_shapes: Vec<Option<ShapeId>> = vec![None; num_lits];

            for idx in 0..num_lits as u32 {
                if let Some(shape_id) = intern_file_literal_array(
                    module,
                    file,
                    method_count,
                    &mut state,
                    &mut lit_shapes,
                    &mut shape_interner,
                    idx,
                ) {
                    shape_to_min_index
                        .entry(shape_id)
                        .or_insert(LiteralArrayIdx(idx));
                }
            }

            let const_to_min_index =
                build_const_literal_index(module, &shape_interner, &shape_to_min_index);
            (const_to_min_index, lit_shapes)
        };

        Self {
            string_index,
            string_source_offsets,
            method_count,
            const_to_min_index,
            lit_shapes,
        }
    }

    pub(crate) fn string_id(
        &self,
        module: &Module,
        strings: &StringPool,
        sym: Sym,
    ) -> Option<StringId> {
        let bytes = module.sym.to_mutf8_bytes(sym)?;
        self.string_index.get(strings, bytes.as_ref())
    }

    pub(crate) fn string_ref(
        &self,
        module: &Module,
        strings: &StringPool,
        sym: Sym,
    ) -> Option<EntityRef> {
        let id = self.string_id(module, strings, sym)?;
        Some(EntityRef::String {
            id,
            source_offset: self.string_source_offsets.get(&id).copied(),
        })
    }

    pub(crate) fn method_ref(&self, func: FuncId) -> Option<EntityRef> {
        (func.index() < self.method_count).then_some(EntityRef::Method(MethodIdx(func.0)))
    }

    #[inline]
    pub(crate) fn literal_array_idx(&self, shape: ConstId) -> Option<LiteralArrayIdx> {
        self.const_to_min_index
            .get(shape.index())
            .copied()
            .flatten()
    }

    /// `O(1)` tag-exact shape check: returns `true` iff `file.literal_arrays[existing_idx]`
    /// and `module.consts[shape]` both resolved to the exact same interned [`ShapeId`],
    /// preserving both `existing_idx` under duplicate literal arrays and wire
    /// `source_offset` provenance (`#120`).
    #[inline]
    pub(crate) fn literal_array_matches_const(
        &self,
        existing_idx: LiteralArrayIdx,
        shape: ConstId,
    ) -> bool {
        let Some(min_idx) = self.literal_array_idx(shape) else {
            return false;
        };
        let Some(lit_sid) = self.lit_shapes.get(existing_idx.index()).copied().flatten() else {
            return false;
        };
        self.lit_shapes.get(min_idx.index()).copied().flatten() == Some(lit_sid)
    }
}

/// Module-scoped reverse entity resolver: IR identities → [`EntityRef`]
/// handles (`design/ir.md` §5, `ADR-10`, `#50` `R3-D2`, `#72`, `#103`).
///
/// Built once per `(Module, File)` pair and safe to share across threads
/// (`Sync`). Lookups run in `O(1)` amortized time for strings (with zero
/// per-string heap allocations for borrowed MUTF-8 entries) and `O(1)`
/// worst-case array indexing for methods and pre-memoized `ConstId` literal
/// shapes.
pub struct EntityResolver<'a> {
    module: &'a Module,
    file: &'a File,
    index: BaseEntityIndex,
}

impl<'a> EntityResolver<'a> {
    /// Index `file`'s string, method, and literal-array tables once for
    /// `module`.
    pub fn new(module: &'a Module, file: &'a File) -> Self {
        let index = BaseEntityIndex::from_file(module, file);
        Self {
            module,
            file,
            index,
        }
    }

    /// Relocate a lowered function's borrowed [`LayoutResult`] into an
    /// encodable [`MethodBody`].
    pub fn to_method_body(
        &self,
        func_id: FuncId,
        result: &LayoutResult,
    ) -> Result<MethodBody, LowerError> {
        let param_count = self
            .module
            .func(func_id)
            .map(|f| f.params.len())
            .unwrap_or_default();

        let (bytecodes, entities) =
            relocate_and_compact_entities(func_id, &result.bytecodes, |kind, raw| {
                self.resolve_entity_operand(func_id, kind, raw)
            })?;

        let try_blocks = self.resolve_try_blocks(&result.try_blocks, func_id)?;

        Ok(MethodBody {
            num_vregs: u32::from(result.num_regs),
            num_args: param_count as u32,
            code: MethodCode::Decoded(bytecodes),
            entities,
            try_blocks,
            ic_size: Some(result.ic_size),
        })
    }

    /// Relocate an owned [`LayoutResult`] in-place into an encodable
    /// [`MethodBody`], moving `result.bytecodes` directly into
    /// [`MethodCode::Decoded`] without cloning (`#84`).
    pub fn into_method_body(
        &self,
        func_id: FuncId,
        mut result: LayoutResult,
    ) -> Result<MethodBody, LowerError> {
        let param_count = self
            .module
            .func(func_id)
            .map(|f| f.params.len())
            .unwrap_or_default();

        let entities =
            relocate_and_compact_entities_in_place(func_id, &mut result.bytecodes, |kind, raw| {
                self.resolve_entity_operand(func_id, kind, raw)
            })?;

        let try_blocks = self.resolve_try_blocks(&result.try_blocks, func_id)?;

        Ok(MethodBody {
            num_vregs: u32::from(result.num_regs),
            num_args: param_count as u32,
            code: MethodCode::Decoded(result.bytecodes),
            entities,
            try_blocks,
            ic_size: Some(result.ic_size),
        })
    }

    fn resolve_entity_operand(
        &self,
        func_id: FuncId,
        kind: EntityKind,
        raw: u32,
    ) -> Result<EntityRef, LowerError> {
        match kind {
            EntityKind::StringId => {
                self.string_ref(Sym::new(raw))
                    .ok_or(LowerError::UntraceableEntity {
                        func: func_id,
                        kind,
                        raw,
                    })
            }
            EntityKind::MethodId => {
                self.method_ref(FuncId::new(raw))
                    .ok_or(LowerError::UntraceableEntity {
                        func: func_id,
                        kind,
                        raw,
                    })
            }
            EntityKind::LiteralarrayId => {
                self.literal_array_ref(ConstId::new(raw))
                    .ok_or(LowerError::UntraceableEntity {
                        func: func_id,
                        kind,
                        raw,
                    })
            }
        }
    }

    /// [`Sym`] → interned [`StringId`] in `file.strings` matching exact MUTF-8 wire bytes.
    pub(crate) fn string_id(&self, sym: Sym) -> Option<StringId> {
        self.index.string_id(self.module, &self.file.strings, sym)
    }

    /// [`Sym`] → [`EntityRef::String`] carrying preserved `source_offset` when known.
    pub(crate) fn string_ref(&self, sym: Sym) -> Option<EntityRef> {
        self.index.string_ref(self.module, &self.file.strings, sym)
    }

    /// [`FuncId`] → [`EntityRef::Method`] at that dense function-table index.
    pub(crate) fn method_ref(&self, func: FuncId) -> Option<EntityRef> {
        self.index.method_ref(func)
    }

    /// [`ConstId`] (a literal shape) → smallest matching [`LiteralArrayIdx`] in `file`.
    pub(crate) fn literal_array_idx(&self, shape: ConstId) -> Option<LiteralArrayIdx> {
        self.index.literal_array_idx(shape)
    }

    /// [`ConstId`] (a literal shape) → [`EntityRef::LiteralArray`].
    pub(crate) fn literal_array_ref(&self, shape: ConstId) -> Option<EntityRef> {
        self.literal_array_idx(shape).map(EntityRef::LiteralArray)
    }

    /// Convert [`LoweredTryBlock`]s (`ClassId` catch types) into container
    /// [`TryBlock`]s (`StringId` class descriptors).
    pub(crate) fn resolve_try_blocks(
        &self,
        lowered: &[LoweredTryBlock],
        func_id: FuncId,
    ) -> Result<Vec<TryBlock>, LowerError> {
        let mut out = Vec::with_capacity(lowered.len());
        for tb in lowered {
            let mut catches = Vec::with_capacity(tb.catches.len());
            for c in &tb.catches {
                let type_class = match c.type_class {
                    None => None,
                    Some(cid) => {
                        let cls = self
                            .module
                            .class(cid)
                            .ok_or(LowerError::UntraceableEntity {
                                func: func_id,
                                kind: EntityKind::StringId,
                                raw: cid.0,
                            })?;
                        let sid = self.string_id(cls.descriptor).ok_or(
                            LowerError::UntraceableEntity {
                                func: func_id,
                                kind: EntityKind::StringId,
                                raw: cls.descriptor.0,
                            },
                        )?;
                        Some(sid)
                    }
                };
                catches.push(CatchBlock {
                    type_class,
                    handler: c.handler,
                    len: c.len,
                });
            }
            out.push(TryBlock {
                start: tb.start,
                len: tb.len,
                catches,
            });
        }
        Ok(out)
    }
}

/// Wrapper kind when pushing a nested shape child onto the explicit workstack.
#[derive(Clone, Copy)]
enum NestedShapeWrap {
    Array,
    BufferRef { wrapper_usize: usize },
}

enum ConstShapeCursor<'m> {
    Array {
        items: &'m [ConstId],
        next: usize,
    },
    Object {
        keys: &'m [ConstId],
        values: &'m [ConstId],
        next: usize,
    },
}

impl<'m> ConstShapeCursor<'m> {
    fn from_const(c: &'m Const) -> Option<(Self, usize)> {
        match c {
            Const::ArrayLiteral(items) => Some((Self::Array { items, next: 0 }, items.len())),
            Const::ObjectLiteral { keys, values } if keys.len() == values.len() => Some((
                Self::Object {
                    keys,
                    values,
                    next: 0,
                },
                keys.len() * 2,
            )),
            _ => None,
        }
    }

    fn next_id(&mut self) -> Option<ConstId> {
        match self {
            Self::Array { items, next } => {
                let id = *items.get(*next)?;
                *next += 1;
                Some(id)
            }
            Self::Object { keys, values, next } => {
                let pair_idx = *next / 2;
                let id = if *next % 2 == 0 {
                    *keys.get(pair_idx)?
                } else {
                    *values.get(pair_idx)?
                };
                *next += 1;
                Some(id)
            }
        }
    }
}

struct ConstShapeFrame<'m> {
    cid_usize: usize,
    parent_wrap: Option<NestedShapeWrap>,
    cursor: ConstShapeCursor<'m>,
    items: Vec<FlatLitElem>,
}

fn wrap_flat_elem(wrap: NestedShapeWrap, id: ShapeId) -> FlatLitElem {
    match wrap {
        NestedShapeWrap::Array => FlatLitElem::Array(id),
        NestedShapeWrap::BufferRef { .. } => FlatLitElem::LiteralBufferRef(id),
    }
}

/// Convert a homogeneous [`Const::TypedArrayLiteral`] into its tag-exact
/// [`FlatLitElem::Array*`] payload.
fn const_typed_array_elems(
    module: &Module,
    tag: TypedArrayTag,
    items: &[ConstId],
) -> Option<FlatLitElem> {
    match tag {
        TypedArrayTag::U1 => {
            let mut out = Vec::with_capacity(items.len());
            for &cid in items {
                let b = match module.consts.get(cid)? {
                    Const::Bool(b) => *b,
                    Const::Int8(n) if *n <= 1 => *n != 0,
                    Const::Int32(n) if *n <= 1 => *n != 0,
                    _ => return None,
                };
                out.push(b);
            }
            Some(FlatLitElem::ArrayU1(out.into()))
        }
        TypedArrayTag::U8 => {
            let mut out = Vec::with_capacity(items.len());
            for &cid in items {
                let v = match module.consts.get(cid)? {
                    Const::Int8(n) => *n,
                    Const::Int32(n) => u8::try_from(*n).ok()?,
                    Const::UInt64(n) => u8::try_from(*n).ok()?,
                    Const::Int64(n) => u8::try_from(*n).ok()?,
                    _ => return None,
                };
                out.push(v);
            }
            Some(FlatLitElem::ArrayU8(out.into()))
        }
        TypedArrayTag::I8 => {
            let mut out = Vec::with_capacity(items.len());
            for &cid in items {
                let v = match module.consts.get(cid)? {
                    Const::Int8(n) => *n as i8,
                    Const::Int32(n) => i8::try_from(*n as i32).ok()?,
                    Const::Int64(n) => i8::try_from(*n).ok()?,
                    _ => return None,
                };
                out.push(v);
            }
            Some(FlatLitElem::ArrayI8(out.into()))
        }
        TypedArrayTag::U16 => {
            let mut out = Vec::with_capacity(items.len());
            for &cid in items {
                let v = match module.consts.get(cid)? {
                    Const::Int8(n) => u16::from(*n),
                    Const::Int32(n) => u16::try_from(*n).ok()?,
                    Const::UInt64(n) => u16::try_from(*n).ok()?,
                    Const::Int64(n) => u16::try_from(*n).ok()?,
                    _ => return None,
                };
                out.push(v);
            }
            Some(FlatLitElem::ArrayU16(out.into()))
        }
        TypedArrayTag::I16 => {
            let mut out = Vec::with_capacity(items.len());
            for &cid in items {
                let v = match module.consts.get(cid)? {
                    Const::Int8(n) => i16::from(*n as i8),
                    Const::Int32(n) => i16::try_from(*n as i32).ok()?,
                    Const::Int64(n) => i16::try_from(*n).ok()?,
                    _ => return None,
                };
                out.push(v);
            }
            Some(FlatLitElem::ArrayI16(out.into()))
        }
        TypedArrayTag::U32 => {
            let mut out = Vec::with_capacity(items.len());
            for &cid in items {
                let v = match module.consts.get(cid)? {
                    Const::Int8(n) => u32::from(*n),
                    Const::Int32(n) => *n,
                    Const::UInt64(n) => u32::try_from(*n).ok()?,
                    Const::Int64(n) => u32::try_from(*n).ok()?,
                    _ => return None,
                };
                out.push(v);
            }
            Some(FlatLitElem::ArrayU32(out.into()))
        }
        TypedArrayTag::I32 => {
            let mut out = Vec::with_capacity(items.len());
            for &cid in items {
                let v = match module.consts.get(cid)? {
                    Const::Int8(n) => i32::from(*n as i8),
                    Const::Int32(n) => *n as i32,
                    Const::Int64(n) => i32::try_from(*n).ok()?,
                    _ => return None,
                };
                out.push(v);
            }
            Some(FlatLitElem::ArrayI32(out.into()))
        }
        TypedArrayTag::U64 => {
            let mut out = Vec::with_capacity(items.len());
            for &cid in items {
                let v = match module.consts.get(cid)? {
                    Const::UInt64(n) => *n,
                    Const::Int64(n) => u64::try_from(*n).ok()?,
                    Const::Int32(n) => u64::from(*n),
                    Const::Int8(n) => u64::from(*n),
                    _ => return None,
                };
                out.push(v);
            }
            Some(FlatLitElem::ArrayU64(out.into()))
        }
        TypedArrayTag::I64 => {
            let mut out = Vec::with_capacity(items.len());
            for &cid in items {
                let v = match module.consts.get(cid)? {
                    Const::Int64(n) => *n,
                    Const::UInt64(n) => i64::try_from(*n).ok()?,
                    Const::Int32(n) => i64::from(*n as i32),
                    Const::Int8(n) => i64::from(*n as i8),
                    _ => return None,
                };
                out.push(v);
            }
            Some(FlatLitElem::ArrayI64(out.into()))
        }
        TypedArrayTag::F32 => {
            let mut out = Vec::with_capacity(items.len());
            for &cid in items {
                let bits = match module.consts.get(cid)? {
                    Const::Float32(b) => *b,
                    Const::Number(b) => (f64::from_bits(*b) as f32).to_bits(),
                    _ => return None,
                };
                out.push(bits);
            }
            Some(FlatLitElem::ArrayF32(out.into()))
        }
        TypedArrayTag::F64 => {
            let mut out = Vec::with_capacity(items.len());
            for &cid in items {
                let bits = match module.consts.get(cid)? {
                    Const::Number(b) => *b,
                    Const::Float32(b) => f64::from(f32::from_bits(*b)).to_bits(),
                    _ => return None,
                };
                out.push(bits);
            }
            Some(FlatLitElem::ArrayF64(out.into()))
        }
        TypedArrayTag::String => {
            let mut out = Vec::with_capacity(items.len());
            for &cid in items {
                let Const::String(sym) = module.consts.get(cid)? else {
                    return None;
                };
                out.push(*sym);
            }
            Some(FlatLitElem::ArrayString(out.into()))
        }
    }
}

fn get_or_compute_inline_typed_array(
    module: &Module,
    inline_typed: &mut HashMap<ConstId, Option<FlatLitElem>>,
    cid: ConstId,
    tag: TypedArrayTag,
    items: &[ConstId],
) -> Option<FlatLitElem> {
    if let Some(cached) = inline_typed.get(&cid) {
        return cached.clone();
    }
    let computed = const_typed_array_elems(module, tag, items);
    inline_typed.insert(cid, computed.clone());
    computed
}

fn finish_const_wrappers(
    state: &mut [u8],
    resolved: &mut [Option<ShapeId>],
    wrappers: &[usize],
    val: Option<ShapeId>,
) {
    for &u in wrappers {
        state[u] = 2;
        resolved[u] = val;
    }
}

fn abort_const_stack(
    state: &mut [u8],
    resolved: &mut [Option<ShapeId>],
    wrappers: &[usize],
    cur: ConstShapeFrame<'_>,
    stack: Vec<ConstShapeFrame<'_>>,
) {
    state[cur.cid_usize] = 2;
    resolved[cur.cid_usize] = None;
    if let Some(NestedShapeWrap::BufferRef { wrapper_usize }) = cur.parent_wrap {
        state[wrapper_usize] = 2;
        resolved[wrapper_usize] = None;
    }
    for f in stack {
        state[f.cid_usize] = 2;
        resolved[f.cid_usize] = None;
        if let Some(NestedShapeWrap::BufferRef { wrapper_usize }) = f.parent_wrap {
            state[wrapper_usize] = 2;
            resolved[wrapper_usize] = None;
        }
    }
    finish_const_wrappers(state, resolved, wrappers, None);
}

/// Precompute `ConstId -> Option<LiteralArrayIdx>` across `0..module.consts.len()`
/// in `O(|ConstPool|)` total time and `O(1)` call stack (`#103`), visiting each
/// `ConstId` and `ConstId -> ConstId` edge at most once even on deep diamond DAGs.
fn build_const_literal_index(
    module: &Module,
    interner: &HashMap<Vec<FlatLitElem>, ShapeId>,
    shape_to_min_index: &HashMap<ShapeId, LiteralArrayIdx>,
) -> Vec<Option<LiteralArrayIdx>> {
    if shape_to_min_index.is_empty() {
        return Vec::new();
    }
    let num_consts = module.consts.len();
    // `0` = unvisited, `1` = active on workstack (cycle guard), `2` = finished.
    let mut state: Vec<u8> = vec![0; num_consts];
    let mut resolved: Vec<Option<ShapeId>> = vec![None; num_consts];
    let mut inline_typed: HashMap<ConstId, Option<FlatLitElem>> = HashMap::new();

    for idx in 0..num_consts {
        if state[idx] == 0 {
            let _ = resolve_const_shape_id(
                module,
                interner,
                &mut state,
                &mut resolved,
                &mut inline_typed,
                ConstId::new(idx as u32),
            );
        }
    }

    resolved
        .into_iter()
        .map(|opt_sid| opt_sid.and_then(|sid| shape_to_min_index.get(&sid).copied()))
        .collect()
}

/// Iteratively dereference a pooled literal shape into its hash-consed
/// [`ShapeId`] inside `interner`, memoizing both `Some(ShapeId)` and `None`
/// across `state` / `resolved` so shared diamond `ConstId` DAGs never re-walk
/// subgraphs (`O(1)` call stack, `#103`).
fn resolve_const_shape_id(
    module: &Module,
    interner: &HashMap<Vec<FlatLitElem>, ShapeId>,
    state: &mut [u8],
    resolved: &mut [Option<ShapeId>],
    inline_typed: &mut HashMap<ConstId, Option<FlatLitElem>>,
    root: ConstId,
) -> Option<ShapeId> {
    let root_usize = root.index();
    let (Some(first_const), Some(&first_state)) = (module.consts.get(root), state.get(root_usize))
    else {
        return None;
    };
    match first_state {
        2 => return resolved[root_usize],
        1 => return None,
        _ => {}
    }
    if !matches!(
        first_const,
        Const::ArrayLiteral(_)
            | Const::ObjectLiteral { .. }
            | Const::TypedArrayLiteral { .. }
            | Const::LiteralBufferRef(_)
    ) {
        state[root_usize] = 2;
        resolved[root_usize] = None;
        return None;
    }

    let mut wrapper_chain: Vec<usize> = Vec::new();
    let mut actual_root = root;
    let root_const = loop {
        let cur_usize = actual_root.index();
        let (Some(c), Some(&cur_state)) = (module.consts.get(actual_root), state.get(cur_usize))
        else {
            finish_const_wrappers(state, resolved, &wrapper_chain, None);
            return None;
        };
        match cur_state {
            2 => {
                let res = resolved[cur_usize];
                finish_const_wrappers(state, resolved, &wrapper_chain, res);
                return res;
            }
            1 => {
                finish_const_wrappers(state, resolved, &wrapper_chain, None);
                return None;
            }
            _ => {}
        }
        match c {
            Const::LiteralBufferRef(inner) => {
                state[cur_usize] = 1;
                wrapper_chain.push(cur_usize);
                actual_root = *inner;
            }
            other => break other,
        }
    };

    let actual_usize = actual_root.index();
    if let Const::TypedArrayLiteral { tag, items } = root_const {
        let elem_opt =
            get_or_compute_inline_typed_array(module, inline_typed, actual_root, *tag, items);
        let res = elem_opt.and_then(|elem| interner.get(&vec![elem]).copied());
        state[actual_usize] = 2;
        resolved[actual_usize] = res;
        finish_const_wrappers(state, resolved, &wrapper_chain, res);
        return res;
    }

    let Some((root_cursor, root_cap)) = ConstShapeCursor::from_const(root_const) else {
        state[actual_usize] = 2;
        resolved[actual_usize] = None;
        finish_const_wrappers(state, resolved, &wrapper_chain, None);
        return None;
    };

    state[actual_usize] = 1;
    let mut stack = vec![ConstShapeFrame {
        cid_usize: actual_usize,
        parent_wrap: None,
        cursor: root_cursor,
        items: Vec::with_capacity(root_cap),
    }];

    'outer: while let Some(mut frame) = stack.pop() {
        while let Some(child_cid) = frame.cursor.next_id() {
            let child_usize = child_cid.index();
            let Some(child_const) = module.consts.get(child_cid) else {
                abort_const_stack(state, resolved, &wrapper_chain, frame, stack);
                return None;
            };
            if let Const::TypedArrayLiteral { tag, items } = child_const {
                let Some(elem) =
                    get_or_compute_inline_typed_array(module, inline_typed, child_cid, *tag, items)
                else {
                    abort_const_stack(state, resolved, &wrapper_chain, frame, stack);
                    return None;
                };
                frame.items.push(elem);
                continue;
            }

            let nested = match child_const {
                Const::ArrayLiteral(_) | Const::ObjectLiteral { .. } => {
                    Some((child_cid, child_const, NestedShapeWrap::Array))
                }
                Const::LiteralBufferRef(inner_cid) => {
                    if state[child_usize] == 1 {
                        abort_const_stack(state, resolved, &wrapper_chain, frame, stack);
                        return None;
                    }
                    let Some(inner_const) = module.consts.get(*inner_cid) else {
                        state[child_usize] = 2;
                        resolved[child_usize] = None;
                        abort_const_stack(state, resolved, &wrapper_chain, frame, stack);
                        return None;
                    };
                    let inner_usize = inner_cid.index();
                    if let Const::TypedArrayLiteral { tag, items } = inner_const {
                        let id_opt = match state[inner_usize] {
                            2 => resolved[inner_usize],
                            1 => None,
                            _ => {
                                let elem_opt = get_or_compute_inline_typed_array(
                                    module,
                                    inline_typed,
                                    *inner_cid,
                                    *tag,
                                    items,
                                );
                                let computed =
                                    elem_opt.and_then(|elem| interner.get(&vec![elem]).copied());
                                state[inner_usize] = 2;
                                resolved[inner_usize] = computed;
                                computed
                            }
                        };
                        state[child_usize] = 2;
                        resolved[child_usize] = id_opt;
                        let Some(child_id) = id_opt else {
                            abort_const_stack(state, resolved, &wrapper_chain, frame, stack);
                            return None;
                        };
                        frame.items.push(FlatLitElem::LiteralBufferRef(child_id));
                        continue;
                    }
                    if !matches!(
                        inner_const,
                        Const::ArrayLiteral(_) | Const::ObjectLiteral { .. }
                    ) {
                        abort_const_stack(state, resolved, &wrapper_chain, frame, stack);
                        return None;
                    }
                    Some((
                        *inner_cid,
                        inner_const,
                        NestedShapeWrap::BufferRef {
                            wrapper_usize: child_usize,
                        },
                    ))
                }
                _ => None,
            };

            if let Some((target_cid, target_const, wrap)) = nested {
                let target_usize = target_cid.index();
                match state[target_usize] {
                    2 => {
                        let Some(cached_id) = resolved[target_usize] else {
                            if let NestedShapeWrap::BufferRef { wrapper_usize } = wrap {
                                state[wrapper_usize] = 2;
                                resolved[wrapper_usize] = None;
                            }
                            abort_const_stack(state, resolved, &wrapper_chain, frame, stack);
                            return None;
                        };
                        if let NestedShapeWrap::BufferRef { wrapper_usize } = wrap {
                            state[wrapper_usize] = 2;
                            resolved[wrapper_usize] = Some(cached_id);
                        }
                        frame.items.push(wrap_flat_elem(wrap, cached_id));
                        continue;
                    }
                    1 => {
                        if let NestedShapeWrap::BufferRef { wrapper_usize } = wrap {
                            state[wrapper_usize] = 2;
                            resolved[wrapper_usize] = None;
                        }
                        abort_const_stack(state, resolved, &wrapper_chain, frame, stack);
                        return None;
                    }
                    _ => {}
                }
                let Some((child_cursor, child_cap)) = ConstShapeCursor::from_const(target_const)
                else {
                    state[target_usize] = 2;
                    resolved[target_usize] = None;
                    if let NestedShapeWrap::BufferRef { wrapper_usize } = wrap {
                        state[wrapper_usize] = 2;
                        resolved[wrapper_usize] = None;
                    }
                    abort_const_stack(state, resolved, &wrapper_chain, frame, stack);
                    return None;
                };
                if let NestedShapeWrap::BufferRef { wrapper_usize } = wrap {
                    state[wrapper_usize] = 1;
                }
                state[target_usize] = 1;
                stack.push(frame);
                stack.push(ConstShapeFrame {
                    cid_usize: target_usize,
                    parent_wrap: Some(wrap),
                    cursor: child_cursor,
                    items: Vec::with_capacity(child_cap),
                });
                continue 'outer;
            }

            let scalar = match child_const {
                Const::Bool(b) => FlatLitElem::Bool(*b),
                Const::Int8(n) => FlatLitElem::Int8(*n),
                Const::Int32(n) => FlatLitElem::Int32(*n),
                Const::Float32(bits) => FlatLitElem::Float32(*bits),
                Const::Number(bits) => FlatLitElem::Double(*bits),
                Const::Accessor(n) => FlatLitElem::Accessor(*n),
                Const::MethodAffiliate(n) => FlatLitElem::MethodAffiliate(*n),
                Const::BuiltinTypeIndex(n) => FlatLitElem::BuiltinTypeIndex(*n),
                Const::EtsImplements(s) => FlatLitElem::EtsImplements(*s),
                Const::String(s) => FlatLitElem::String(*s),
                Const::MethodRef { func, kind } => FlatLitElem::MethodRef {
                    func: *func,
                    kind: *kind,
                },
                Const::LitNull(n) => FlatLitElem::LitNull(*n),
                Const::Null => FlatLitElem::LitNull(0),
                Const::Undefined
                | Const::Hole
                | Const::Int64(_)
                | Const::UInt64(_)
                | Const::BigInt(_)
                | Const::ArrayLiteral(_)
                | Const::TypedArrayLiteral { .. }
                | Const::ObjectLiteral { .. }
                | Const::LiteralBufferRef(_) => {
                    abort_const_stack(state, resolved, &wrapper_chain, frame, stack);
                    return None;
                }
            };
            frame.items.push(scalar);
        }

        let Some(&shape_id) = interner.get(&frame.items) else {
            abort_const_stack(state, resolved, &wrapper_chain, frame, stack);
            return None;
        };
        state[frame.cid_usize] = 2;
        resolved[frame.cid_usize] = Some(shape_id);
        if let Some(NestedShapeWrap::BufferRef { wrapper_usize }) = frame.parent_wrap {
            state[wrapper_usize] = 2;
            resolved[wrapper_usize] = Some(shape_id);
        }
        if let Some(parent) = stack.last_mut() {
            let wrap = frame.parent_wrap.unwrap_or(NestedShapeWrap::Array);
            parent.items.push(wrap_flat_elem(wrap, shape_id));
        } else {
            finish_const_wrappers(state, resolved, &wrapper_chain, Some(shape_id));
            return Some(shape_id);
        }
    }
    None
}

#[derive(Clone, Copy)]
enum FileNestedWrap {
    Array,
    BufferRef,
}

struct LitArrayFrame {
    idx_usize: usize,
    parent_wrap: Option<FileNestedWrap>,
    next_elem: usize,
    items: Vec<FlatLitElem>,
}

fn wrap_file_elem(wrap: FileNestedWrap, id: ShapeId) -> FlatLitElem {
    match wrap {
        FileNestedWrap::Array => FlatLitElem::Array(id),
        FileNestedWrap::BufferRef => FlatLitElem::LiteralBufferRef(id),
    }
}

/// Convert `file.literal_arrays[table_idx]` into its hash-consed [`ShapeId`]
/// iteratively on an explicit heap stack (`O(1)` call stack, cycle-guarded).
fn intern_file_literal_array(
    module: &Module,
    file: &File,
    method_count: usize,
    state: &mut [u8],
    resolved: &mut [Option<ShapeId>],
    interner: &mut HashMap<Vec<FlatLitElem>, ShapeId>,
    table_idx: u32,
) -> Option<ShapeId> {
    let root_usize = table_idx as usize;
    let root_la = file.literal_arrays.get(root_usize)?;
    match state[root_usize] {
        2 => return resolved[root_usize],
        1 => return None,
        _ => {}
    }
    state[root_usize] = 1;
    let mut stack = vec![LitArrayFrame {
        idx_usize: root_usize,
        parent_wrap: None,
        next_elem: 0,
        items: Vec::with_capacity(root_la.values.len()),
    }];

    'outer: while let Some(mut frame) = stack.pop() {
        while frame.next_elem < file.literal_arrays[frame.idx_usize].values.len() {
            let v = &file.literal_arrays[frame.idx_usize].values[frame.next_elem];
            frame.next_elem += 1;
            let nested = match v {
                LiteralValue::LiteralArray(idx) => Some((idx.0, FileNestedWrap::Array)),
                LiteralValue::LiteralBufferIndex(idx) => Some((idx.0, FileNestedWrap::BufferRef)),
                _ => None,
            };

            if let Some((child_idx, wrap)) = nested {
                let child_usize = child_idx as usize;
                let Some(child_la) = file.literal_arrays.get(child_usize) else {
                    abort_lit_stack(state, resolved, frame, stack);
                    return None;
                };
                match state[child_usize] {
                    2 => {
                        let Some(child_id) = resolved[child_usize] else {
                            abort_lit_stack(state, resolved, frame, stack);
                            return None;
                        };
                        frame.items.push(wrap_file_elem(wrap, child_id));
                    }
                    1 => {
                        abort_lit_stack(state, resolved, frame, stack);
                        return None;
                    }
                    _ => {
                        state[child_usize] = 1;
                        let child_cap = child_la.values.len();
                        stack.push(frame);
                        stack.push(LitArrayFrame {
                            idx_usize: child_usize,
                            parent_wrap: Some(wrap),
                            next_elem: 0,
                            items: Vec::with_capacity(child_cap),
                        });
                        continue 'outer;
                    }
                }
            } else {
                let Some(scalar) = scalar_literal_value_elem(module, file, method_count, v) else {
                    abort_lit_stack(state, resolved, frame, stack);
                    return None;
                };
                frame.items.push(scalar);
            }
        }

        let next_id = ShapeId(interner.len() as u32);
        let shape_id = *interner.entry(frame.items).or_insert(next_id);
        state[frame.idx_usize] = 2;
        resolved[frame.idx_usize] = Some(shape_id);
        if let Some(parent) = stack.last_mut() {
            let wrap = frame.parent_wrap.unwrap_or(FileNestedWrap::Array);
            parent.items.push(wrap_file_elem(wrap, shape_id));
        } else {
            return Some(shape_id);
        }
    }
    None
}

fn abort_lit_stack(
    state: &mut [u8],
    resolved: &mut [Option<ShapeId>],
    cur: LitArrayFrame,
    stack: Vec<LitArrayFrame>,
) {
    state[cur.idx_usize] = 2;
    resolved[cur.idx_usize] = None;
    for f in stack {
        state[f.idx_usize] = 2;
        resolved[f.idx_usize] = None;
    }
}

fn lookup_sym_in_module(module: &Module, file: &File, sid: StringId) -> Option<Sym> {
    if let Some(raw) = file.strings.raw_mutf8(sid) {
        module.sym.get_raw_mutf8(raw)
    } else {
        file.strings.as_str(sid).and_then(|s| module.sym.get(s))
    }
}

fn scalar_literal_value_elem(
    module: &Module,
    file: &File,
    method_count: usize,
    v: &LiteralValue,
) -> Option<FlatLitElem> {
    let method_elem = |midx: MethodIdx, kind: LitMethodKind| -> Option<FlatLitElem> {
        (midx.index() < method_count).then_some(FlatLitElem::MethodRef {
            func: FuncId::new(midx.0),
            kind,
        })
    };
    match v {
        LiteralValue::Bool(vb) => Some(FlatLitElem::Bool(*vb)),
        LiteralValue::Integer8(n) => Some(FlatLitElem::Int8(*n)),
        LiteralValue::Integer(n) => Some(FlatLitElem::Int32(*n)),
        LiteralValue::Float(x) => Some(FlatLitElem::Float32(x.to_bits())),
        LiteralValue::Double(x) => Some(FlatLitElem::Double(x.to_bits())),
        LiteralValue::Accessor(n) => Some(FlatLitElem::Accessor(*n)),
        LiteralValue::MethodAffiliate(n) => Some(FlatLitElem::MethodAffiliate(*n)),
        LiteralValue::BuiltinTypeIndex(n) => Some(FlatLitElem::BuiltinTypeIndex(*n)),
        LiteralValue::String(sid) => {
            lookup_sym_in_module(module, file, *sid).map(FlatLitElem::String)
        }
        LiteralValue::EtsImplements(sid) => {
            lookup_sym_in_module(module, file, *sid).map(FlatLitElem::EtsImplements)
        }
        LiteralValue::Method(midx) => method_elem(*midx, LitMethodKind::Method),
        LiteralValue::GeneratorMethod(midx) => method_elem(*midx, LitMethodKind::GeneratorMethod),
        LiteralValue::AsyncGeneratorMethod(midx) => {
            method_elem(*midx, LitMethodKind::AsyncGeneratorMethod)
        }
        LiteralValue::Getter(midx) => method_elem(*midx, LitMethodKind::Getter),
        LiteralValue::Setter(midx) => method_elem(*midx, LitMethodKind::Setter),
        LiteralValue::NullValue(n) => Some(FlatLitElem::LitNull(*n)),
        LiteralValue::ArrayU1(vals) => Some(FlatLitElem::ArrayU1(vals.as_slice().into())),
        LiteralValue::ArrayU8(vals) => Some(FlatLitElem::ArrayU8(vals.as_slice().into())),
        LiteralValue::ArrayI8(vals) => Some(FlatLitElem::ArrayI8(vals.as_slice().into())),
        LiteralValue::ArrayU16(vals) => Some(FlatLitElem::ArrayU16(vals.as_slice().into())),
        LiteralValue::ArrayI16(vals) => Some(FlatLitElem::ArrayI16(vals.as_slice().into())),
        LiteralValue::ArrayU32(vals) => Some(FlatLitElem::ArrayU32(vals.as_slice().into())),
        LiteralValue::ArrayI32(vals) => Some(FlatLitElem::ArrayI32(vals.as_slice().into())),
        LiteralValue::ArrayU64(vals) => Some(FlatLitElem::ArrayU64(vals.as_slice().into())),
        LiteralValue::ArrayI64(vals) => Some(FlatLitElem::ArrayI64(vals.as_slice().into())),
        LiteralValue::ArrayF32(vals) => Some(FlatLitElem::ArrayF32(
            vals.iter().map(|f| f.to_bits()).collect::<Vec<_>>().into(),
        )),
        LiteralValue::ArrayF64(vals) => Some(FlatLitElem::ArrayF64(
            vals.iter().map(|f| f.to_bits()).collect::<Vec<_>>().into(),
        )),
        LiteralValue::ArrayString(sids) => {
            let mut syms = Vec::with_capacity(sids.len());
            for &sid in sids {
                syms.push(lookup_sym_in_module(module, file, sid)?);
            }
            Some(FlatLitElem::ArrayString(syms.into()))
        }
        LiteralValue::LiteralArray(_) | LiteralValue::LiteralBufferIndex(_) => None,
    }
}

/// Resolve every entity operand in `bytecodes` in-place through `resolve` and
/// compact module-global `EntityId(u32)` values into method-local `u16`
/// placeholder indices (`0, 1, 2, …` per [`EntityKind`] in first-appearance
/// order, `#32`, `#49`, `#84`).
///
/// Populates [`MethodEntities`] directly in canonical `(kind as u8, local_id)`
/// ascending order (`O(1)` append fast path, zero `HashMap` bucket overhead).
pub(crate) fn relocate_and_compact_entities_in_place(
    func_id: FuncId,
    bytecodes: &mut [Bytecode],
    mut resolve: impl FnMut(EntityKind, u32) -> Result<EntityRef, LowerError>,
) -> Result<MethodEntities, LowerError> {
    let mut local_ids: HashMap<(EntityKind, u32), u16> = HashMap::new();
    let mut strings_out: Vec<EntityRef> = Vec::new();
    let mut methods_out: Vec<EntityRef> = Vec::new();
    let mut literals_out: Vec<EntityRef> = Vec::new();

    for bc in bytecodes {
        let expected_len = bc.entity_operands().len();
        let mut visited = 0usize;
        for_each_entity_operand_mut(bc, |kind, id_mut| {
            visited += 1;
            let raw = id_mut.0;
            let local_id = if let Some(&existing) = local_ids.get(&(kind, raw)) {
                existing
            } else {
                let entity_ref = resolve(kind, raw)?;
                let bucket = match kind {
                    EntityKind::StringId => &mut strings_out,
                    EntityKind::MethodId => &mut methods_out,
                    EntityKind::LiteralarrayId => &mut literals_out,
                };
                let assigned = u16::try_from(bucket.len())
                    .map_err(|_| LowerError::EntityIndexOverflow(func_id))?;
                bucket.push(entity_ref);
                local_ids.insert((kind, raw), assigned);
                assigned
            };
            *id_mut = EntityId(u32::from(local_id));
            Ok(())
        })?;
        if visited != expected_len || bc.entity_operands().len() != expected_len {
            return Err(LowerError::EntityOperandMismatch {
                func: func_id,
                mnemonic: bc.mnemonic().to_string(),
                expected: expected_len,
                visited,
            });
        }
    }

    let total = strings_out.len() + methods_out.len() + literals_out.len();
    let mut entities = MethodEntities::with_capacity(total);
    let mut kind_buckets = [
        (EntityKind::StringId, strings_out),
        (EntityKind::MethodId, methods_out),
        (EntityKind::LiteralarrayId, literals_out),
    ];
    kind_buckets.sort_by_key(|(k, _)| *k as u8);
    for (kind, bucket) in kind_buckets {
        for (idx, eref) in bucket.into_iter().enumerate() {
            entities.insert((kind, idx as u32), eref);
        }
    }

    Ok(entities)
}

/// Clone `bytecodes` and relocate/compact its entity operands via
/// [`relocate_and_compact_entities_in_place`].
pub(crate) fn relocate_and_compact_entities(
    func_id: FuncId,
    bytecodes: &[Bytecode],
    resolve: impl FnMut(EntityKind, u32) -> Result<EntityRef, LowerError>,
) -> Result<(Vec<Bytecode>, MethodEntities), LowerError> {
    let mut out_bytecodes = bytecodes.to_vec();
    let entities = relocate_and_compact_entities_in_place(func_id, &mut out_bytecodes, resolve)?;
    Ok((out_bytecodes, entities))
}

/// Visit every [`EntityId`] operand of `bc` mutably in ISA signature order,
/// matching `erek_abc_isa::Bytecode::entity_operands` across all 44 entity-bearing
/// bytecode variants (including dual-entity class-definition instructions).
fn for_each_entity_operand_mut(
    bc: &mut Bytecode,
    mut f: impl FnMut(EntityKind, &mut EntityId) -> Result<(), LowerError>,
) -> Result<(), LowerError> {
    match bc {
        Bytecode::Createarraywithbuffer(_, id1)
        | Bytecode::Createobjectwithbuffer(_, id1)
        | Bytecode::Newlexenvwithname(_, id1)
        | Bytecode::WideNewlexenvwithname(_, id1)
        | Bytecode::CallruntimeCreateprivateproperty(_, id1) => {
            f(EntityKind::LiteralarrayId, id1)?;
        }
        Bytecode::Definefunc(_, id1, _)
        | Bytecode::Definemethod(_, id1, _)
        | Bytecode::DeprecatedDefineclasswithbuffer(id1, _, _, _, _) => {
            f(EntityKind::MethodId, id1)?;
        }
        Bytecode::Defineclasswithbuffer(_, id1, id2, _, _)
        | Bytecode::CallruntimeDefinesendableclass(_, id1, id2, _, _) => {
            f(EntityKind::MethodId, id1)?;
            f(EntityKind::LiteralarrayId, id2)?;
        }
        Bytecode::LdaStr(id0)
        | Bytecode::Tryldglobalbyname(_, id0)
        | Bytecode::Trystglobalbyname(_, id0)
        | Bytecode::Ldglobalvar(_, id0)
        | Bytecode::Ldobjbyname(_, id0)
        | Bytecode::Stobjbyname(_, id0, _)
        | Bytecode::Ldsuperbyname(_, id0)
        | Bytecode::Stconsttoglobalrecord(_, id0)
        | Bytecode::Sttoglobalrecord(_, id0)
        | Bytecode::Ldthisbyname(_, id0)
        | Bytecode::Stthisbyname(_, id0)
        | Bytecode::Createregexpwithliteral(_, id0, _)
        | Bytecode::Stownbyname(_, id0, _)
        | Bytecode::Stglobalvar(_, id0)
        | Bytecode::Stownbynamewithnameset(_, id0, _)
        | Bytecode::Stsuperbyname(_, id0, _)
        | Bytecode::Ldbigint(id0)
        | Bytecode::Definefieldbyname(_, id0, _)
        | Bytecode::Definepropertybyname(_, id0, _)
        | Bytecode::Callthis0withname(_, id0, _)
        | Bytecode::Callthis1withname(_, id0, _, _)
        | Bytecode::Callthis2withname(_, id0, _, _, _)
        | Bytecode::Callthis3withname(_, id0, _, _, _, _)
        | Bytecode::Callthisrangewithname(_, _, id0, _)
        | Bytecode::ThrowUndefinedifholewithname(id0)
        | Bytecode::WideCallthisrangewithname(_, id0, _)
        | Bytecode::DeprecatedGetmodulenamespace(id0)
        | Bytecode::DeprecatedStmodulevar(id0)
        | Bytecode::DeprecatedLdobjbyname(id0, _)
        | Bytecode::DeprecatedLdsuperbyname(id0, _)
        | Bytecode::DeprecatedLdmodulevar(id0, _)
        | Bytecode::DeprecatedStconsttoglobalrecord(id0)
        | Bytecode::DeprecatedStlettoglobalrecord(id0)
        | Bytecode::DeprecatedStclasstoglobalrecord(id0) => {
            f(EntityKind::StringId, id0)?;
        }
        _ => {}
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use erek_abc_isa::{Imm, Reg};

    #[test]
    fn all_44_entity_bytecode_variants_compact_above_u16_and_encode() {
        let hi_a = EntityId(70_000);
        let hi_b = EntityId(80_000);
        let r = Reg(0);
        let imm = Imm(0);
        let sample = vec![
            Bytecode::Createarraywithbuffer(imm, hi_a),
            Bytecode::Createobjectwithbuffer(imm, hi_a),
            Bytecode::Definefunc(imm, hi_a, imm),
            Bytecode::Definemethod(imm, hi_a, imm),
            Bytecode::Defineclasswithbuffer(imm, hi_a, hi_b, imm, r),
            Bytecode::LdaStr(hi_a),
            Bytecode::Tryldglobalbyname(imm, hi_a),
            Bytecode::Trystglobalbyname(imm, hi_a),
            Bytecode::Ldglobalvar(imm, hi_a),
            Bytecode::Ldobjbyname(imm, hi_b),
            Bytecode::Stobjbyname(imm, hi_a, r),
            Bytecode::Ldsuperbyname(imm, hi_a),
            Bytecode::Stconsttoglobalrecord(imm, hi_a),
            Bytecode::Sttoglobalrecord(imm, hi_a),
            Bytecode::Ldthisbyname(imm, hi_a),
            Bytecode::Stthisbyname(imm, hi_a),
            Bytecode::Createregexpwithliteral(imm, hi_a, imm),
            Bytecode::Stownbyname(imm, hi_a, r),
            Bytecode::Stglobalvar(imm, hi_a),
            Bytecode::Stownbynamewithnameset(imm, hi_a, r),
            Bytecode::Newlexenvwithname(imm, hi_b),
            Bytecode::Stsuperbyname(imm, hi_a, r),
            Bytecode::Ldbigint(hi_a),
            Bytecode::Definefieldbyname(imm, hi_a, r),
            Bytecode::Definepropertybyname(imm, hi_a, r),
            Bytecode::Callthis0withname(imm, hi_a, r),
            Bytecode::Callthis1withname(imm, hi_a, r, r),
            Bytecode::Callthis2withname(imm, hi_a, r, r, r),
            Bytecode::Callthis3withname(imm, hi_a, r, r, r, r),
            Bytecode::Callthisrangewithname(imm, imm, hi_a, r),
            Bytecode::WideNewlexenvwithname(imm, hi_a),
            Bytecode::CallruntimeCreateprivateproperty(imm, hi_a),
            Bytecode::CallruntimeDefinesendableclass(imm, hi_b, hi_a, imm, r),
            Bytecode::ThrowUndefinedifholewithname(hi_a),
            Bytecode::DeprecatedDefineclasswithbuffer(hi_a, imm, imm, r, r),
            Bytecode::WideCallthisrangewithname(imm, hi_a, r),
            Bytecode::DeprecatedGetmodulenamespace(hi_a),
            Bytecode::DeprecatedStmodulevar(hi_a),
            Bytecode::DeprecatedLdobjbyname(hi_a, r),
            Bytecode::DeprecatedLdsuperbyname(hi_a, r),
            Bytecode::DeprecatedLdmodulevar(hi_a, imm),
            Bytecode::DeprecatedStconsttoglobalrecord(hi_a),
            Bytecode::DeprecatedStlettoglobalrecord(hi_a),
            Bytecode::DeprecatedStclasstoglobalrecord(hi_a),
        ];
        assert_eq!(sample.len(), 44);

        let (compacted, entities) =
            relocate_and_compact_entities(FuncId::new(0), &sample, |kind, raw| {
                Ok(match kind {
                    EntityKind::StringId => EntityRef::string(StringId::new(raw)),
                    EntityKind::MethodId => EntityRef::Method(MethodIdx(raw)),
                    EntityKind::LiteralarrayId => EntityRef::LiteralArray(LiteralArrayIdx(raw)),
                })
            })
            .expect("compaction must succeed");
        for bc in &compacted {
            for (kind, id) in bc.entity_operands() {
                assert!(id.0 <= u32::from(u16::MAX), "uncompacted operand in {bc:?}");
                assert!(entities.contains_key(&(kind, id.0)));
            }
        }
        erek_abc_isa::encode(&compacted).expect("all compacted entity instructions must encode");
    }

    #[test]
    fn entity_index_overflow_above_65536_distinct_in_one_method_errors_loudly() {
        let bytecodes: Vec<Bytecode> = (0..=u32::from(u16::MAX) + 1)
            .map(|i| Bytecode::LdaStr(EntityId(i)))
            .collect();
        let err = relocate_and_compact_entities(FuncId::new(7), &bytecodes, |_, raw| {
            Ok(EntityRef::string(StringId::new(raw)))
        })
        .expect_err("65537 distinct strings in one method must overflow u16");
        assert!(matches!(err, LowerError::EntityIndexOverflow(f) if f == FuncId::new(7)));
    }

    #[test]
    fn entity_resolver_borrowed_mutf8_table_resolves_ascii_pua_nul_astral_and_lone_surrogates() {
        use std::collections::BTreeMap;

        use erek_abc_file::{
            AccessFlags, Annotations, Class, FileType, FunctionKind as FileFunctionKind, Method,
            ParamAnnotations, SourceLang, Type, Version,
        };
        use erek_ir::{ClassData, ClassId, FunctionData, FunctionKind};

        let mut strings = StringPool::new();
        let global_sid = strings.get_or_intern("L_GLOBAL;");
        let fn_sid = strings.get_or_intern("f");
        let ascii_sid = strings.get_or_intern("hello_ascii");
        let pua_sid = strings.get_or_intern("\u{E000}pua\u{F8FF}");
        let fffd_sid = strings.get_or_intern("\u{FFFD}\u{FFFD}\u{FFFD}");
        let nul_sid = strings.get_or_intern("nul\0mid");
        let astral_sid = strings.get_or_intern("🚀🔥");
        let raw_hi = [0xED, 0xA0, 0xB4]; // U+D834
        let raw_lo = [0xED, 0xBC, 0x86]; // U+DF06
        let lone_hi_sid = strings.intern_mutf8(&raw_hi);
        let lone_lo_sid = strings.intern_mutf8(&raw_lo);

        // Exercise `EntityResolver` after `StringPool::drop_index()` as well.
        strings.drop_index();

        // Record two different `source_offset`s for `ascii_sid` and `nul_sid`
        // across existing method entities; smallest offset must win.
        let mut ents_a = MethodEntities::with_capacity(2);
        ents_a.insert(
            (EntityKind::StringId, 0),
            EntityRef::string_with_offset(ascii_sid, 0x240),
        );
        ents_a.insert(
            (EntityKind::StringId, 1),
            EntityRef::string_with_offset(nul_sid, 0x310),
        );
        let mut ents_b = MethodEntities::with_capacity(2);
        ents_b.insert(
            (EntityKind::StringId, 0),
            EntityRef::string_with_offset(ascii_sid, 0x120),
        );
        ents_b.insert(
            (EntityKind::StringId, 1),
            EntityRef::string_with_offset(astral_sid, 0x400),
        );

        let mk_method = |entities: MethodEntities| Method {
            name: fn_sid,
            offset: 0,
            access_flags: AccessFlags::PUBLIC | AccessFlags::STATIC,
            function_kind: FileFunctionKind::Function,
            source_lang: SourceLang::EcmaScript,
            is_external: false,
            return_type: Some(Type::Tagged),
            arg_types: Vec::new(),
            body: Some(MethodBody {
                num_vregs: 0,
                num_args: 0,
                code: MethodCode::Decoded(vec![Bytecode::Returnundefined]),
                entities,
                try_blocks: Vec::new(),
                ic_size: None,
            }),
            annotations: Annotations::default(),
            param_annotations: ParamAnnotations::default(),
            debug: None,
        };

        let mut classes = BTreeMap::new();
        classes.insert(
            global_sid,
            Class {
                descriptor: global_sid,
                name: global_sid,
                access_flags: AccessFlags::PUBLIC,
                source_lang: SourceLang::EcmaScript,
                source_file: None,
                is_external: false,
                super_class: None,
                interfaces: Vec::new(),
                methods: vec![mk_method(ents_a), mk_method(ents_b)],
                fields: Vec::new(),
                annotations: Annotations::default(),
            },
        );
        let file = File {
            version: Version::new(12, 0, 6, 0),
            checksum: 0,
            size: 0,
            file_type: FileType::Dynamic,
            strings,
            classes,
            literal_arrays: Vec::new(),
            literal_array_header_offsets: Vec::new(),
        };

        let mut module = Module::new();
        let g_sym = module.sym.intern("L_GLOBAL;");
        module.classes.push(ClassData::new(g_sym, g_sym));
        let fn_sym = module.sym.intern("f");
        module.functions.push(FunctionData::new(
            ClassId::new(0),
            fn_sym,
            FunctionKind::Function,
        ));

        let sym_ascii = module.sym.intern("hello_ascii");
        let sym_pua = module.sym.intern("\u{E000}pua\u{F8FF}");
        let sym_fffd = module.sym.intern("\u{FFFD}\u{FFFD}\u{FFFD}");
        let sym_nul = module.sym.intern("nul\0mid");
        let sym_astral = module.sym.intern("🚀🔥");
        let sym_hi = module.sym.intern_raw_mutf8(&raw_hi);
        let sym_lo = module.sym.intern_raw_mutf8(&raw_lo);

        let resolver = EntityResolver::new(&module, &file);
        // Only `nul\0mid` and `"🚀🔥"` require owned MUTF-8 buffers; ASCII, PUA,
        // `U+FFFD`, and lone surrogates borrow directly with zero `Box<[u8]>`.
        assert_eq!(resolver.index.string_index.owned_mutf8.len(), 2);

        assert_eq!(
            resolver.string_ref(sym_ascii),
            Some(EntityRef::string_with_offset(ascii_sid, 0x120))
        );
        assert_eq!(
            resolver.string_ref(sym_pua),
            Some(EntityRef::string(pua_sid))
        );
        assert_eq!(
            resolver.string_ref(sym_fffd),
            Some(EntityRef::string(fffd_sid))
        );
        assert_eq!(
            resolver.string_ref(sym_nul),
            Some(EntityRef::string_with_offset(nul_sid, 0x310))
        );
        assert_eq!(
            resolver.string_ref(sym_astral),
            Some(EntityRef::string_with_offset(astral_sid, 0x400))
        );
        assert_eq!(
            resolver.string_ref(sym_hi),
            Some(EntityRef::string(lone_hi_sid))
        );
        assert_eq!(
            resolver.string_ref(sym_lo),
            Some(EntityRef::string(lone_lo_sid))
        );

        let bytecodes = vec![
            Bytecode::LdaStr(EntityId(sym_ascii.0)),
            Bytecode::LdaStr(EntityId(sym_pua.0)),
            Bytecode::LdaStr(EntityId(sym_fffd.0)),
            Bytecode::LdaStr(EntityId(sym_nul.0)),
            Bytecode::LdaStr(EntityId(sym_astral.0)),
            Bytecode::LdaStr(EntityId(sym_hi.0)),
            Bytecode::LdaStr(EntityId(sym_lo.0)),
            Bytecode::Return,
        ];
        let orig_ptr = bytecodes.as_ptr();
        let layout_for_ref = LayoutResult {
            bytecodes: bytecodes.clone(),
            try_blocks: Vec::new(),
            inst_pcs: HashMap::new(),
            num_regs: 0,
            entity_traces: HashMap::new(),
            ic_size: 0,
        };
        let layout_owned = LayoutResult {
            bytecodes,
            try_blocks: Vec::new(),
            inst_pcs: HashMap::new(),
            num_regs: 0,
            entity_traces: HashMap::new(),
            ic_size: 0,
        };

        let body_cloned = resolver
            .to_method_body(FuncId::new(0), &layout_for_ref)
            .expect("to_method_body");
        let body_owned = resolver
            .into_method_body(FuncId::new(0), layout_owned)
            .expect("into_method_body");

        assert_eq!(body_cloned.code, body_owned.code);
        assert_eq!(body_cloned.entities, body_owned.entities);
        let MethodCode::Decoded(owned_vec) = &body_owned.code else {
            panic!("expected MethodCode::Decoded");
        };
        assert_eq!(
            owned_vec.as_ptr(),
            orig_ptr,
            "into_method_body must relocate in-place without reallocating Vec<Bytecode>"
        );
    }
}
