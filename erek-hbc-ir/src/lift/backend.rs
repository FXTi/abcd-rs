//! Sequential and Rayon-parallel lifting backends (`N20` deterministic replay).
//!
//! Pre-interns container strings (`ADR-09`), `BigInt` constants, well-known JS
//! identifiers, and common scalar/literal shapes into [`SharedModuleBase`].
//! During Pass 2, [`SeqBackend`] mutates [`Module`] directly while [`ParBackend`]
//! records encounter-ordered [`FuncEvent`]s into isolated [`FuncFragment`]s
//! that replay sequentially in `0..fn_count` order via [`IdRemapper`].

use std::collections::HashMap;
use std::sync::Arc;

use erek_hbc::isa::{BigIntId, StringId};
use erek_hbc::{HbcFile, HbcString, SldValue};
use erek_ir::ssa_build::{IrArenas, LocalArenas};
use erek_ir::{
    BlockId, ClassId, Const, ConstId, ConstPool, FuncId, FunctionData, IdRemapper, InstId, Module,
    ModuleRecordId, Sym, SymbolTable, ValueDef, ValueId,
};

use crate::lift::error::LiftError;

/// Pre-interned well-known [`Sym`] handles used across opcode translation.
#[derive(Clone, Copy, Debug)]
pub(crate) struct WellKnownSyms {
    pub global: Sym,
    pub eval: Sym,
    pub object_ctor: Sym,
    pub function_ctor: Sym,
    pub symbol_ctor: Sym,
    pub reflect_ctor: Sym,
    pub weak_map_ctor: Sym,
    pub create: Sym,
    pub define_property: Sym,
    pub get_prototype_of: Sym,
    pub type_error: Sym,
    pub reference_error: Sym,
    pub array_ctor: Sym,
    pub prototype: Sym,
    pub constructor: Sym,
    pub slice: Sym,
    pub call: Sym,
    pub apply: Sym,
    pub push: Sym,
    pub get: Sym,
    pub set: Sym,
    pub has: Sym,
    pub construct: Sym,
    pub length: Sym,
    pub value: Sym,
    pub name: Sym,
    pub description: Sym,
    pub writable: Sym,
    pub enumerable: Sym,
    pub configurable: Sym,
    pub next: Sym,
    pub done: Sym,
    pub return_method: Sym,
    pub throw_method: Sym,
    pub iterator: Sym,
    pub async_iterator: Sym,
    pub then: Sym,
    pub default_prop: Sym,
    pub typeof_object: Sym,
    pub typeof_string: Sym,
    pub typeof_symbol: Sym,
    pub typeof_boolean: Sym,
    pub typeof_number: Sym,
    pub typeof_bigint: Sym,
    pub typeof_function: Sym,
    pub groups: Sym,
    pub tdz_binding: Sym,
    pub helper_spawn_async: Sym,
    pub helper_spawn_async_exec: Sym,
    pub helper_spawn_async_step: Sym,
    pub helper_spawn_async_ok: Sym,
    pub helper_spawn_async_err: Sym,
    pub helper_export_all: Sym,
    pub helper_copy_props: Sym,
    pub helper_create_gen: Sym,
    pub helper_create_gen_next: Sym,
    pub helper_create_gen_throw: Sym,
    pub helper_create_gen_return: Sym,
    pub helper_create_gen_iter: Sym,
    pub helper_init_derived: Sym,
    pub helper_private_in: Sym,
    pub helper_get_private: Sym,
    pub helper_put_private: Sym,
    pub helper_put_with_receiver: Sym,
    pub helper_set_fn_name: Sym,
    pub helper_make_async_iter: Sym,
    pub helper_async_sync_next: Sym,
    pub helper_async_sync_wrap: Sym,
    pub helper_await_async_gen: Sym,
    pub helper_throw_if_undef: Sym,
    pub helper_check_this_uninit: Sym,
    pub promise_ctor: Sym,
    pub resolve: Sym,
}

impl WellKnownSyms {
    pub fn intern_all(sym: &mut SymbolTable) -> Self {
        Self {
            global: sym.intern("global"),
            eval: sym.intern("eval"),
            object_ctor: sym.intern("Object"),
            function_ctor: sym.intern("Function"),
            symbol_ctor: sym.intern("Symbol"),
            reflect_ctor: sym.intern("Reflect"),
            weak_map_ctor: sym.intern("WeakMap"),
            create: sym.intern("create"),
            define_property: sym.intern("defineProperty"),
            get_prototype_of: sym.intern("getPrototypeOf"),
            type_error: sym.intern("TypeError"),
            reference_error: sym.intern("ReferenceError"),
            array_ctor: sym.intern("Array"),
            prototype: sym.intern("prototype"),
            constructor: sym.intern("constructor"),
            slice: sym.intern("slice"),
            call: sym.intern("call"),
            apply: sym.intern("apply"),
            push: sym.intern("push"),
            get: sym.intern("get"),
            set: sym.intern("set"),
            has: sym.intern("has"),
            construct: sym.intern("construct"),
            length: sym.intern("length"),
            value: sym.intern("value"),
            name: sym.intern("name"),
            description: sym.intern("description"),
            writable: sym.intern("writable"),
            enumerable: sym.intern("enumerable"),
            configurable: sym.intern("configurable"),
            next: sym.intern("next"),
            done: sym.intern("done"),
            return_method: sym.intern("return"),
            throw_method: sym.intern("throw"),
            iterator: sym.intern("iterator"),
            async_iterator: sym.intern("asyncIterator"),
            then: sym.intern("then"),
            default_prop: sym.intern("default"),
            typeof_object: sym.intern("object"),
            typeof_string: sym.intern("string"),
            typeof_symbol: sym.intern("symbol"),
            typeof_boolean: sym.intern("boolean"),
            typeof_number: sym.intern("number"),
            typeof_bigint: sym.intern("bigint"),
            typeof_function: sym.intern("function"),
            groups: sym.intern("groups"),
            tdz_binding: sym.intern("let/const"),
            helper_spawn_async: sym.intern("__erek_hbc_spawn_async"),
            helper_spawn_async_exec: sym.intern("__erek_hbc_spawn_async_exec"),
            helper_spawn_async_step: sym.intern("__erek_hbc_spawn_async_step"),
            helper_spawn_async_ok: sym.intern("__erek_hbc_spawn_async_ok"),
            helper_spawn_async_err: sym.intern("__erek_hbc_spawn_async_err"),
            helper_export_all: sym.intern("__erek_hbc_export_all"),
            helper_copy_props: sym.intern("__erek_hbc_copy_data_props"),
            helper_create_gen: sym.intern("__erek_hbc_create_generator"),
            helper_create_gen_next: sym.intern("__erek_hbc_gen_next"),
            helper_create_gen_throw: sym.intern("__erek_hbc_gen_throw"),
            helper_create_gen_return: sym.intern("__erek_hbc_gen_return"),
            helper_create_gen_iter: sym.intern("__erek_hbc_gen_iter"),
            helper_init_derived: sym.intern("__erek_hbc_init_derived_class"),
            helper_private_in: sym.intern("__erek_hbc_private_in"),
            helper_get_private: sym.intern("__erek_hbc_get_private"),
            helper_put_private: sym.intern("__erek_hbc_put_private"),
            helper_put_with_receiver: sym.intern("__erek_hbc_put_with_receiver"),
            helper_set_fn_name: sym.intern("__erek_hbc_set_function_name"),
            helper_make_async_iter: sym.intern("__erek_hbc_make_async_iterator"),
            helper_async_sync_next: sym.intern("__erek_hbc_async_sync_next"),
            helper_async_sync_wrap: sym.intern("__erek_hbc_async_sync_wrap"),
            helper_await_async_gen: sym.intern("__erek_hbc_await_async_generator"),
            helper_throw_if_undef: sym.intern("__erek_hbc_throw_if_undef"),
            helper_check_this_uninit: sym.intern("__erek_hbc_check_this_uninit"),
            promise_ctor: sym.intern("Promise"),
            resolve: sym.intern("resolve"),
        }
    }
}

/// Pre-interned common [`ConstId`] handles shared by every lifted function.
#[derive(Clone, Copy, Debug)]
pub(crate) struct CommonConsts {
    pub undefined: ConstId,
    pub hole: ConstId,
    pub null: ConstId,
    pub bool_false: ConstId,
    pub bool_true: ConstId,
    pub int_zero: ConstId,
    pub int_one: ConstId,
    pub int_two: ConstId,
    pub empty_str: ConstId,
    pub empty_obj_shape: ConstId,
    pub non_enum_desc_shape: ConstId,
    pub frozen_proto_desc_shape: ConstId,
    pub fn_name_desc_shape: ConstId,
}

impl CommonConsts {
    pub fn intern_all(sym: &mut SymbolTable, consts: &mut ConstPool, wk: &WellKnownSyms) -> Self {
        let undefined = consts.intern(Const::Undefined);
        let hole = consts.intern(Const::Hole);
        let null = consts.intern(Const::Null);
        let bool_false = consts.intern(Const::Bool(false));
        let bool_true = consts.intern(Const::Bool(true));
        let int_zero = consts.intern(Const::Int32(0));
        let int_one = consts.intern(Const::Int32(1));
        let int_two = consts.intern(Const::Int32(2));
        let empty_sym = sym.intern("");
        let empty_str = consts.intern(Const::String(empty_sym));
        let empty_obj_shape = consts.intern(Const::ObjectLiteral {
            keys: Vec::new(),
            values: Vec::new(),
        });
        let k_writable = consts.intern(Const::String(wk.writable));
        let k_enumerable = consts.intern(Const::String(wk.enumerable));
        let k_configurable = consts.intern(Const::String(wk.configurable));
        let non_enum_desc_shape = consts.intern(Const::ObjectLiteral {
            keys: vec![k_writable, k_enumerable, k_configurable],
            values: vec![bool_true, bool_false, bool_true],
        });
        let frozen_proto_desc_shape = consts.intern(Const::ObjectLiteral {
            keys: vec![k_writable, k_enumerable, k_configurable],
            values: vec![bool_false, bool_false, bool_false],
        });
        let fn_name_desc_shape = consts.intern(Const::ObjectLiteral {
            keys: vec![k_writable, k_enumerable, k_configurable],
            values: vec![bool_false, bool_false, bool_true],
        });
        Self {
            undefined,
            hole,
            null,
            bool_false,
            bool_true,
            int_zero,
            int_one,
            int_two,
            empty_str,
            empty_obj_shape,
            non_enum_desc_shape,
            frozen_proto_desc_shape,
            fn_name_desc_shape,
        }
    }
}

/// Intern an [`HbcString`] into `sym`, preserving unpaired UTF-16 surrogates
/// losslessly via raw CESU-8/WTF-8 bytes (`ADR-09`).
#[inline]
pub(crate) fn intern_hbc_string(sym: &mut SymbolTable, s: &HbcString) -> Sym {
    match &s.utf8 {
        Some(utf8) => sym.intern(utf8),
        None => sym.intern_raw_mutf8(&s.raw_wtf8_or_cesu8),
    }
}

/// Immutable Pass-1 snapshot shared across sequential and parallel function lifters.
pub(crate) struct SharedModuleBase {
    /// Pre-interned [`Sym`] for each `StringId(i)` in `file.strings`.
    pub str_to_sym: Vec<Sym>,
    /// Pre-interned [`Sym`] for each `filename_id` in `file.debug_info.filenames`.
    pub debug_filename_syms: Vec<Sym>,
    /// Pre-interned `Const::BigInt` for each `BigIntId(i)` in `file.bigints`.
    pub bigint_consts: Vec<ConstId>,
    /// Lazily-shared `Arc<str>` cache for `FunctionSourceEntry` strings.
    pub source_text_arcs: HashMap<StringId, Arc<str>>,
    /// Well-known symbols.
    pub wk: WellKnownSyms,
    /// Common constants.
    pub common: CommonConsts,
}

impl SharedModuleBase {
    pub fn build(file: &HbcFile, module: &mut Module) -> Self {
        let mut str_to_sym = Vec::with_capacity(file.strings.len());
        for s in &file.strings {
            str_to_sym.push(intern_hbc_string(&mut module.sym, s));
        }
        let mut debug_filename_syms = Vec::new();
        if let Some(dbg) = &file.debug_info {
            debug_filename_syms.reserve(dbg.filenames.len());
            for f in &dbg.filenames {
                debug_filename_syms.push(intern_hbc_string(&mut module.sym, f));
            }
        }
        let mut bigint_consts = Vec::with_capacity(file.bigints.len());
        for bi in &file.bigints {
            let dec = bi.to_decimal_string();
            let bsym = module.sym.intern(&dec);
            bigint_consts.push(module.consts.intern(Const::BigInt(bsym)));
        }
        let mut source_text_arcs = HashMap::with_capacity(file.function_sources.len());
        for fs in &file.function_sources {
            if let Some(hstr) = file.strings.get(fs.string_id.0 as usize) {
                source_text_arcs
                    .entry(fs.string_id)
                    .or_insert_with(|| Arc::from(hstr.to_lossy_str().as_ref()));
            }
        }
        let wk = WellKnownSyms::intern_all(&mut module.sym);
        let common = CommonConsts::intern_all(&mut module.sym, &mut module.consts, &wk);
        Self {
            str_to_sym,
            debug_filename_syms,
            bigint_consts,
            source_text_arcs,
            wk,
            common,
        }
    }

    #[inline]
    pub fn sym_of_str_id(&self, id: StringId) -> Result<Sym, LiftError> {
        self.str_to_sym
            .get(id.0 as usize)
            .copied()
            .ok_or(LiftError::InvalidStringId {
                id,
                string_count: self.str_to_sym.len(),
            })
    }

    #[inline]
    pub fn const_of_bigint_id(&self, id: BigIntId) -> Result<ConstId, LiftError> {
        self.bigint_consts
            .get(id.0 as usize)
            .copied()
            .ok_or(LiftError::InvalidBigIntId {
                id,
                bigint_count: self.bigint_consts.len(),
            })
    }
}

/// Abstract module/worker table + arena interface for lifting a single function.
pub(crate) trait HbcLiftBackend {
    type Arenas: IrArenas;

    fn base(&self) -> &SharedModuleBase;
    fn arenas(&self) -> &Self::Arenas;
    fn arenas_mut(&mut self) -> &mut Self::Arenas;

    fn intern_str(&mut self, s: &str) -> Sym;
    fn intern_const(&mut self, c: Const) -> ConstId;
    fn get_const(&self, id: ConstId) -> Option<&Const>;

    /// Convert a decoded [`SldValue`] into a pooled scalar [`ConstId`].
    fn intern_sld_value(&mut self, val: SldValue) -> Result<ConstId, LiftError> {
        let cid = match val {
            SldValue::Null => self.base().common.null,
            SldValue::Undefined | SldValue::PrivateName => self.base().common.undefined,
            SldValue::Bool(false) => self.base().common.bool_false,
            SldValue::Bool(true) => self.base().common.bool_true,
            SldValue::Integer(i) => self.intern_const(Const::Int32(i as u32)),
            SldValue::Number(bits) => self.intern_const(Const::Number(bits)),
            SldValue::String(sid) => {
                let sym = self.base().sym_of_str_id(sid)?;
                self.intern_const(Const::String(sym))
            }
        };
        Ok(cid)
    }

    /// Resolve the [`Const`] defining `val` (`ValueDef::Const` or `Op::LoadConst`).
    fn const_of_value(&self, val: ValueId) -> Option<&Const> {
        let v = self.arenas().values().get(val.index())?;
        match v.def {
            ValueDef::Const(cid) => self.get_const(cid),
            ValueDef::Inst(iid) => match self.arenas().insts().get(iid.index())?.op {
                erek_ir::Op::LoadConst(cid) => self.get_const(cid),
                _ => None,
            },
            ValueDef::Param(_) | ValueDef::ExceptionParam(_) => None,
        }
    }

    #[inline]
    fn is_const_undefined(&self, val: ValueId) -> bool {
        matches!(self.const_of_value(val), Some(Const::Undefined))
    }

    #[inline]
    fn const_bool_of(&self, val: ValueId) -> Option<bool> {
        match self.const_of_value(val)? {
            Const::Bool(b) => Some(*b),
            _ => None,
        }
    }

    fn const_u16_of(&self, val: ValueId) -> Option<u16> {
        self.const_u32_of(val).and_then(|v| u16::try_from(v).ok())
    }

    fn const_u32_of(&self, val: ValueId) -> Option<u32> {
        match self.const_of_value(val)? {
            Const::Int32(raw) => {
                let signed = *raw as i32;
                u32::try_from(signed).ok()
            }
            Const::Int8(b) => Some(u32::from(*b)),
            Const::Number(bits) => {
                let f = f64::from_bits(*bits);
                if f.is_finite() && f >= 0.0 && f <= f64::from(u32::MAX) && f.fract() == 0.0 {
                    Some(f as u32)
                } else {
                    None
                }
            }
            _ => None,
        }
    }
}

/// Sequential [`HbcLiftBackend`] writing directly into [`Module`].
pub(crate) struct SeqBackend<'a> {
    pub base: &'a SharedModuleBase,
    pub module: &'a mut Module,
}

impl HbcLiftBackend for SeqBackend<'_> {
    type Arenas = Module;

    #[inline]
    fn base(&self) -> &SharedModuleBase {
        self.base
    }

    #[inline]
    fn arenas(&self) -> &Module {
        self.module
    }

    #[inline]
    fn arenas_mut(&mut self) -> &mut Module {
        self.module
    }

    #[inline]
    fn intern_str(&mut self, s: &str) -> Sym {
        self.module.sym.intern(s)
    }

    #[inline]
    fn intern_const(&mut self, c: Const) -> ConstId {
        self.module.consts.intern(c)
    }

    #[inline]
    fn get_const(&self, id: ConstId) -> Option<&Const> {
        self.module.consts.get(id)
    }
}

/// Encounter-ordered pool mutation recorded by a parallel worker.
pub(crate) enum FuncEvent {
    InternStr(String),
    InternConst(Const),
}

/// Isolated per-function IR fragment produced by a Rayon worker.
pub(crate) struct FuncFragment {
    pub fd: FunctionData,
    pub arenas: LocalArenas,
    pub events: Vec<FuncEvent>,
}

/// Worker-local [`HbcLiftBackend`] recording new symbols and constants.
pub(crate) struct ParBackend<'a> {
    base: &'a SharedModuleBase,
    base_sym: &'a SymbolTable,
    base_consts: &'a ConstPool,
    pub arenas: LocalArenas,
    pub events: Vec<FuncEvent>,
    local_str_to_sym: HashMap<String, Sym>,
    local_sym_count: u32,
    local_consts: Vec<Const>,
    local_const_dedup: HashMap<Const, ConstId>,
}

impl<'a> ParBackend<'a> {
    pub fn new(
        base: &'a SharedModuleBase,
        base_sym: &'a SymbolTable,
        base_consts: &'a ConstPool,
        insn_hint: usize,
    ) -> Self {
        Self {
            base,
            base_sym,
            base_consts,
            arenas: LocalArenas::with_capacity(
                if insn_hint > 0 { 4 } else { 1 },
                insn_hint.saturating_add(4),
                insn_hint.saturating_add(4),
            ),
            events: Vec::new(),
            local_str_to_sym: HashMap::new(),
            local_sym_count: 0,
            local_consts: Vec::new(),
            local_const_dedup: HashMap::new(),
        }
    }

    fn uses_only_base_ids(&self, c: &Const) -> bool {
        let b_sym = self.base_sym.len();
        let b_cid = self.base_consts.len();
        let mut ok = true;
        c.for_each_sym(|s| {
            if s.index() >= b_sym {
                ok = false;
            }
        });
        if ok {
            c.for_each_const_id(|cid| {
                if cid.index() >= b_cid {
                    ok = false;
                }
            });
        }
        ok
    }
}

impl HbcLiftBackend for ParBackend<'_> {
    type Arenas = LocalArenas;

    #[inline]
    fn base(&self) -> &SharedModuleBase {
        self.base
    }

    #[inline]
    fn arenas(&self) -> &LocalArenas {
        &self.arenas
    }

    #[inline]
    fn arenas_mut(&mut self) -> &mut LocalArenas {
        &mut self.arenas
    }

    fn intern_str(&mut self, s: &str) -> Sym {
        if let Some(id) = self.base_sym.get(s) {
            return id;
        }
        if let Some(&id) = self.local_str_to_sym.get(s) {
            return id;
        }
        let id = Sym::new((self.base_sym.len() as u32).wrapping_add(self.local_sym_count));
        self.local_sym_count += 1;
        let owned = s.to_owned();
        self.local_str_to_sym.insert(owned.clone(), id);
        self.events.push(FuncEvent::InternStr(owned));
        id
    }

    fn intern_const(&mut self, c: Const) -> ConstId {
        if self.uses_only_base_ids(&c)
            && let Some(id) = self.base_consts.lookup(&c)
        {
            return id;
        }
        if let Some(&id) = self.local_const_dedup.get(&c) {
            return id;
        }
        let id = ConstId::new(
            (self.base_consts.len() as u32).wrapping_add(self.local_consts.len() as u32),
        );
        self.local_consts.push(c.clone());
        self.local_const_dedup.insert(c.clone(), id);
        self.events.push(FuncEvent::InternConst(c));
        id
    }

    fn get_const(&self, id: ConstId) -> Option<&Const> {
        let base_len = self.base_consts.len();
        if id.index() < base_len {
            self.base_consts.get(id)
        } else {
            self.local_consts.get(id.index() - base_len)
        }
    }
}

struct HbcFragmentRemapper<'a> {
    base_sym_len: usize,
    local_syms: &'a [Sym],
    base_const_len: usize,
    local_consts: &'a [ConstId],
    block_offset: u32,
    inst_offset: u32,
    value_offset: u32,
}

impl IdRemapper for HbcFragmentRemapper<'_> {
    #[inline]
    fn remap_sym(&mut self, id: Sym) -> Sym {
        match id.index().checked_sub(self.base_sym_len) {
            Some(rel) => self.local_syms.get(rel).copied().unwrap_or(id),
            None => id,
        }
    }

    #[inline]
    fn remap_const(&mut self, id: ConstId) -> ConstId {
        match id.index().checked_sub(self.base_const_len) {
            Some(rel) => self.local_consts.get(rel).copied().unwrap_or(id),
            None => id,
        }
    }

    #[inline]
    fn remap_class(&mut self, id: ClassId) -> ClassId {
        id
    }

    #[inline]
    fn remap_func(&mut self, id: FuncId) -> FuncId {
        id
    }

    #[inline]
    fn remap_module_record(&mut self, id: ModuleRecordId) -> ModuleRecordId {
        id
    }

    #[inline]
    fn remap_block(&mut self, id: BlockId) -> BlockId {
        BlockId::new(id.raw().wrapping_add(self.block_offset))
    }

    #[inline]
    fn remap_inst(&mut self, id: InstId) -> InstId {
        InstId::new(id.raw().wrapping_add(self.inst_offset))
    }

    #[inline]
    fn remap_value(&mut self, id: ValueId) -> ValueId {
        ValueId::new(id.raw().wrapping_add(self.value_offset))
    }
}

/// Replay `fragments` in `0..fn_count` order into `module`, remapping worker-local
/// `Sym`, `ConstId`, `BlockId`, `InstId`, and `ValueId` handles deterministically (`N20`).
pub(crate) fn replay_and_merge_fragments(
    module: &mut Module,
    base_sym_len: usize,
    base_const_len: usize,
    fragments: Vec<FuncFragment>,
) -> Result<(), LiftError> {
    let total_blocks: usize = fragments.iter().map(|f| f.arenas.blocks.len()).sum();
    let total_insts: usize = fragments.iter().map(|f| f.arenas.insts.len()).sum();
    let total_values: usize = fragments.iter().map(|f| f.arenas.values.len()).sum();

    if module.blocks.len().saturating_add(total_blocks) >= u32::MAX as usize
        || module.insts.len().saturating_add(total_insts) >= u32::MAX as usize
        || module.values.len().saturating_add(total_values) >= u32::MAX as usize
    {
        return Err(LiftError::ArenaOverflow {
            context: "merged IR block/inst/value arena exceeds u32::MAX",
        });
    }

    module.blocks.reserve(total_blocks);
    module.insts.reserve(total_insts);
    module.values.reserve(total_values);
    module.functions.reserve(fragments.len());

    let mut local_syms = Vec::new();
    let mut local_consts = Vec::new();

    for mut frag in fragments {
        local_syms.clear();
        local_consts.clear();

        for ev in frag.events {
            match ev {
                FuncEvent::InternStr(s) => {
                    local_syms.push(module.sym.intern(&s));
                }
                FuncEvent::InternConst(mut c) => {
                    let mut pre_remap = HbcFragmentRemapper {
                        base_sym_len,
                        local_syms: &local_syms,
                        base_const_len,
                        local_consts: &local_consts,
                        block_offset: 0,
                        inst_offset: 0,
                        value_offset: 0,
                    };
                    c.remap_ids(&mut pre_remap);
                    let cid =
                        module
                            .consts
                            .try_intern(c)
                            .map_err(|_| LiftError::ArenaOverflow {
                                context: "ConstPool capacity overflow",
                            })?;
                    local_consts.push(cid);
                }
            }
        }

        let block_offset = module.blocks.len() as u32;
        let inst_offset = module.insts.len() as u32;
        let value_offset = module.values.len() as u32;

        let mut remapper = HbcFragmentRemapper {
            base_sym_len,
            local_syms: &local_syms,
            base_const_len,
            local_consts: &local_consts,
            block_offset,
            inst_offset,
            value_offset,
        };

        frag.fd.remap_ids(&mut remapper);
        for blk in &mut frag.arenas.blocks {
            blk.remap_ids(&mut remapper);
        }
        for inst in &mut frag.arenas.insts {
            inst.remap_ids(&mut remapper);
        }
        for val in &mut frag.arenas.values {
            val.remap_ids(&mut remapper);
        }

        module.blocks.append(&mut frag.arenas.blocks);
        module.insts.append(&mut frag.arenas.insts);
        module.values.append(&mut frag.arenas.values);
        module.functions.push(frag.fd);
    }

    Ok(())
}
