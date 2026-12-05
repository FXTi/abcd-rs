//! `HbcDebugInfo` source location (`Loc`), scope variable name extraction
//! (`v84`–`v90` `lexicalData` & `v94`–`v96` `scopeDescData`), and `DebugData`
//! materialization (`ADR-26` §2).

use std::sync::Arc;

use erek_hbc_file::{
    DebugSourceLocation, FunctionSourceLocations, HbcDebugInfo, HbcFile, HbcFunction,
};
use erek_hbc_isa::{Reg, StringId};
use erek_ir::ssa_build::IrArenas;
use erek_ir::{ColumnEntry, Const, ConstId, DebugData, FunctionData, LineEntry, Loc, Sym};

use crate::backend::HbcLiftBackend;

/// Resolved debug view for a single [`HbcFunction`] during bytecode translation.
pub(crate) struct FuncDebugCtx<'a> {
    dbg: Option<&'a HbcDebugInfo>,
    src_locs: Option<&'a FunctionSourceLocations>,
    outer_var_names: Option<&'a [String]>,
    fallback_cjs_filename: Option<StringId>,
    source_code: Option<Arc<str>>,
}

impl<'a> FuncDebugCtx<'a> {
    /// Construct a per-function debug lookup context from `file.debug_info`,
    /// `cjs_filename`, and `func_source`.
    pub fn new(
        file: &'a HbcFile,
        func: &'a HbcFunction,
        fallback_cjs_filename: Option<StringId>,
        source_code: Option<Arc<str>>,
    ) -> Self {
        let dbg = file.debug_info.as_ref();
        let src_locs = dbg.and_then(|d| {
            let src_off = func.debug_offsets?.source_locations?;
            d.locations_at_offset(src_off)
        });
        let outer_var_names = dbg.and_then(|d| {
            let off = func.debug_offsets?.lexical_or_scope_data?;
            if let Ok(idx) = d.scope_descriptors.binary_search_by_key(&off, |s| s.offset) {
                return Some(d.scope_descriptors[idx].variable_names.as_slice());
            }
            if let Ok(idx) = d.lexical_entries.binary_search_by_key(&off, |l| l.offset) {
                return Some(d.lexical_entries[idx].variable_names.as_slice());
            }
            None
        });
        Self {
            dbg,
            src_locs,
            outer_var_names,
            fallback_cjs_filename,
            source_code,
        }
    }

    /// Look up the source [`Loc`] covering bytecode offset `byte_offset`.
    pub fn loc_for_offset(&self, byte_offset: u32) -> Option<Loc> {
        let block = self.src_locs?;
        if let Some(entry) = find_location_at_or_before(&block.locations, byte_offset)
            && entry.line > 0
        {
            return Some(Loc {
                line: entry.line,
                column: (entry.column > 0).then_some(entry.column),
            });
        }
        if block.start_line > 0 {
            Some(Loc {
                line: block.start_line,
                column: (block.start_column > 0).then_some(block.start_column),
            })
        } else {
            None
        }
    }

    /// Intern the outermost scope's `scope_names` array constant (and slot count)
    /// when debug info provides non-empty variable names for `CreateEnvironment`.
    pub fn intern_outer_scope_names<B: HbcLiftBackend>(
        &self,
        min_slots: u16,
        backend: &mut B,
    ) -> Option<(u16, ConstId)> {
        let names = self.outer_var_names?;
        if names.is_empty() {
            return None;
        }
        intern_scope_names_array(names, min_slots, backend)
    }

    /// Intern an inner block scope's `scope_names` array constant (`v94`–`v96`
    /// `CreateInnerEnvironment { dst, size, .. }`) by scanning subsequent
    /// `DebugSourceLocation` entries whose `env_reg == Some(dst.0)`.
    pub fn intern_inner_scope_names<B: HbcLiftBackend>(
        &self,
        after_byte_offset: u32,
        dst_reg: Reg,
        min_slots: u16,
        backend: &mut B,
    ) -> Option<(u16, ConstId)> {
        let dbg = self.dbg?;
        let block = self.src_locs?;
        let start_idx = block
            .locations
            .partition_point(|l| l.address <= after_byte_offset);
        for loc in &block.locations[start_idx..] {
            if loc.env_reg == Some(dst_reg.0)
                && let Some(scope_off) = loc.scope_address
                && let Ok(s_idx) = dbg
                    .scope_descriptors
                    .binary_search_by_key(&scope_off, |s| s.offset)
            {
                let desc = &dbg.scope_descriptors[s_idx];
                if desc.is_inner_scope && !desc.variable_names.is_empty() {
                    return intern_scope_names_array(&desc.variable_names, min_slots, backend);
                }
            }
        }
        None
    }

    /// Build and attach [`DebugData`] onto `fd` after dead-block sweeping so
    /// `line_table` and `column_table` reference strictly live instructions
    /// owned by `fd`.
    ///
    /// Note: Hermes `lexicalData` / `scopeDescData` describe **lexical environment
    /// slots** (recorded in `scope_names` and `Op::NewLexEnvWithName`), never
    /// virtual-register `DebugData::local_names`!
    pub fn attach_to_function<B: HbcLiftBackend>(
        &self,
        fd: &mut FunctionData,
        outer_scope_names_cid: Option<ConstId>,
        backend: &mut B,
    ) {
        let source_file = self.resolve_source_file_sym(backend);
        let has_outer_vars = self.outer_var_names.is_some_and(|v| !v.is_empty());
        if source_file.is_none()
            && self.source_code.is_none()
            && self.src_locs.is_none()
            && !has_outer_vars
            && outer_scope_names_cid.is_none()
        {
            return;
        }

        let mut line_table = Vec::new();
        let mut column_table = Vec::new();

        {
            let blocks = backend.arenas().blocks();
            let insts = backend.arenas().insts();
            for &bb in &fd.blocks {
                let Some(blk) = blocks.get(bb.index()) else {
                    continue;
                };
                for &iid in &blk.insts {
                    if let Some(loc) = insts.get(iid.index()).and_then(|i| i.loc) {
                        line_table.push(LineEntry {
                            inst: iid,
                            line: loc.line,
                        });
                        if let Some(col) = loc.column {
                            column_table.push(ColumnEntry {
                                inst: iid,
                                column: col,
                            });
                        }
                    }
                }
            }
        }

        let scope_names = outer_scope_names_cid.or_else(|| {
            self.intern_outer_scope_names(0, backend)
                .map(|(_, cid)| cid)
        });

        if source_file.is_none()
            && self.source_code.is_none()
            && line_table.is_empty()
            && column_table.is_empty()
            && scope_names.is_none()
        {
            return;
        }

        fd.debug = Some(DebugData {
            source_file,
            source_code: self.source_code.clone(),
            line_table,
            column_table,
            local_names: Vec::new(),
            param_names: Vec::new(),
            scope_names,
        });
    }

    fn resolve_source_file_sym<B: HbcLiftBackend>(&self, backend: &B) -> Option<Sym> {
        if let Some(locs) = self.src_locs {
            let fn_id = locs
                .locations
                .first()
                .map_or(locs.filename_id, |l| l.filename_id);
            if let Some(&sym) = backend.base().debug_filename_syms.get(fn_id as usize) {
                return Some(sym);
            }
        }
        if let Some(cjs_sid) = self.fallback_cjs_filename {
            return backend.base().str_to_sym.get(cjs_sid.0 as usize).copied();
        }
        None
    }
}

fn find_location_at_or_before(
    locs: &[DebugSourceLocation],
    byte_offset: u32,
) -> Option<&DebugSourceLocation> {
    let idx = locs.partition_point(|l| l.address <= byte_offset);
    idx.checked_sub(1).and_then(|i| locs.get(i))
}

fn intern_scope_names_array<B: HbcLiftBackend>(
    names: &[String],
    min_slots: u16,
    backend: &mut B,
) -> Option<(u16, ConstId)> {
    let count = u16::try_from(names.len()).ok()?;
    let num_vars = count.max(min_slots);
    let mut items = Vec::with_capacity(usize::from(num_vars));
    for name in names {
        let sym = backend.intern_str(name);
        items.push(backend.intern_const(Const::String(sym)));
    }
    while items.len() < usize::from(num_vars) {
        items.push(backend.base().common.empty_str);
    }
    let arr_cid = backend.intern_const(Const::ArrayLiteral(items));
    Some((num_vars, arr_cid))
}
