//! The analysis-side adapter over the canonical per-function calling-convention
//! model ([`erek_ir::frame`], `D6`, N66/N67, `ADR-26` `#107`).
//!
//! Why an adapter and not a bare re-export: [`erek_ir::frame::FrameSlots::of`]
//! returns `func.frame_abi.slots` unconditionally (including the unannotated
//! [`FrameAbi::DYNAMIC_DEFAULT`] `0xF` fallback), while the taint engine's
//! deliberate policy (N66, pinned by
//! `erek-taint/tests/mechanisms.rs::call_binding_nonstatic_unannotated_overapprox`)
//! is that an unannotated non-static [`erek_ir::Dialect::DynamicEcma`] callee
//! (`explicit == false` and `!STATIC`) has no reliable slot model and must
//! over-approximate rather than bind precisely. Explicit dynamic ABIs (Panda
//! [`FrameAbi::from_call_type_bits`], Hermes [`FrameAbi::HERMES_DEFAULT`]) and
//! [`erek_ir::Dialect::StaticArkTS`] method frames carry `explicit == true` and
//! bind directly from `func.frame_abi.slots`.
//!
//! `erek-opt/src/inline.rs` keeps its own local slot helper (`erek-opt`
//! does not depend on `erek-analysis`). See `design/decisions.md` (`D6`,
//! N66/N67) and `design/analysis.md` for the interprocedural frame-binding
//! contract.

use erek_ir::{Dialect, FuncId, Modifiers, Module};

pub use erek_ir::frame::{FrameAbi, FrameSlots};

/// Resolve `callee`'s effective frame model under the analysis/taint policy:
///
/// 1. Under [`Dialect::StaticArkTS`], returns `Some(fd.frame_abi.slots)`
///    (`H = 0` for `STATIC`, `H = 1` with `this` at `params[0]` for
///    instance/constructor).
/// 2. Under [`Dialect::DynamicEcma`], returns `Some(fd.frame_abi.slots)` when
///    `fd.frame_abi.explicit` is `true` (explicit Panda call-type bits or
///    [`FrameAbi::HERMES_DEFAULT`]) or when `fd.modifiers` contains
///    [`Modifiers::STATIC`], and `None` otherwise (`N66`).
#[must_use]
pub fn frame_slots_of(module: &Module, callee: FuncId) -> Option<FrameSlots> {
    let fd = module.func(callee)?;
    match fd.dialect {
        Dialect::StaticArkTS => Some(fd.frame_abi.slots),
        Dialect::DynamicEcma => {
            if fd.frame_abi.explicit || fd.modifiers.contains(Modifiers::STATIC) {
                Some(fd.frame_abi.slots)
            } else {
                None
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::*;
    use erek_ir::module::{ClassData, FunctionKind, SourceLang};
    use erek_ir::{ClassId, FunctionData};

    #[test]
    fn static_callee_without_annotation_gets_the_default() {
        let mut m = mk_module();
        let f = add_func(&mut m);
        m.func_mut(f).unwrap().modifiers = Modifiers::STATIC;
        let slots = frame_slots_of(&m, f).expect("static default");
        assert_eq!(slots, FrameSlots::DEFAULT);
        assert_eq!(slots.implicit_count(), 3);
        assert_eq!(slots.this_index(), Some(2));
    }

    #[test]
    fn non_static_without_annotation_has_no_model() {
        let mut m = mk_module();
        let f = add_func(&mut m);
        assert_eq!(frame_slots_of(&m, f), None);
    }

    #[test]
    fn hermes_default_and_explicit_call_type_bits_resolve_on_non_static_callees() {
        let mut m = mk_module();

        let f_hermes = add_func_named(&mut m, "hermes_fn");
        m.func_mut(f_hermes).unwrap().frame_abi = FrameAbi::HERMES_DEFAULT;
        let hermes_slots = frame_slots_of(&m, f_hermes).expect("HERMES_DEFAULT explicit=true");
        assert_eq!(hermes_slots, FrameSlots::THIS_ONLY);
        assert_eq!(hermes_slots.implicit_count(), 1);
        assert_eq!(hermes_slots.formal_offset(), 1);
        assert_eq!(hermes_slots.this_index(), Some(0));

        let f_panda_explicit = add_func_named(&mut m, "panda_explicit");
        m.func_mut(f_panda_explicit).unwrap().frame_abi = FrameAbi::from_call_type_bits(0b1001);
        let panda_slots =
            frame_slots_of(&m, f_panda_explicit).expect("explicit callType bits 0b1001");
        assert_eq!(panda_slots.implicit_count(), 2);
        assert_eq!(panda_slots.this_index(), Some(1));
    }

    #[test]
    fn static_arkts_methods_resolve_h0_and_h1_without_annotation() {
        let mut m = Module::with_dialect(Dialect::StaticArkTS);
        let sym = m.sym.intern("LArkPkg/Widget;");
        let mut cls = ClassData::new(sym, sym);
        cls.source_lang = SourceLang::ArkTS;
        let ark_cid = ClassId::new(m.classes.len() as u32);
        m.classes.push(cls);

        let s_name = m.sym.intern("staticFn");
        let s_fid = FuncId::new(m.functions.len() as u32);
        let mut s_fd = FunctionData::with_dialect(
            ark_cid,
            s_name,
            FunctionKind::Function,
            Dialect::StaticArkTS,
        );
        s_fd.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
        s_fd.frame_abi = FrameAbi::for_static_arkts(true);
        m.functions.push(s_fd);

        let i_name = m.sym.intern("instFn");
        let i_fid = FuncId::new(m.functions.len() as u32);
        let mut i_fd = FunctionData::with_dialect(
            ark_cid,
            i_name,
            FunctionKind::Function,
            Dialect::StaticArkTS,
        );
        i_fd.modifiers = Modifiers::PUBLIC;
        m.functions.push(i_fd);

        let s_slots = frame_slots_of(&m, s_fid).expect("StaticArkTS static method");
        assert_eq!(s_slots, FrameSlots::NONE);
        assert_eq!(s_slots.implicit_count(), 0);
        assert_eq!(s_slots.this_index(), None);

        let i_slots = frame_slots_of(&m, i_fid).expect("StaticArkTS instance method");
        assert_eq!(i_slots, FrameSlots::STATIC_INSTANCE);
        assert_eq!(i_slots.implicit_count(), 1);
        assert_eq!(i_slots.this_index(), Some(0));

        // Dynamic function (`Dialect::DynamicEcma`) inside `SourceLang::ArkTS` class keeps N66 policy.
        let mut dyn_m = mk_module();
        let dyn_sym = dyn_m.sym.intern("LDynArk/Widget;");
        let mut dyn_cls = ClassData::new(dyn_sym, dyn_sym);
        dyn_cls.source_lang = SourceLang::ArkTS;
        let dyn_cid = ClassId::new(dyn_m.classes.len() as u32);
        dyn_m.classes.push(dyn_cls);
        let dyn_fid = FuncId::new(dyn_m.functions.len() as u32);
        let mut dyn_fd = FunctionData::new(dyn_cid, i_name, FunctionKind::Function);
        dyn_fd.modifiers = Modifiers::PUBLIC;
        dyn_m.functions.push(dyn_fd);
        assert_eq!(frame_slots_of(&dyn_m, dyn_fid), None);
    }
}
