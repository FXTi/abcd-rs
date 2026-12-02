//! Explicit per-function calling-convention and frame-slot contract
//! (`design/ir.md`, `design/decisions.md` D6, N66/N67, `ADR-26` `#107`).
//!
//! A callee's [`FunctionData::params`] are the SSA entry parameter slots in
//! calling-convention order, described directly on each function by
//! [`FunctionData::dialect`] and [`FunctionData::frame_abi`] (decoded once by
//! the lifting frontend so IR passes and analyses never inspect container
//! annotations):
//!
//! - **3-slot dynamic frame** ([`FrameAbi::DYNAMIC_DEFAULT`], `H = 3`):
//!   `[func][new.target][this]` at `params[0..3]`, declared formals at
//!   `params[3..]`, `this` at `params[2]`, and trailing extra-argc enabled
//!   (`has_extra_argc = true`, `explicit = false`). Explicit call-type bitmasks
//!   decode via [`FrameAbi::from_call_type_bits`] (`explicit = true`).
//! - **1-slot receiver frame** ([`FrameAbi::HERMES_DEFAULT`] /
//!   [`FrameSlots::THIS_ONLY`], `H = 1`): `[this]` at `params[0]` and declared
//!   formals at `params[1..]` (`has_extra_argc = false`, `explicit = true`).
//! - **Static ArkTS frame** ([`FrameAbi::for_static_arkts`]): `H = 0`
//!   ([`FrameSlots::NONE`]) on `static` methods (`params[0..]` are declared
//!   formals) and `H = 1` ([`FrameSlots::STATIC_INSTANCE`]) on instance methods
//!   and constructors (`params[0]` = `this`, formals at `params[1..]`).

use crate::function::FunctionData;
use crate::module::{Dialect, Modifiers, Module};

/// The callee's leading implicit parameter slots before declared source formals.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FrameSlots {
    /// Leading closure-object slot (`func`).
    pub func: bool,
    /// Leading `new.target` slot.
    pub new_target: bool,
    /// Leading `this` receiver slot.
    pub this: bool,
}

impl FrameSlots {
    /// Dynamic 3-slot default (`0xF` mask): `func` + `new.target` + `this` all
    /// present (`H = 3`).
    pub const DEFAULT: Self = Self {
        func: true,
        new_target: true,
        this: true,
    };

    /// Zero implicit leading slots (`H = 0`): [`Dialect::StaticArkTS`] `static`
    /// methods and callees with zero implicit slots. Declared formals start
    /// directly at `params[0]`.
    pub const NONE: Self = Self {
        func: false,
        new_target: false,
        this: false,
    };

    /// Single `this`-receiver leading slot (`H = 1`): `params[0]` holds `this`
    /// and declared formals follow at `params[1..]` (shared by Hermes call
    /// frames and [`Dialect::StaticArkTS`] instance methods/constructors).
    pub const THIS_ONLY: Self = Self {
        func: false,
        new_target: false,
        this: true,
    };

    /// [`Dialect::StaticArkTS`] instance method / constructor frame (`H = 1`),
    /// identical in layout to [`Self::THIS_ONLY`].
    pub const STATIC_INSTANCE: Self = Self::THIS_ONLY;

    /// Default leading frame layout for [`Dialect::StaticArkTS`]:
    /// [`Self::NONE`] (`H = 0`) when `is_static_method` is `true`,
    /// [`Self::STATIC_INSTANCE`] (`params[0]` = `this`) otherwise.
    #[must_use]
    pub const fn for_static_arkts(is_static_method: bool) -> Self {
        if is_static_method {
            Self::NONE
        } else {
            Self::STATIC_INSTANCE
        }
    }

    /// Number of leading implicit slots (`H`) preceding declared formals.
    #[must_use]
    pub const fn implicit_count(self) -> usize {
        self.func as usize + self.new_target as usize + self.this as usize
    }

    /// Index in [`FunctionData::params`] where declared source formals begin
    /// (`params[H..]`, alias for [`Self::implicit_count`]).
    #[must_use]
    pub const fn formal_offset(self) -> usize {
        self.implicit_count()
    }

    /// The `params` index of the `this`-role slot; `None` when the frame
    /// carries no `this` slot.
    #[must_use]
    pub const fn this_index(self) -> Option<usize> {
        if self.this {
            Some(self.func as usize + self.new_target as usize)
        } else {
            None
        }
    }

    /// Whether `func` carries a trailing actual-argc slot
    /// (`func.frame_abi.has_extra_argc`).
    #[must_use]
    pub const fn has_extra(_module: &Module, func: &FunctionData) -> bool {
        func.frame_abi.has_extra_argc
    }

    /// Return `func`'s leading implicit frame slots (`func.frame_abi.slots`).
    #[must_use]
    pub const fn of(_module: &Module, func: &FunctionData) -> Self {
        func.frame_abi.slots
    }
}

/// Complete per-function calling-convention descriptor (`#107`, `ADR-26`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FrameAbi {
    /// Leading implicit parameter slots preceding declared source formals.
    pub slots: FrameSlots,
    /// Whether the frame appends a trailing actual-argument-count slot.
    pub has_extra_argc: bool,
    /// Whether this ABI was explicitly declared by the frontend/container
    /// (`true`) rather than synthesized from an unannotated dynamic fallback
    /// (`false`).
    pub explicit: bool,
}

impl Default for FrameAbi {
    fn default() -> Self {
        Self::DYNAMIC_DEFAULT
    }
}

impl FrameAbi {
    /// Unannotated dynamic ECMAScript default (`0xF`: `[func][new.target][this]`,
    /// `has_extra_argc = true`, `explicit = false`).
    pub const DYNAMIC_DEFAULT: Self = Self {
        slots: FrameSlots::DEFAULT,
        has_extra_argc: true,
        explicit: false,
    };

    /// Standard Hermes frame ABI (`H = 1`: `[this]` at `params[0]`,
    /// `has_extra_argc = false`, `explicit = true`).
    pub const HERMES_DEFAULT: Self = Self {
        slots: FrameSlots::THIS_ONLY,
        has_extra_argc: false,
        explicit: true,
    };

    /// Static ArkTS frame ABI (`H = 0` for `static` methods, `H = 1` `[this]`
    /// for instance methods/constructors; `has_extra_argc = false`,
    /// `explicit = true`).
    #[must_use]
    pub const fn for_static_arkts(is_static_method: bool) -> Self {
        Self {
            slots: FrameSlots::for_static_arkts(is_static_method),
            has_extra_argc: false,
            explicit: true,
        }
    }

    /// Default [`FrameAbi`] for `(dialect, modifiers)` when no explicit
    /// call-type bitmask override is present.
    #[must_use]
    pub const fn for_dialect(dialect: Dialect, modifiers: Modifiers) -> Self {
        match dialect {
            Dialect::DynamicEcma => Self::DYNAMIC_DEFAULT,
            Dialect::StaticArkTS => Self::for_static_arkts(modifiers.contains(Modifiers::STATIC)),
        }
    }

    /// Decode an explicit 4-bit call-type mask (`bit 0 = this`,
    /// `bit 1 = new_target`, `bit 2 = has_extra_argc`, `bit 3 = func`) into an
    /// `explicit = true` [`FrameAbi`].
    #[must_use]
    pub const fn from_call_type_bits(bits: u32) -> Self {
        Self {
            slots: FrameSlots {
                func: (bits & 0b1000) != 0,
                new_target: (bits & 0b0010) != 0,
                this: (bits & 0b0001) != 0,
            },
            has_extra_argc: (bits & 0b0100) != 0,
            explicit: true,
        }
    }
}

/// The `params` index of `func`'s `this`-role slot under its [`FrameAbi`];
/// `None` when the frame carries no `this` slot or when `func.params` is
/// shorter than the implicit slot prefix.
#[must_use]
pub fn this_param_index(_module: &Module, func: &FunctionData) -> Option<usize> {
    let slots = func.frame_abi.slots;
    let idx = slots.this_index()?;
    if func.params.len() < slots.implicit_count() {
        return None;
    }
    Some(idx)
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use super::*;
    use crate::module::{ClassData, FunctionKind, SourceLang};
    use crate::{ClassId, FuncId};

    fn bare_module() -> Module {
        Module::new()
    }

    fn bare_func(m: &mut Module, params: usize) -> FuncId {
        bare_func_with_abi(
            m,
            ClassId::new(0),
            Dialect::DynamicEcma,
            Modifiers::NONE,
            FrameAbi::DYNAMIC_DEFAULT,
            params,
        )
    }

    fn bare_func_with_abi(
        m: &mut Module,
        class_id: ClassId,
        dialect: Dialect,
        modifiers: Modifiers,
        frame_abi: FrameAbi,
        params: usize,
    ) -> FuncId {
        let id = FuncId::new(m.functions.len() as u32);
        let name = m.sym.intern("f");
        let mut fd = FunctionData::with_dialect(class_id, name, FunctionKind::Function, dialect);
        fd.modifiers = modifiers;
        fd.frame_abi = frame_abi;
        m.functions.push(fd);
        for _ in 0..params {
            let val = crate::ValueId::new(m.values.len() as u32);
            m.values.push(crate::Value {
                def: crate::ValueDef::Param(m.functions[id.index()].params.len() as u16),
                ty: crate::ty::Ty::Any,
            });
            m.functions[id.index()].params.push(val);
        }
        id
    }

    fn add_class_with_lang(m: &mut Module, desc: &str, lang: SourceLang) -> ClassId {
        let sym = m.sym.intern(desc);
        let mut cls = ClassData::new(sym, sym);
        cls.source_lang = lang;
        let id = ClassId::new(m.classes.len() as u32);
        m.classes.push(cls);
        id
    }

    #[test]
    fn default_dynamic_abi_places_this_at_params_2() {
        assert_eq!(FrameAbi::default(), FrameAbi::DYNAMIC_DEFAULT);
        assert_eq!(FrameSlots::THIS_ONLY, FrameSlots::STATIC_INSTANCE);

        let mut m = bare_module();
        let f = bare_func(&mut m, 3);
        let fd = &m.functions[f.index()];
        assert!(!fd.frame_abi.explicit);
        assert!(FrameSlots::has_extra(&m, fd));
        assert_eq!(FrameSlots::of(&m, fd), FrameSlots::DEFAULT);
        assert_eq!(FrameSlots::DEFAULT.formal_offset(), 3);
        assert_eq!(
            this_param_index(&m, fd),
            Some(2),
            "0xF default: [func][new.target][this] -> this at params[2]"
        );
    }

    #[test]
    fn from_call_type_bits_and_hermes_default_decode_all_slot_combinations() {
        let mut m = bare_module();

        // 0b1001: func + this, no new.target, no extra -> this shifts to params[1].
        let abi_no_nt = FrameAbi::from_call_type_bits(0b1001);
        assert!(abi_no_nt.explicit);
        assert!(!abi_no_nt.has_extra_argc);
        let f_no_nt = bare_func_with_abi(
            &mut m,
            ClassId::new(0),
            Dialect::DynamicEcma,
            Modifiers::NONE,
            abi_no_nt,
            2,
        );
        let fd_no_nt = &m.functions[f_no_nt.index()];
        assert!(!FrameSlots::has_extra(&m, fd_no_nt));
        assert_eq!(this_param_index(&m, fd_no_nt), Some(1));

        // 0b1000: func only -> no `this` slot.
        let abi_no_this = FrameAbi::from_call_type_bits(0b1000);
        let f_no_this = bare_func_with_abi(
            &mut m,
            ClassId::new(0),
            Dialect::DynamicEcma,
            Modifiers::NONE,
            abi_no_this,
            2,
        );
        assert_eq!(this_param_index(&m, &m.functions[f_no_this.index()]), None);

        // All-ones (u32::MAX / -1i32 as u32) -> full 0xF slots + extra, explicit = true.
        let abi_all = FrameAbi::from_call_type_bits((-1i32) as u32);
        assert_eq!(abi_all.slots, FrameSlots::DEFAULT);
        assert!(abi_all.has_extra_argc);
        assert!(abi_all.explicit);

        // 0b0101: this + extra only.
        let abi_this_extra = FrameAbi::from_call_type_bits(0b0101);
        assert_eq!(abi_this_extra.slots, FrameSlots::THIS_ONLY);
        assert!(abi_this_extra.has_extra_argc);
        assert!(abi_this_extra.explicit);

        // HERMES_DEFAULT: H = 1 ([this] at params[0]), no extra, explicit = true.
        let f_hermes = bare_func_with_abi(
            &mut m,
            ClassId::new(0),
            Dialect::DynamicEcma,
            Modifiers::NONE,
            FrameAbi::HERMES_DEFAULT,
            2,
        );
        let fd_hermes = &m.functions[f_hermes.index()];
        assert!(fd_hermes.frame_abi.explicit);
        assert!(!FrameSlots::has_extra(&m, fd_hermes));
        assert_eq!(FrameSlots::of(&m, fd_hermes), FrameSlots::THIS_ONLY);
        assert_eq!(FrameSlots::of(&m, fd_hermes).formal_offset(), 1);
        assert_eq!(this_param_index(&m, fd_hermes), Some(0));

        // Hash & Eq sanity on FrameAbi.
        let mut set = HashSet::new();
        assert!(set.insert(FrameAbi::DYNAMIC_DEFAULT));
        assert!(set.insert(FrameAbi::HERMES_DEFAULT));
        assert!(set.insert(abi_all)); // `explicit: true` distinguishes `abi_all` from `DYNAMIC_DEFAULT`!
        assert_eq!(set.len(), 3);
    }

    #[test]
    fn params_shorter_than_implicit_slots_is_malformed() {
        let mut m = bare_module();
        let f = bare_func(&mut m, 2); // 0xF default needs 3 leading slots
        assert_eq!(this_param_index(&m, &m.functions[f.index()]), None);
    }

    #[test]
    fn static_arkts_static_and_instance_methods_use_per_function_frame_abi() {
        let mut m = Module::with_dialect(Dialect::StaticArkTS);
        let ark_cls = add_class_with_lang(&mut m, "LPkg/StaticMod;", SourceLang::ArkTS);

        let f_static = bare_func_with_abi(
            &mut m,
            ark_cls,
            Dialect::StaticArkTS,
            Modifiers::STATIC,
            FrameAbi::for_static_arkts(true),
            2,
        );
        let fd_static = &m.functions[f_static.index()];
        assert_eq!(m.func_dialect(fd_static), Dialect::StaticArkTS);
        assert!(fd_static.frame_abi.explicit);
        assert!(!FrameSlots::has_extra(&m, fd_static));
        let slots_static = FrameSlots::of(&m, fd_static);
        assert_eq!(slots_static, FrameSlots::NONE);
        assert_eq!(slots_static.implicit_count(), 0);
        assert_eq!(slots_static.formal_offset(), 0);
        assert_eq!(slots_static.this_index(), None);
        assert_eq!(this_param_index(&m, fd_static), None);

        let widget_cls = add_class_with_lang(&mut m, "LPkg/Widget;", SourceLang::ArkTS);
        let name = m.sym.intern("render");
        let mut inst_fd = FunctionData::with_dialect(
            widget_cls,
            name,
            FunctionKind::Function,
            Dialect::StaticArkTS,
        );
        inst_fd.modifiers = Modifiers::PUBLIC;
        assert_eq!(inst_fd.frame_abi, FrameAbi::for_static_arkts(false));
        let inst_fn = FuncId::new(m.functions.len() as u32);
        m.functions.push(inst_fd);
        for idx in 0..2u16 {
            let val = crate::ValueId::new(m.values.len() as u32);
            m.values.push(crate::Value {
                def: crate::ValueDef::Param(idx),
                ty: crate::ty::Ty::Any,
            });
            m.functions[inst_fn.index()].params.push(val);
        }
        let fd_inst = &m.functions[inst_fn.index()];
        let slots_inst = FrameSlots::of(&m, fd_inst);
        assert_eq!(slots_inst, FrameSlots::STATIC_INSTANCE);
        assert_eq!(slots_inst.implicit_count(), 1);
        assert_eq!(slots_inst.formal_offset(), 1);
        assert_eq!(this_param_index(&m, fd_inst), Some(0));

        // Malformed 0-param instance method safely returns None instead of panicking.
        let bad = bare_func_with_abi(
            &mut m,
            widget_cls,
            Dialect::StaticArkTS,
            Modifiers::PUBLIC,
            FrameAbi::for_static_arkts(false),
            0,
        );
        assert_eq!(this_param_index(&m, &m.functions[bad.index()]), None);
    }

    #[test]
    fn mixed_module_preserves_each_functions_own_dialect_and_frame_abi() {
        let mut m = bare_module();
        let es_cls = add_class_with_lang(&mut m, "LMain;", SourceLang::EcmaScript);
        let ts_cls = add_class_with_lang(&mut m, "LTsMod;", SourceLang::TypeScript);
        let ark_cls = add_class_with_lang(&mut m, "LDynArk;", SourceLang::ArkTS);

        let es_fn = bare_func_with_abi(
            &mut m,
            es_cls,
            Dialect::DynamicEcma,
            Modifiers::STATIC,
            FrameAbi::DYNAMIC_DEFAULT,
            4,
        );
        let hermes_fn = bare_func_with_abi(
            &mut m,
            ts_cls,
            Dialect::DynamicEcma,
            Modifiers::NONE,
            FrameAbi::HERMES_DEFAULT,
            2,
        );
        let static_fn = bare_func_with_abi(
            &mut m,
            ark_cls,
            Dialect::StaticArkTS,
            Modifiers::STATIC,
            FrameAbi::for_static_arkts(true),
            2,
        );

        assert_eq!(
            m.func_dialect(&m.functions[es_fn.index()]),
            Dialect::DynamicEcma
        );
        assert_eq!(this_param_index(&m, &m.functions[es_fn.index()]), Some(2));

        assert_eq!(
            m.func_dialect(&m.functions[hermes_fn.index()]),
            Dialect::DynamicEcma
        );
        assert_eq!(
            this_param_index(&m, &m.functions[hermes_fn.index()]),
            Some(0)
        );

        assert_eq!(
            m.func_dialect(&m.functions[static_fn.index()]),
            Dialect::StaticArkTS
        );
        assert_eq!(this_param_index(&m, &m.functions[static_fn.index()]), None);
    }
}
