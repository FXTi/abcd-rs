//! Canonical ECMA-262 built-in constructor, prototype family, callback-gap,
//! primitive-return, and telemetry classification tables (`ADR-26` §3).
//!
//! Centralizes standard ECMAScript runtime facts in `erek-analysis` so Rung-2
//! PTA, closed-dispatch sealing, and downstream taint/model crates share a
//! single authoritative source of truth with zero framework coupling.

/// Built-in ECMAScript prototype families used for receiver provenance and
/// prototype-keyed summary lookup.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ProtoFamily {
    /// `Array.prototype` (`[]`, `new Array(...)`, `AllocArray`).
    Array,
    /// `Object.prototype` (`{}`, `new Object(...)`, `AllocObject`).
    Object,
    /// `RegExp.prototype` (`/re/`, `new RegExp(...)`, `AllocRegExp`).
    RegExp,
    /// `Function.prototype` (`function`, arrow closures, `new Function(...)`).
    Function,
    /// `String.prototype` (string literals, `String(...)`, `new String(...)`).
    String,
    /// `Number.prototype` (numeric literals, `Number(...)`, `new Number(...)`).
    Number,
    /// `Boolean.prototype` (boolean literals, `Boolean(...)`, `new Boolean(...)`).
    Boolean,
    /// `Iterator.prototype` (`GetIterator` over built-in iterables).
    Iterator,
    /// `Promise.prototype` (`new Promise(...)`, `Promise.resolve(...)`, `async` functions).
    Promise,
    /// `Map.prototype` (`new Map(...)`).
    Map,
    /// `Set.prototype` (`new Set(...)`).
    Set,
}

impl ProtoFamily {
    /// Canonical `<Constructor>.prototype` summary lookup key for `self`.
    #[must_use]
    pub const fn key(self) -> &'static str {
        match self {
            Self::Array => "Array.prototype",
            Self::Object => "Object.prototype",
            Self::RegExp => "RegExp.prototype",
            Self::Function => "Function.prototype",
            Self::String => "String.prototype",
            Self::Number => "Number.prototype",
            Self::Boolean => "Boolean.prototype",
            Self::Iterator => "Iterator.prototype",
            Self::Promise => "Promise.prototype",
            Self::Map => "Map.prototype",
            Self::Set => "Set.prototype",
        }
    }
}

/// Map a global built-in constructor name (`"Array"`, `"Map"`, …) to its [`ProtoFamily`].
#[must_use]
pub fn builtin_ctor_family(name: &str) -> Option<ProtoFamily> {
    match name {
        "Array" => Some(ProtoFamily::Array),
        "Object" => Some(ProtoFamily::Object),
        "RegExp" => Some(ProtoFamily::RegExp),
        "Function" => Some(ProtoFamily::Function),
        "String" => Some(ProtoFamily::String),
        "Number" => Some(ProtoFamily::Number),
        "Boolean" => Some(ProtoFamily::Boolean),
        "Promise" => Some(ProtoFamily::Promise),
        "Map" => Some(ProtoFamily::Map),
        "Set" => Some(ProtoFamily::Set),
        _ => None,
    }
}

/// Effect of a non-callback `Array.prototype.<method>` on receiver elements.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArrayProtoMethodKind {
    /// Stores call arguments into the receiver's indexed element slot (`push`, `unshift`, `splice`, `fill`).
    MutatesElements,
    /// Reads/reorders/slices elements without storing fresh call arguments into the receiver (`pop`, `slice`, `join`, …).
    ReadOnly,
}

/// Classify a non-callback `Array.prototype` method name for Rung-2 PTA
/// incomplete-call escape scoping.
#[must_use]
pub fn classify_array_proto_method(name: &str) -> Option<ArrayProtoMethodKind> {
    match name {
        "push" | "unshift" | "splice" | "fill" => Some(ArrayProtoMethodKind::MutatesElements),
        "pop" | "shift" | "slice" | "concat" | "copyWithin" | "reverse" | "join" | "indexOf"
        | "lastIndexOf" | "includes" | "at" => Some(ArrayProtoMethodKind::ReadOnly),
        _ => None,
    }
}

/// Indirect invocation helpers on `Function.prototype`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FunctionProtoInvokeKind {
    /// `Function.prototype.call`.
    Call,
    /// `Function.prototype.apply`.
    Apply,
    /// `Function.prototype.bind`.
    Bind,
}

/// Classify `Function.prototype.{call,apply,bind}` by method name.
#[must_use]
pub fn classify_function_proto_method(name: &str) -> Option<FunctionProtoInvokeKind> {
    match name {
        "call" => Some(FunctionProtoInvokeKind::Call),
        "apply" => Some(FunctionProtoInvokeKind::Apply),
        "bind" => Some(FunctionProtoInvokeKind::Bind),
        _ => None,
    }
}

/// Whether `name` is an `Object.prototype` (or constructor-link) built-in property name.
#[must_use]
pub fn is_object_proto_builtin_prop(name: &str) -> bool {
    matches!(
        name,
        "constructor"
            | "__proto__"
            | "prototype"
            | "toString"
            | "toLocaleString"
            | "valueOf"
            | "hasOwnProperty"
            | "isPrototypeOf"
            | "propertyIsEnumerable"
            | "__defineGetter__"
            | "__defineSetter__"
            | "__lookupGetter__"
            | "__lookupSetter__"
    )
}

/// Whether `name` is a standard ECMA-262 built-in returning a primitive value
/// (`string`, `number`, `boolean`, `bigint`, `symbol`, or `undefined`) when
/// invoked as a regular function/method (without `new`).
#[must_use]
pub fn is_primitive_return_ecma_builtin(name: &str) -> bool {
    matches!(
        name,
        "JSON.stringify"
            | "Boolean"
            | "Number"
            | "String"
            | "String.raw"
            | "BigInt"
            | "Symbol"
            | "isNaN"
            | "isFinite"
            | "Number.isNaN"
            | "Number.isFinite"
            | "Number.isInteger"
            | "Number.isSafeInteger"
            | "Number.parseInt"
            | "Number.parseFloat"
            | "parseInt"
            | "parseFloat"
            | "Date.now"
            | "RegExp.prototype.test"
            | "Array.prototype.join"
            | "Array.prototype.toString"
            | "Array.prototype.indexOf"
            | "Array.prototype.lastIndexOf"
            | "Array.prototype.includes"
            | "Array.isArray"
            | "Object.is"
            | "Object.hasOwn"
            | "Object.prototype.toString"
            | "String.prototype.charCodeAt"
            | "String.prototype.codePointAt"
            | "String.prototype.repeat"
            | "String.prototype.slice"
            | "String.prototype.substring"
            | "String.prototype.substr"
            | "String.prototype.trim"
            | "String.prototype.trimStart"
            | "String.prototype.trimEnd"
            | "String.prototype.toLowerCase"
            | "String.prototype.toUpperCase"
            | "String.prototype.concat"
            | "String.prototype.replace"
            | "String.prototype.replaceAll"
            | "String.prototype.padStart"
            | "String.prototype.padEnd"
            | "String.prototype.charAt"
            | "String.prototype.indexOf"
            | "String.prototype.lastIndexOf"
            | "String.prototype.includes"
            | "String.prototype.startsWith"
            | "String.prototype.endsWith"
            | "String.prototype.toString"
            | "String.prototype.valueOf"
            | "encodeURI"
            | "encodeURIComponent"
            | "decodeURI"
            | "decodeURIComponent"
    )
}

/// Whether `name` is a standard ECMA-262 higher-order callback-gap built-in
/// that invokes its callback argument without retaining or escaping it to external state.
#[must_use]
pub fn is_pure_callback_gap_ecma_builtin(name: &str) -> bool {
    matches!(
        name,
        "Promise.prototype.then"
            | "Promise.prototype.catch"
            | "Promise.prototype.finally"
            | "Array.prototype.forEach"
            | "Array.prototype.map"
            | "Array.prototype.filter"
            | "Array.prototype.some"
            | "Array.prototype.every"
            | "Array.prototype.find"
            | "Array.prototype.findIndex"
            | "Array.prototype.flatMap"
            | "Array.prototype.reduce"
            | "Array.prototype.reduceRight"
            | "Array.prototype.sort"
            | "Map.prototype.forEach"
            | "Set.prototype.forEach"
            | "Array.from"
    )
}

/// Whether `name` is a standard ECMA-262 container extraction built-in returning
/// elements/values previously stored into the receiver container.
#[must_use]
pub fn is_container_extract_ecma_builtin(name: &str) -> bool {
    matches!(
        name,
        "Array.prototype.pop"
            | "Array.prototype.shift"
            | "Map.prototype.get"
            | "Object.values"
            | "Object.entries"
    )
}

/// Whether `name` is a standard `console.*` diagnostic/telemetry logging built-in.
#[must_use]
pub fn is_console_telemetry_builtin(name: &str) -> bool {
    matches!(
        name,
        "console.log"
            | "console.info"
            | "console.warn"
            | "console.error"
            | "console.debug"
            | "console.trace"
            | "console.dir"
            | "console.assert"
            | "console.time"
            | "console.timeEnd"
            | "console.timeLog"
            | "console.count"
            | "console.countReset"
            | "console.group"
            | "console.groupCollapsed"
            | "console.groupEnd"
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn proto_family_keys_and_ctors_roundtrip() {
        let pairs = [
            ("Array", ProtoFamily::Array, "Array.prototype"),
            ("Object", ProtoFamily::Object, "Object.prototype"),
            ("RegExp", ProtoFamily::RegExp, "RegExp.prototype"),
            ("Function", ProtoFamily::Function, "Function.prototype"),
            ("String", ProtoFamily::String, "String.prototype"),
            ("Number", ProtoFamily::Number, "Number.prototype"),
            ("Boolean", ProtoFamily::Boolean, "Boolean.prototype"),
            ("Promise", ProtoFamily::Promise, "Promise.prototype"),
            ("Map", ProtoFamily::Map, "Map.prototype"),
            ("Set", ProtoFamily::Set, "Set.prototype"),
        ];
        for (ctor, fam, expected_key) in pairs {
            assert_eq!(builtin_ctor_family(ctor), Some(fam));
            assert_eq!(fam.key(), expected_key);
        }
        assert_eq!(ProtoFamily::Iterator.key(), "Iterator.prototype");
        assert_eq!(builtin_ctor_family("Iterator"), None);
        assert_eq!(builtin_ctor_family("CustomClass"), None);
    }

    #[test]
    fn array_and_function_proto_classifiers() {
        for m in ["push", "unshift", "splice", "fill"] {
            assert_eq!(
                classify_array_proto_method(m),
                Some(ArrayProtoMethodKind::MutatesElements)
            );
        }
        for m in [
            "pop",
            "shift",
            "slice",
            "concat",
            "copyWithin",
            "reverse",
            "join",
            "indexOf",
            "lastIndexOf",
            "includes",
            "at",
        ] {
            assert_eq!(
                classify_array_proto_method(m),
                Some(ArrayProtoMethodKind::ReadOnly)
            );
        }
        assert_eq!(classify_array_proto_method("forEach"), None);

        assert_eq!(
            classify_function_proto_method("call"),
            Some(FunctionProtoInvokeKind::Call)
        );
        assert_eq!(
            classify_function_proto_method("apply"),
            Some(FunctionProtoInvokeKind::Apply)
        );
        assert_eq!(
            classify_function_proto_method("bind"),
            Some(FunctionProtoInvokeKind::Bind)
        );
        assert_eq!(classify_function_proto_method("toString"), None);
    }

    #[test]
    fn ecma_builtin_predicates() {
        assert!(is_object_proto_builtin_prop("hasOwnProperty"));
        assert!(is_object_proto_builtin_prop("__proto__"));
        assert!(!is_object_proto_builtin_prop("customField"));

        assert!(is_primitive_return_ecma_builtin("JSON.stringify"));
        assert!(is_primitive_return_ecma_builtin("Number.isSafeInteger"));
        assert!(is_primitive_return_ecma_builtin("String.prototype.slice"));
        assert!(is_primitive_return_ecma_builtin("Array.isArray"));
        assert!(!is_primitive_return_ecma_builtin("Object.keys"));
        assert!(!is_primitive_return_ecma_builtin("JSON.parse"));

        assert!(is_pure_callback_gap_ecma_builtin("Promise.prototype.then"));
        assert!(is_pure_callback_gap_ecma_builtin("Array.prototype.flatMap"));
        assert!(is_pure_callback_gap_ecma_builtin("Map.prototype.forEach"));
        assert!(is_pure_callback_gap_ecma_builtin("Set.prototype.forEach"));
        assert!(is_pure_callback_gap_ecma_builtin("Array.from"));
        assert!(!is_pure_callback_gap_ecma_builtin("Array.prototype.push"));

        assert!(is_container_extract_ecma_builtin("Array.prototype.pop"));
        assert!(is_container_extract_ecma_builtin("Map.prototype.get"));
        assert!(is_container_extract_ecma_builtin("Object.entries"));
        assert!(!is_container_extract_ecma_builtin("Object.keys"));

        assert!(is_console_telemetry_builtin("console.log"));
        assert!(is_console_telemetry_builtin("console.timeEnd"));
        assert!(!is_console_telemetry_builtin("console.custom"));
    }

    #[test]
    fn console_telemetry_builtins_cover_all_sixteen_standard_methods() {
        let standard_methods = [
            "console.log",
            "console.info",
            "console.warn",
            "console.error",
            "console.debug",
            "console.trace",
            "console.dir",
            "console.assert",
            "console.time",
            "console.timeEnd",
            "console.timeLog",
            "console.count",
            "console.countReset",
            "console.group",
            "console.groupCollapsed",
            "console.groupEnd",
        ];
        assert_eq!(standard_methods.len(), 16);
        for method in standard_methods {
            assert!(
                is_console_telemetry_builtin(method),
                "expected {method} to be recognized as a console telemetry built-in"
            );
        }
        assert!(!is_console_telemetry_builtin("console.custom"));
        assert!(!is_console_telemetry_builtin("log"));
    }
}
