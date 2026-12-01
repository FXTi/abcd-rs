//! V-I1 pins (q-P3, 2026-09-25): the vendor-name strings hardcoded in
//! `decode.rs` must track the vendor's own constants. The bridge exports
//! the vendor values (`abc_vendor_*`); a vendor rename breaks the bridge
//! build (constant name), a vendor value change fails here.
//!
//! `L_ESModuleRecord;`, `moduleRecordIdx`, and `jsonFileContent` have no
//! public in-cone vendor constant (the in-cone `collect_util.h:40` constants
//! are private; `abc2program` and `es2panda` sit outside the CI sparse cone)
//! — they stay behaviorally pinned by `erek-abc-file/tests/module_record_fields.rs`.
//!
//! Migrated from `erek-abc-file/tests/vendor_name_pins.rs` to the root
//! package's cross-crate integration layout (file-sys → file data flow:
//! the pin links erek-abc-file's constants to the erek-abc-file-sys bridge).

use erek_abc_file_sys as sys;
use std::ffi::CStr;

fn cstr(raw: *const std::os::raw::c_char) -> String {
    // SAFETY: the bridge returns pointers to process-lifetime static
    // std::strings, always NUL-terminated.
    unsafe { CStr::from_ptr(raw) }.to_str().unwrap().to_owned()
}

#[test]
fn type_summary_offset_field_matches_vendor() {
    // SAFETY: pure FFI getter returning a static NUL-terminated vendor C string.
    let vendor = cstr(unsafe { sys::abc_vendor_type_summary_field_name() });
    assert_eq!(
        erek_abc_file::TYPE_SUMMARY_OFFSET_FIELD,
        vendor,
        "vendor renamed typeSummaryOffset (ark::TYPE_SUMMARY_FIELD_NAME)"
    );
}

#[test]
fn module_request_phase_field_matches_vendor() {
    // SAFETY: pure FFI getter returning a static NUL-terminated vendor C string.
    let vendor = cstr(unsafe { sys::abc_vendor_module_request_phase_idx() });
    assert_eq!(
        erek_abc_file::MODULE_REQUEST_PHASE_FIELD,
        vendor,
        "vendor renamed moduleRequestPhaseIdx (ark::MODULE_REQUEST_PAHSE_IDX)"
    );
}

#[test]
fn scope_names_record_descriptor_matches_vendor() {
    // Our constant is the descriptor form: "L" + vendor record name + ";".
    // SAFETY: pure FFI getter returning a static NUL-terminated vendor C string.
    let vendor = cstr(unsafe { sys::abc_vendor_scope_names_record() });
    assert_eq!(
        erek_abc_file::ES_SCOPE_NAMES_RECORD_DESCRIPTOR,
        format!("L{vendor};"),
        "vendor renamed _ESScopeNamesRecord (ark::SCOPE_NAME_RECORD)"
    );
}

#[test]
fn scope_names_field_matches_vendor() {
    // SAFETY: pure FFI getter returning a static NUL-terminated vendor C string.
    let vendor = cstr(unsafe { sys::abc_vendor_scope_names_field_name() });
    assert_eq!(
        erek_abc_file::SCOPE_NAMES_FIELD,
        vendor,
        "vendor renamed scopeNames (ark::SCOPE_NAMES)"
    );
}
