/**
 * C bridge implementation for erek-abc-file-sys.
 */

#include "file_bridge.h"

#include "file.h"
#include "utils/utf.h"  // MUTF-8 -> UTF-16 conversion for string access
#include "file-inl.h"
#include "os/mem.h"
#include "class_data_accessor-inl.h"
#include "method_data_accessor-inl.h"
#include "code_data_accessor-inl.h"
#include "field_data_accessor-inl.h"
#include "literal_data_accessor-inl.h"
#include "module_data_accessor-inl.h"
#include "annotation_data_accessor.h"
#include "proto_data_accessor-inl.h"
#include "file_format_version.h"
#include "debug_info_extractor.h"
#include "index_accessor.h"
#include "file_item_container.h"
#include "file_writer.h"
#include "utils/leb128.h"
#include "utils/const_value.h"  // ark:: vendor name constants (V-I1 pins)

#include <cstdint>
#include <cstring>
#include <mutex>
#include <new>
#include <set>
#include <vector>
#include <iostream>
#include <stdexcept>
#include "zlib.h"
// file_item_container uses Timer instrumentation upstream; the vendor/ include root resolves this header.
#include "libpandabase/utils/timers.h"
#include "annotation.h"  // pandasm::Value — for annotation value type validation

// ---------------------------------------------------------------------------
// Compile-time checks: Rust enum values must match C++ definitions.
// ---------------------------------------------------------------------------

// FileType ↔ PandaFileType (file.h)
static_assert(static_cast<int8_t>(panda::panda_file::PandaFileType::FILE_FORMAT_INVALID) == -1);
static_assert(static_cast<int8_t>(panda::panda_file::PandaFileType::FILE_DYNAMIC) == 0);
static_assert(static_cast<int8_t>(panda::panda_file::PandaFileType::FILE_STATIC) == 1);

// AnnotationValueType ↔ pandasm::Value (annotation.h)
// Scalar (GetTypeAsChar)
static_assert(panda::pandasm::Value::GetTypeAsChar(panda::pandasm::Value::Type::U1) == '1');
static_assert(panda::pandasm::Value::GetTypeAsChar(panda::pandasm::Value::Type::I8) == '2');
static_assert(panda::pandasm::Value::GetTypeAsChar(panda::pandasm::Value::Type::U8) == '3');
static_assert(panda::pandasm::Value::GetTypeAsChar(panda::pandasm::Value::Type::I16) == '4');
static_assert(panda::pandasm::Value::GetTypeAsChar(panda::pandasm::Value::Type::U16) == '5');
static_assert(panda::pandasm::Value::GetTypeAsChar(panda::pandasm::Value::Type::I32) == '6');
static_assert(panda::pandasm::Value::GetTypeAsChar(panda::pandasm::Value::Type::U32) == '7');
static_assert(panda::pandasm::Value::GetTypeAsChar(panda::pandasm::Value::Type::I64) == '8');
static_assert(panda::pandasm::Value::GetTypeAsChar(panda::pandasm::Value::Type::U64) == '9');
static_assert(panda::pandasm::Value::GetTypeAsChar(panda::pandasm::Value::Type::F32) == 'A');
static_assert(panda::pandasm::Value::GetTypeAsChar(panda::pandasm::Value::Type::F64) == 'B');
static_assert(panda::pandasm::Value::GetTypeAsChar(panda::pandasm::Value::Type::STRING) == 'C');
static_assert(panda::pandasm::Value::GetTypeAsChar(panda::pandasm::Value::Type::RECORD) == 'D');
static_assert(panda::pandasm::Value::GetTypeAsChar(panda::pandasm::Value::Type::METHOD) == 'E');
static_assert(panda::pandasm::Value::GetTypeAsChar(panda::pandasm::Value::Type::ENUM) == 'F');
static_assert(panda::pandasm::Value::GetTypeAsChar(panda::pandasm::Value::Type::ANNOTATION) == 'G');
static_assert(panda::pandasm::Value::GetTypeAsChar(panda::pandasm::Value::Type::ARRAY) == 'H');
static_assert(panda::pandasm::Value::GetTypeAsChar(panda::pandasm::Value::Type::VOID) == 'I');
static_assert(panda::pandasm::Value::GetTypeAsChar(panda::pandasm::Value::Type::METHOD_HANDLE) == 'J');
static_assert(panda::pandasm::Value::GetTypeAsChar(panda::pandasm::Value::Type::STRING_NULLPTR) == '*');
static_assert(panda::pandasm::Value::GetTypeAsChar(panda::pandasm::Value::Type::LITERALARRAY) == '#');
static_assert(panda::pandasm::Value::GetTypeAsChar(panda::pandasm::Value::Type::UNKNOWN) == '0');
// Array (GetArrayTypeAsChar)
static_assert(panda::pandasm::Value::GetArrayTypeAsChar(panda::pandasm::Value::Type::U1) == 'K');
static_assert(panda::pandasm::Value::GetArrayTypeAsChar(panda::pandasm::Value::Type::I8) == 'L');
static_assert(panda::pandasm::Value::GetArrayTypeAsChar(panda::pandasm::Value::Type::U8) == 'M');
static_assert(panda::pandasm::Value::GetArrayTypeAsChar(panda::pandasm::Value::Type::I16) == 'N');
static_assert(panda::pandasm::Value::GetArrayTypeAsChar(panda::pandasm::Value::Type::U16) == 'O');
static_assert(panda::pandasm::Value::GetArrayTypeAsChar(panda::pandasm::Value::Type::I32) == 'P');
static_assert(panda::pandasm::Value::GetArrayTypeAsChar(panda::pandasm::Value::Type::U32) == 'Q');
static_assert(panda::pandasm::Value::GetArrayTypeAsChar(panda::pandasm::Value::Type::I64) == 'R');
static_assert(panda::pandasm::Value::GetArrayTypeAsChar(panda::pandasm::Value::Type::U64) == 'S');
static_assert(panda::pandasm::Value::GetArrayTypeAsChar(panda::pandasm::Value::Type::F32) == 'T');
static_assert(panda::pandasm::Value::GetArrayTypeAsChar(panda::pandasm::Value::Type::F64) == 'U');
static_assert(panda::pandasm::Value::GetArrayTypeAsChar(panda::pandasm::Value::Type::STRING) == 'V');
static_assert(panda::pandasm::Value::GetArrayTypeAsChar(panda::pandasm::Value::Type::RECORD) == 'W');
static_assert(panda::pandasm::Value::GetArrayTypeAsChar(panda::pandasm::Value::Type::METHOD) == 'X');
static_assert(panda::pandasm::Value::GetArrayTypeAsChar(panda::pandasm::Value::Type::ENUM) == 'Y');
static_assert(panda::pandasm::Value::GetArrayTypeAsChar(panda::pandasm::Value::Type::ANNOTATION) == 'Z');
static_assert(panda::pandasm::Value::GetArrayTypeAsChar(panda::pandasm::Value::Type::METHOD_HANDLE) == '@');

// Vendor enum & access-flag pins (auto-generated by scripts/vendor-gen.py)
#include "file_bridge_enum_checks.h"

// V-I1 vendor-name pins (q-P3, 2026-09-25): erek-abc-file's decode constants
// must track these vendor strings. Exporting the vendor constants turns a
// vendor rename into a loud failure — a renamed CONSTANT breaks this build,
// a changed VALUE fails the erek-abc-file vendor_name_pins test. `_ESModuleRecord;`,
// `moduleRecordIdx`, and `jsonFileContent` have no public in-cone constant
// (`collect_util.h:40` is private; `abc2program/common/abc_file_utils.h` and
// `es2panda` sit outside the CI sparse cone) — they stay behaviorally pinned
// by `erek-abc-file/tests/module_record_fields.rs`.
const char *abc_vendor_type_summary_field_name() {
    static const std::string v{ark::TYPE_SUMMARY_FIELD_NAME};
    return v.c_str();
}
const char *abc_vendor_module_request_phase_idx() {
    static const std::string v{ark::MODULE_REQUEST_PAHSE_IDX};  // upstream typo, do not "fix"
    return v.c_str();
}
const char *abc_vendor_scope_names_record() {
    static const std::string v{ark::SCOPE_NAME_RECORD};
    return v.c_str();
}
const char *abc_vendor_scope_names_field_name() {
    static const std::string v{ark::SCOPE_NAMES};
    return v.c_str();
}

using File = panda::panda_file::File;
using ClassDA = panda::panda_file::ClassDataAccessor;
using MethodDA = panda::panda_file::MethodDataAccessor;
using CodeDA = panda::panda_file::CodeDataAccessor;
using FieldDA = panda::panda_file::FieldDataAccessor;
using LiteralDA = panda::panda_file::LiteralDataAccessor;
using ModuleDA = panda::panda_file::ModuleDataAccessor;
using AnnotationDA = panda::panda_file::AnnotationDataAccessor;
using ProtoDA = panda::panda_file::ProtoDataAccessor;
using DebugExtractor = panda::panda_file::DebugInfoExtractor;
using IndexAcc = panda::panda_file::IndexAccessor;
using LiteralTag = panda::panda_file::LiteralTag;
using ModuleTag = panda::panda_file::ModuleTag;
using ItemContainer = panda::panda_file::ItemContainer;
using MemoryWriter = panda::panda_file::MemoryWriter;
using ClassItem = panda::panda_file::ClassItem;
using ForeignClassItem = panda::panda_file::ForeignClassItem;
using StringItem = panda::panda_file::StringItem;
using MethodItem = panda::panda_file::MethodItem;
using FieldItem = panda::panda_file::FieldItem;
using CodeItem = panda::panda_file::CodeItem;
using LiteralArrayItem = panda::panda_file::LiteralArrayItem;
using Type = panda::panda_file::Type;
using PrimitiveTypeItem = panda::panda_file::PrimitiveTypeItem;
using AnnotationItem = panda::panda_file::AnnotationItem;
using DebugInfoItem = panda::panda_file::DebugInfoItem;
using LineNumberProgramItem = panda::panda_file::LineNumberProgramItem;
using ProtoItem = panda::panda_file::ProtoItem;
using ForeignFieldItem = panda::panda_file::ForeignFieldItem;
using ForeignMethodItem = panda::panda_file::ForeignMethodItem;
using ScalarValueItem = panda::panda_file::ScalarValueItem;
using ArrayValueItem = panda::panda_file::ArrayValueItem;
using SourceLang = panda::panda_file::SourceLang;
using FunctionKind = panda::panda_file::FunctionKind;
using BaseClassItem = panda::panda_file::BaseClassItem;
using TypeItem = panda::panda_file::TypeItem;
using BaseMethodItem = panda::panda_file::BaseMethodItem;
using BaseItem = panda::panda_file::BaseItem;
using MethodHandleItem = panda::panda_file::MethodHandleItem;
using MethodHandleType = panda::panda_file::MethodHandleType;
using ParamAnnotationsItem = panda::panda_file::ParamAnnotationsItem;

/* ========== Compile-time guards for vendor assumptions ========== */
static_assert(File::MAGIC_SIZE == 8, "MAGIC_SIZE changed upstream");
static_assert(sizeof(float) == sizeof(uint32_t), "float size assumption for LiteralItem");
static_assert(sizeof(double) == sizeof(uint64_t), "double size assumption for LiteralItem");
static_assert(static_cast<uint8_t>(Type::TypeId::U32) == 0x08, "U32 type id changed upstream");

/* ========== Bounded string-item helpers (P0 heap-overflow fix) ==========
 *
 * A string item is [ULEB128 tag][MUTF-8 payload][NUL]: the tag declares
 * the UTF-16 length but NOT the byte length. Sizing a caller's destination
 * buffer from the tag while driving the conversion with strlen() let a
 * corrupted NUL terminator (or a bogus entity offset) make the unbounded
 * vendor converter run into neighboring items and write PAST the
 * tag-sized buffer (audit #B5 revisited; repro: single-byte mutation of a
 * method-name terminator). Every string-item reader below bounds BOTH
 * sides instead: the terminator must lie inside the file span, and the
 * conversion must produce exactly the tag-declared unit count, never more.
 */

// Length of a NUL-terminated payload, bounded by the file span. Returns
// false when no terminator exists before the end of the file.
static bool bounded_cstr_len(const File &file, const uint8_t *data, size_t *len) {
    const uint8_t *base = file.GetBase();
    size_t file_size = file.GetHeader()->file_size;
    if (data == nullptr || data < base || static_cast<size_t>(data - base) >= file_size) {
        return false;
    }
    size_t max_len = file_size - static_cast<size_t>(data - base);
    const void *nul = std::memchr(data, 0, max_len);
    if (nul == nullptr) {
        return false;
    }
    *len = static_cast<size_t>(static_cast<const uint8_t *>(nul) - data);
    return true;
}

// Validate a string item's payload and convert it to UTF-16. `out` may be
// null to only validate; otherwise at most min(out_cap, sd.utf16_length)
// units are written. Returns true only when the payload is NUL-terminated
// inside the file span AND decodes to EXACTLY the tag-declared
// sd.utf16_length units — the format's own consistency rule. Decoding uses
// the vendor pair decoder, so well-formed items convert identically to the
// old strlen-driven path (invalid sequences keep the vendor's
// first-byte fallback semantics).
static bool convert_string_utf16_bounded(const File &file, const File::StringData &sd,
                                         uint16_t *out, size_t out_cap) {
    size_t mutf8_len = 0;
    if (!bounded_cstr_len(file, sd.data, &mutf8_len)) {
        return false;
    }
    size_t cap = sd.utf16_length;
    if (out != nullptr && out_cap < cap) {
        cap = out_cap;
    }
    size_t in_pos = 0;
    size_t out_pos = 0;
    while (in_pos < mutf8_len) {
        auto [pair, nbytes] =
            panda::utf::ConvertMUtf8ToUtf16Pair(sd.data + in_pos, mutf8_len - in_pos);
        auto [p_hi, p_lo] = panda::utf::SplitUtf16Pair(pair);
        size_t units = p_hi != 0 ? 2 : 1;
        if (units > cap - out_pos) {
            return false;  // payload decodes past the tag-declared length
        }
        if (out != nullptr) {
            if (p_hi != 0) {
                out[out_pos] = p_hi;
            }
            out[out_pos + (p_hi != 0 ? 1 : 0)] = p_lo;
        }
        out_pos += units;
        in_pos += nbytes;
    }
    return out_pos == sd.utf16_length;
}

/* ========== File method implementations (merged from file_impl.cpp) ========== */
namespace panda::panda_file {

// Static member definitions
const std::array<uint8_t, File::MAGIC_SIZE> File::MAGIC {'P', 'A', 'N', 'D', 'A', '\0', '\0', '\0'};

// Constructor
File::File(std::string filename, os::mem::ConstBytePtr &&base)
    : base_(std::move(base)),
      FILENAME(std::move(filename)),
      FILENAME_HASH(0),
      UNIQ_ID(0) {}

// Destructor
File::~File() = default;

// ThrowIfWithCheck — error handling used by inline accessor methods
void File::ThrowIfWithCheck(bool cond, const std::string_view &msg,
                            const std::string_view & /*tag*/) const {
#ifdef SUPPORT_KNOWN_EXCEPTION
    if (cond) {
        throw helpers::FileAccessException(msg);
    }
#else
    (void)msg;
    if (cond) {
        std::abort();
    }
#endif
}

// GetClassId — linear scan (sufficient for our use case)
File::EntityId File::GetClassId(const uint8_t *mutf8_name) const {
    auto classes = GetClasses();
    // The query name is caller-provided and NUL-terminated by contract;
    // the item payload is bounded by the file span (never strcmp on it).
    size_t name_len = std::strlen(reinterpret_cast<const char *>(mutf8_name));
    for (size_t i = 0; i < classes.Size(); i++) {
        auto id = EntityId(classes[i]);
        auto sd = GetStringData(id);
        size_t sd_len = 0;
        if (sd.data && bounded_cstr_len(*this, sd.data, &sd_len) && sd_len == name_len &&
            std::memcmp(sd.data, mutf8_name, sd_len) == 0) {
            return id;
        }
    }
    return EntityId();
}

// ValidateChecksum — real implementation using adler32
bool File::ValidateChecksum(uint32_t *cal_checksum_out) const {
    constexpr uint32_t CHECKSUM_SIZE = 4U;
    constexpr uint32_t FILE_CONTENT_OFFSET = File::MAGIC_SIZE + CHECKSUM_SIZE;
    uint32_t file_size = GetHeader()->file_size;
    uint32_t cal_checksum = adler32(1, GetBase() + FILE_CONTENT_OFFSET,
                                     file_size - FILE_CONTENT_OFFSET);
    if (cal_checksum_out != nullptr) {
        *cal_checksum_out = cal_checksum;
    }
    return GetHeader()->checksum == cal_checksum;
}

// Factory methods
std::unique_ptr<const File> File::OpenFromMemory(os::mem::ConstBytePtr &&ptr) {
    return std::unique_ptr<const File>(new File("", std::move(ptr)));
}

// ContainsLiteralArrayInHeader — delegates to IsVersionLessOrEqual
bool ContainsLiteralArrayInHeader(const std::array<uint8_t, File::VERSION_SIZE> &version) {
    return IsVersionLessOrEqual(version, LAST_CONTAINS_LITERAL_IN_HEADER_VERSION);
}

// Validate outer File::Header table bounds and 4-byte alignment (plus every
// IndexHeader sub-table via 64-bit arithmetic) before constructing a
// panda_file::File. Upstream GetClasses / GetLiteralArrays /
// GetLineNumberProgramIndex / GetIndexHeaders / Get*Index / ValidateChecksum
// rely on debug-only ASSERTs or 32-bit size_t products on 32-bit targets.
static bool validate_abc_header(const uint8_t *buf,
                                const panda::panda_file::File::Header &header,
                                size_t buf_len,
                                std::string *err_out) {
    using HdrFile = panda::panda_file::File;
    auto set_err = [&](const char *msg) {
        if (err_out != nullptr) {
            *err_out = msg;
        }
        return false;
    };

    if (header.magic != HdrFile::MAGIC) {
        return set_err("bad magic");
    }
    if (header.file_size < sizeof(HdrFile::Header)) {
        return set_err("declared file_size smaller than header");
    }
    if (static_cast<size_t>(header.file_size) > buf_len) {
        return set_err("declared file_size exceeds buffer");
    }

    const uint64_t fsize = header.file_size;
    constexpr uint64_t kHdrSize = sizeof(HdrFile::Header);

    auto check_table = [&](uint32_t off, uint32_t count, uint64_t elem_size,
                           uint64_t align, bool allow_invalid_sentinel,
                           const char *label) -> bool {
        if (allow_invalid_sentinel && count == panda::panda_file::INVALID_INDEX) {
            return true;
        }
        if (count == 0) {
            if (allow_invalid_sentinel && off == panda::panda_file::INVALID_OFFSET) {
                return true;
            }
            if (static_cast<uint64_t>(off) > fsize) {
                return set_err(label);
            }
            return true;
        }
        if (static_cast<uint64_t>(off) < kHdrSize) {
            return set_err(label);
        }
        if (align > 1 && (static_cast<uint64_t>(off) % align) != 0) {
            return set_err(label);
        }
        const uint64_t byte_len = static_cast<uint64_t>(count) * elem_size;
        if (byte_len > fsize || static_cast<uint64_t>(off) > fsize - byte_len) {
            return set_err(label);
        }
        return true;
    };

    if (!check_table(header.foreign_off, header.foreign_size, 1, 1, false,
                     "invalid foreign region in header")) {
        return false;
    }
    if (!check_table(header.class_idx_off, header.num_classes, sizeof(uint32_t),
                     alignof(uint32_t), false, "invalid class index table in header")) {
        return false;
    }
    if (!check_table(header.lnp_idx_off, header.num_lnps, sizeof(uint32_t),
                     alignof(uint32_t), false, "invalid lnp index table in header")) {
        return false;
    }
    if (!check_table(header.literalarray_idx_off, header.num_literalarrays,
                     sizeof(uint32_t), alignof(uint32_t), true,
                     "invalid literalarray index table in header")) {
        return false;
    }
    if (!check_table(header.index_section_off, header.num_indexes,
                     sizeof(HdrFile::IndexHeader), alignof(uint32_t), false,
                     "invalid index section table in header")) {
        return false;
    }

    // Pre-validate IndexHeader 64-bit table sizes and 4-byte alignment so
    // GetClassIndex / GetMethodIndex / GetFieldIndex / GetProtoIndex can never
    // wrap 32-bit `size * 4` on 32-bit targets or form misaligned EntityId*
    // spans, while preserving upstream lazy offset bounds checks on truncated
    // item tails (`Get*Index` + `Span::SubSpan`).
    auto check_ih_subtable = [&](uint32_t off, uint32_t count, bool allow_invalid,
                                 const char *label) -> bool {
        if (allow_invalid && count == panda::panda_file::INVALID_INDEX) {
            return true;
        }
        if (count == 0) {
            return true;
        }
        if (static_cast<uint64_t>(count) * sizeof(uint32_t) > fsize) {
            return set_err(label);
        }
        if ((off % alignof(uint32_t)) != 0) {
            return set_err(label);
        }
        return true;
    };
    for (uint32_t i = 0; i < header.num_indexes; ++i) {
        HdrFile::IndexHeader ih{};
        const size_t ih_off = static_cast<size_t>(header.index_section_off) +
                              static_cast<size_t>(i) * sizeof(HdrFile::IndexHeader);
        std::memcpy(&ih, buf + ih_off, sizeof(ih));
        if (!check_ih_subtable(ih.class_idx_off, ih.class_idx_size, false,
                               "invalid class_idx in index header") ||
            !check_ih_subtable(ih.method_idx_off, ih.method_idx_size, false,
                               "invalid method_idx in index header") ||
            !check_ih_subtable(ih.field_idx_off, ih.field_idx_size, true,
                               "invalid field_idx in index header") ||
            !check_ih_subtable(ih.proto_idx_off, ih.proto_idx_size, true,
                               "invalid proto_idx in index header")) {
            return false;
        }
    }
    return true;
}

PandaFileType GetFileType(const uint8_t *data, int32_t size) {
    // Ported from upstream file.cpp (merged here; see review finding #4).
    if (data == nullptr || size < 0 || static_cast<uint32_t>(size) < sizeof(File::Header)) {
        return PandaFileType::FILE_FORMAT_INVALID;
    }

    File::Header header{};
    std::memcpy(&header, data, sizeof(header));
    uint32_t actual_size = static_cast<uint32_t>(size);
    if (actual_size < header.file_size) {
        return PandaFileType::FILE_FORMAT_INVALID;
    }

    if (!validate_abc_header(data, header, actual_size, nullptr)) {
        return PandaFileType::FILE_FORMAT_INVALID;
    }

    // OpenHarmony v7.0 (submodule pin) dropped master's FILE_TYPE_OFFSET /
    // FILE_TYPE_STATIC_FLAG / OLD_STATIC_VERSION markers; upstream now treats
    // exactly STATIC_VERSION {0,1,0,7} as the static-era marker
    // (libpandafile/file.cpp GetFileType at 4fba38e). Mirrors upstream.
    if (header.version == File::STATIC_VERSION) {
        return PandaFileType::FILE_STATIC;
    }
    return PandaFileType::FILE_DYNAMIC;
}

const char *ARCHIVE_FILENAME = "";

}  // namespace panda::panda_file

// Upstream timers.cpp depends on nlohmann/json and os::file::File write
// support, which we do not bring in. We only provide definitions for the
// two static members, initialized to the same no-op function pointers as
// upstream timers.cpp, so ScopeTimer in file_item_container.cpp is a
// zero-cost placeholder measurement.
namespace panda {
TimeStartFunc Timer::timerStart = [](const std::string_view, std::string) {};
TimeEndFunc Timer::timerEnd = [](const std::string_view, std::string) {};
}  // namespace panda

/* ========== Bridge API ========== */

struct AbcFileHandle {
    // Padded copy of the caller's buffer (audit finding #A3): several
    // vendor code paths read fixed-size blocks past the data they were
    // given (murmur3/PseudoFnv hash 4-byte blocks, LEB128 5-byte reads,
    // NUL scans). The caller's Rust buffer has no trailing slack, so we
    // copy into a buffer with 16 zero bytes of padding. The File still
    // reports the true file_size; the padding is only readable slack.
    std::vector<uint8_t> buffer;
    std::unique_ptr<const File> file;
    AbcFileHandle(std::vector<uint8_t> padded, std::unique_ptr<const File> f)
        : buffer(std::move(padded)), file(std::move(f)) {}
};

struct AbcClassAccessor {
    ClassDA accessor;
    AbcClassAccessor(const File &f, File::EntityId id) : accessor(f, id) {}
};

struct AbcMethodAccessor {
    MethodDA accessor;
    AbcMethodAccessor(const File &f, File::EntityId id) : accessor(f, id) {}
};

struct AbcCodeAccessor {
    CodeDA accessor;
    AbcCodeAccessor(const File &f, File::EntityId id) : accessor(f, id) {}
};

struct AbcFieldAccessor {
    FieldDA accessor;
    AbcFieldAccessor(const File &f, File::EntityId id) : accessor(f, id) {}
};

struct AbcLiteralAccessor {
    LiteralDA accessor;
    AbcLiteralAccessor(const File &f, File::EntityId id) : accessor(f, id) {}
};

struct AbcModuleAccessor {
    ModuleDA accessor;
    AbcModuleAccessor(const File &f, File::EntityId id) : accessor(f, id) {}
};

struct AbcAnnotationAccessor {
    AnnotationDA accessor;
    const File &file;
    AbcAnnotationAccessor(const File &f, File::EntityId id) : accessor(f, id), file(f) {}
};

struct AbcDebugInfo {
    DebugExtractor extractor;
    AbcDebugInfo(const File *f) : extractor(f) {}
};

struct AbcProtoAccessor {
    ProtoDA accessor;
    AbcProtoAccessor(const File &f, File::EntityId id) : accessor(f, id) {}
};

// Does NOT wrap the vendor IndexAccessor: its constructor indexes
// GetIndexHeaders()[header_index] with an unchecked header_index read
// from the method's access flags (UB on malformed input, audit #B2).
// All queries below re-derive the same values through bounded paths.
struct AbcIndexAccessor {
    const File *file;
    File::EntityId method_id;
    AbcIndexAccessor(const File &f, File::EntityId id) : file(&f), method_id(id) {}
};

extern "C" {

/* ========== File handle ========== */

static thread_local std::string g_open_error;

const char *abc_file_open_error(void) {
try {
    return g_open_error.c_str();
} catch (...) {
    return nullptr;
}
}

AbcFileHandle *abc_file_open(const uint8_t *data, size_t len) {
try {
    g_open_error.clear();
    if (!data || len < sizeof(File::Header)) {
        g_open_error = "buffer too small for file header";
        return nullptr;
    }
    File::Header header{};
    std::memcpy(&header, data, sizeof(header));
    if (!panda::panda_file::validate_abc_header(data, header, len, &g_open_error)) {
        return nullptr;
    }
    try {
        constexpr size_t PADDING = 16;  // slack for 4/5-byte block reads (#A3)
        std::vector<uint8_t> padded;
        padded.reserve(len + PADDING);
        padded.assign(data, data + len);
        padded.resize(len + PADDING, 0);
        auto *bytes = reinterpret_cast<std::byte *>(padded.data());
        panda::os::mem::ConstBytePtr ptr(bytes, len, nullptr);
        auto file = File::OpenFromMemory(std::move(ptr));
        if (!file) {
            g_open_error = "OpenFromMemory failed";
            return nullptr;
        }
        return new (std::nothrow) AbcFileHandle(std::move(padded), std::move(file));
    } catch (const std::exception &e) {
        g_open_error = e.what();
        return nullptr;
    }
} catch (...) {
    return nullptr;
}
}

AbcFileHandle *abc_file_open_zeropadded(const uint8_t *data, size_t padded_len) {
try {
    g_open_error.clear();
    constexpr size_t PADDING = 16;  // slack for 4/5-byte block reads (#A3)
    if (!data || padded_len < sizeof(File::Header) + PADDING) {
        g_open_error = "buffer too small for file header and zero padding";
        return nullptr;
    }
    const size_t orig_len = padded_len - PADDING;
    File::Header header{};
    std::memcpy(&header, data, sizeof(header));
    if (!panda::panda_file::validate_abc_header(data, header, orig_len, &g_open_error)) {
        return nullptr;
    }
    for (size_t i = orig_len; i < padded_len; ++i) {
        if (data[i] != 0) {
            g_open_error = "missing required 16-byte trailing zero padding";
            return nullptr;
        }
    }
    try {
        // Vendor File casts internal spans to const File::Header * /
        // const uint32_t * and BitMemoryRegion aligns down to uint64_t.
        // Borrow directly only when `data` satisfies 8-byte alignment;
        // otherwise copy into an owned aligned buffer.
        std::vector<uint8_t> aligned_buf;
        std::byte *bytes = nullptr;
        if (reinterpret_cast<uintptr_t>(data) % alignof(uint64_t) != 0) {
            aligned_buf.assign(data, data + padded_len);
            bytes = reinterpret_cast<std::byte *>(aligned_buf.data());
        } else {
            // ConstBytePtr is MapPtr<std::byte, MapPtrType::CONST>: its constructor
            // takes std::byte *, while Get() exposes only const std::byte * and a
            // null deleter never mutates or frees the borrowed slice.
            bytes = const_cast<std::byte *>(reinterpret_cast<const std::byte *>(data));
        }
        panda::os::mem::ConstBytePtr ptr(bytes, orig_len, nullptr);
        auto file = File::OpenFromMemory(std::move(ptr));
        if (!file) {
            g_open_error = "OpenFromMemory failed";
            return nullptr;
        }
        return new (std::nothrow) AbcFileHandle(std::move(aligned_buf), std::move(file));
    } catch (const std::exception &e) {
        g_open_error = e.what();
        return nullptr;
    }
} catch (...) {
    return nullptr;
}
}

void abc_file_close(AbcFileHandle *f) {
try {
    delete f;
} catch (...) {
    return;
}
}

uint32_t abc_file_num_classes(const AbcFileHandle *f) {
try {
    return f->file->GetHeader()->num_classes;
} catch (...) {
    return 0;
}
}

uint32_t abc_file_class_offset(const AbcFileHandle *f, uint32_t idx) {
try {
    auto classes = f->file->GetClasses();
    if (idx >= classes.Size()) return UINT32_MAX;
    return classes[idx];
} catch (...) {
    return UINT32_MAX;
}
}

uint32_t abc_file_num_literalarrays(const AbcFileHandle *f) {
try {
    // Versions > 12.0.6.0 (24.0.0.0) store INVALID_INDEX here; their
    // literal arrays are reachable only through instruction id indexes
    // (audit finding #A2). Return 0 so callers never iterate a bogus
    // 4-billion-element table.
    uint32_t n = f->file->GetHeader()->num_literalarrays;
    return n == panda::panda_file::INVALID_INDEX ? 0 : n;
} catch (...) {
    return 0;
}
}

uint32_t abc_file_literalarray_offset(const AbcFileHandle *f, uint32_t idx) {
try {
    auto arrays = f->file->GetLiteralArrays();
    if (idx >= arrays.Size()) return UINT32_MAX;
    return arrays[idx];
} catch (...) {
    return UINT32_MAX;
}
}


uint32_t abc_file_size(const AbcFileHandle *f) {
try {
    return f->file->GetHeader()->file_size;
} catch (...) {
    return 0;
}
}

void abc_file_version(const AbcFileHandle *f, uint8_t out[4]) {
try {
    auto &ver = f->file->GetHeader()->version;
    out[0] = ver[0]; out[1] = ver[1]; out[2] = ver[2]; out[3] = ver[3];
} catch (...) {
    return;
}
}

size_t abc_file_get_string(const AbcFileHandle *f, uint32_t offset,
                           char *buf, size_t buf_len) {
try {
    auto sd = f->file->GetStringData(File::EntityId(offset));
    if (!sd.data) return 0;
    // Bound the terminator scan by the file span (never strlen): a
    // corrupted terminator must not stretch the reported length into the
    // neighboring items.
    size_t len = 0;
    if (!bounded_cstr_len(*f->file, sd.data, &len)) return 0;
    if (buf && buf_len > 0) {
        size_t copy = len < buf_len - 1 ? len : buf_len - 1;
        std::memcpy(buf, sd.data, copy);
        buf[copy] = '\0';
        return copy;
    }
    return len;
} catch (...) {
    return 0;
}
}

size_t abc_file_get_string_utf16(const AbcFileHandle *f, uint32_t offset,
                                 uint16_t *buf, size_t buf_len) {
try {
    auto sd = f->file->GetStringData(File::EntityId(offset));
    if (!sd.data) return SIZE_MAX;
    if (!buf || buf_len == 0) {
        // Query: VALIDATE the item, then report the tag-declared unit
        // count. A malformed item (no terminator inside the file span, or
        // a payload inconsistent with the tag) reports SIZE_MAX so the
        // caller never sizes a destination buffer from an untrusted tag.
        return convert_string_utf16_bounded(*f->file, sd, nullptr, 0)
                   ? sd.utf16_length
                   : SIZE_MAX;
    }
    if (buf_len < sd.utf16_length) return SIZE_MAX;  // caller must size the buffer
    // Fill: same bounded conversion; writes at most sd.utf16_length units.
    if (!convert_string_utf16_bounded(*f->file, sd, buf, buf_len)) return SIZE_MAX;
    return sd.utf16_length;
} catch (...) {
    return SIZE_MAX;
}
}


uint32_t abc_resolve_class_index(const AbcFileHandle *f, uint32_t entity_off, uint16_t idx) {
try {
    auto id = f->file->ResolveClassIndex(File::EntityId(entity_off), idx);
    uint32_t off = id.GetOffset();
    return off == 0 ? UINT32_MAX : off;
} catch (...) {
    return UINT32_MAX;
}
}


uint32_t abc_file_get_class_id(const AbcFileHandle *f, const char *mutf8_name) {
try {
    auto id = f->file->GetClassId(reinterpret_cast<const uint8_t *>(mutf8_name));
    uint32_t off = id.GetOffset();
    return off == 0 ? UINT32_MAX : off;
} catch (...) {
    return UINT32_MAX;
}
}

int abc_file_is_external(const AbcFileHandle *f, uint32_t entity_off) {
try {
    return f->file->IsExternal(File::EntityId(entity_off)) ? 1 : 0;
} catch (...) {
    return 0;
}
}

uint32_t abc_foreign_item_name_off(const AbcFileHandle *f, uint32_t entity_off) {
try {
    const auto *header = f->file->GetHeader();
    // Read only inside the header-declared foreign region (same membership
    // test as abc_file_is_external, written in subtraction form so a
    // foreign_off + foreign_size overflow in a hostile header cannot wrap).
    if (entity_off < header->foreign_off ||
        entity_off - header->foreign_off >= header->foreign_size) {
        return UINT32_MAX;
    }
    // checked_add(4) semantics: the name field lives at item+4; reject
    // offsets whose addition would overflow or run past the declared
    // file_size before touching raw data.
    if (entity_off > UINT32_MAX - 4) return UINT32_MAX;
    const uint32_t name_field_off = entity_off + 4;
    if (name_field_off > header->file_size ||
        header->file_size - name_field_off < sizeof(uint32_t)) {
        return UINT32_MAX;
    }
    uint32_t name_off;
    std::memcpy(&name_off, f->file->GetBase() + name_field_off, sizeof(name_off));
    return name_off;
} catch (...) {
    return UINT32_MAX;
}
}


int abc_file_validate_checksum(const AbcFileHandle *f) {
try {
    return f->file->ValidateChecksum() ? 1 : 0;
} catch (...) {
    return 0;
}
}

int8_t abc_file_get_type(const uint8_t *data, int32_t size) {
try {
    return static_cast<int8_t>(panda::panda_file::GetFileType(data, size));
} catch (...) {
    return -1;
}
}


uint32_t abc_resolve_offset_by_index(const AbcFileHandle *f, uint32_t entity_off, uint16_t idx) {
try {
    auto id = f->file->ResolveOffsetByIndex(File::EntityId(entity_off), idx);
    uint32_t off = id.GetOffset();
    return off == 0 ? UINT32_MAX : off;
} catch (...) {
    return UINT32_MAX;
}
}


/* ========== Additional Header Fields ========== */

uint32_t abc_file_checksum(const AbcFileHandle *f) {
try {
    return f->file->GetHeader()->checksum;
} catch (...) {
    return UINT32_MAX;
}
}

uint32_t abc_file_foreign_off(const AbcFileHandle *f) {
try {
    return f->file->GetHeader()->foreign_off;
} catch (...) {
    return UINT32_MAX;
}
}

uint32_t abc_file_foreign_size(const AbcFileHandle *f) {
try {
    return f->file->GetHeader()->foreign_size;
} catch (...) {
    return 0;
}
}


/* ========== Version Utilities ========== */


/* ========== Proto Data Accessor ========== */

AbcProtoAccessor *abc_proto_open(const AbcFileHandle *f, uint32_t proto_off) {
try {
    return new (std::nothrow) AbcProtoAccessor(*f->file, File::EntityId(proto_off));
} catch (...) {
    return nullptr;
}
}

void abc_proto_close(AbcProtoAccessor *a) {
try {
    delete a;
} catch (...) {
    return;
}
}

uint32_t abc_proto_num_args(AbcProtoAccessor *a) {
try {
    // Re-count the shorty instead of calling GetNumArgs(): the vendor
    // implementation computes elem_num_ - 1 and underflows on an empty
    // shorty (audit #B3).
    uint32_t elems = 0;
    // Enumeration advances internal state. Other queries may already have
    // consumed it, so count with a fresh upstream accessor each time.
    ProtoDA cursor(a->accessor.GetPandaFile(), a->accessor.GetProtoId());
    cursor.EnumerateTypes([&elems](Type /*t*/) { elems++; });
    return elems == 0 ? 0 : elems - 1;
} catch (...) {
    return 0;
}
}

uint8_t abc_proto_get_return_type(const AbcProtoAccessor *a) {
try {
    return static_cast<uint8_t>(a->accessor.GetReturnType().GetId());
} catch (...) {
    return UINT8_MAX;
}
}

uint8_t abc_proto_get_arg_type(const AbcProtoAccessor *a, uint32_t idx) {
try {
    return static_cast<uint8_t>(a->accessor.GetArgType(idx).GetId());
} catch (...) {
    return UINT8_MAX;
}
}

uint32_t abc_proto_get_reference_type(AbcProtoAccessor *a, uint32_t idx) {
try {
    return a->accessor.GetReferenceType(idx).GetOffset();
} catch (...) {
    return UINT32_MAX;
}
}

uint32_t abc_proto_get_ref_num(AbcProtoAccessor *a) {
try {
    return static_cast<uint32_t>(a->accessor.GetRefNum());
} catch (...) {
    return 0;
}
}

int abc_proto_enumerate_types(AbcProtoAccessor *a, AbcProtoTypeCb cb, void *ctx) {
try {
    if (!a || !cb) return -1;
    ProtoDA cursor(a->accessor.GetPandaFile(), a->accessor.GetProtoId());
    cursor.EnumerateTypes([&](Type t) {
        cb(static_cast<uint8_t>(t.GetId()), ctx);
    });
    return 0;
} catch (...) {
    return -1;
}
}


/* ========== Class Data Accessor ========== */

AbcClassAccessor *abc_class_open(const AbcFileHandle *f, uint32_t offset) {
try {
    return new (std::nothrow) AbcClassAccessor(*f->file, File::EntityId(offset));
} catch (...) {
    return nullptr;
}
}

void abc_class_close(AbcClassAccessor *a) {
try {
    delete a;
} catch (...) {
    return;
}
}

uint32_t abc_class_super_class_off(AbcClassAccessor *a) {
try {
    return a->accessor.GetSuperClassId().GetOffset();
} catch (...) {
    return UINT32_MAX;
}
}

uint32_t abc_class_access_flags(AbcClassAccessor *a) {
try {
    return a->accessor.GetAccessFlags();
} catch (...) {
    return UINT32_MAX;
}
}


uint32_t abc_class_source_file_off(AbcClassAccessor *a) {
try {
    auto id = a->accessor.GetSourceFileId();
    if (!id) return UINT32_MAX;
    return id->GetOffset();
} catch (...) {
    return UINT32_MAX;
}
}

int abc_class_enumerate_methods(AbcClassAccessor *a, AbcMethodOffsetCb cb, void *ctx) {
try {
    if (!a || !cb) return -1;
    a->accessor.EnumerateMethods([&](panda::panda_file::MethodDataAccessor &mda) {
        cb(mda.GetMethodId().GetOffset(), ctx);
    });
    return 0;
} catch (...) {
    return -1;
}
}

int abc_class_enumerate_fields(AbcClassAccessor *a, AbcFieldOffsetCb cb, void *ctx) {
try {
    if (!a || !cb) return -1;
    a->accessor.EnumerateFields([&](panda::panda_file::FieldDataAccessor &fda) {
        cb(fda.GetFieldId().GetOffset(), ctx);
    });
    return 0;
} catch (...) {
    return -1;
}
}

uint32_t abc_class_get_ifaces_number(AbcClassAccessor *a) {
try {
    return a->accessor.GetIfacesNumber();
} catch (...) {
    return 0;
}
}

uint32_t abc_class_get_interface_id(AbcClassAccessor *a, uint32_t idx) {
try {
    return a->accessor.GetInterfaceId(idx).GetOffset();
} catch (...) {
    return UINT32_MAX;
}
}


uint8_t abc_class_get_source_lang(AbcClassAccessor *a) {
try {
    auto lang = a->accessor.GetSourceLang();
    if (!lang) return UINT8_MAX;
    return static_cast<uint8_t>(*lang);
} catch (...) {
    return UINT8_MAX;
}
}

int abc_class_enumerate_annotations(AbcClassAccessor *a, AbcAnnotationCb cb, void *ctx) {
try {
    if (!a || !cb) return -1;
    a->accessor.EnumerateAnnotations([&](File::EntityId id) {
        cb(id.GetOffset(), ctx);
    });
    return 0;
} catch (...) {
    return -1;
}
}

int abc_class_enumerate_runtime_annotations(AbcClassAccessor *a, AbcAnnotationCb cb, void *ctx) {
try {
    if (!a || !cb) return -1;
    a->accessor.EnumerateRuntimeAnnotations([&](File::EntityId id) {
        cb(id.GetOffset(), ctx);
    });
    return 0;
} catch (...) {
    return -1;
}
}

int abc_class_enumerate_type_annotations(AbcClassAccessor *a, AbcAnnotationCb cb, void *ctx) {
try {
    if (!a || !cb) return -1;
    a->accessor.EnumerateTypeAnnotations([&](File::EntityId id) {
        cb(id.GetOffset(), ctx);
    });
    return 0;
} catch (...) {
    return -1;
}
}

int abc_class_enumerate_runtime_type_annotations(AbcClassAccessor *a, AbcAnnotationCb cb, void *ctx) {
try {
    if (!a || !cb) return -1;
    a->accessor.EnumerateRuntimeTypeAnnotations([&](File::EntityId id) {
        cb(id.GetOffset(), ctx);
    });
    return 0;
} catch (...) {
    return -1;
}
}


uint32_t abc_class_get_class_id(const AbcClassAccessor *a) {
try {
    return a->accessor.GetClassId().GetOffset();
} catch (...) {
    return UINT32_MAX;
}
}

const uint8_t *abc_class_get_descriptor(const AbcClassAccessor *a) {
try {
    return a->accessor.GetDescriptor();
} catch (...) {
    return nullptr;
}
}

/* ========== Method Data Accessor ========== */

AbcMethodAccessor *abc_method_open(const AbcFileHandle *f, uint32_t offset) {
try {
    return new (std::nothrow) AbcMethodAccessor(*f->file, File::EntityId(offset));
} catch (...) {
    return nullptr;
}
}

void abc_method_close(AbcMethodAccessor *a) {
try {
    delete a;
} catch (...) {
    return;
}
}


uint32_t abc_method_access_flags(AbcMethodAccessor *a) {
try {
    return a->accessor.GetAccessFlags();
} catch (...) {
    return UINT32_MAX;
}
}

uint32_t abc_method_code_off(AbcMethodAccessor *a) {
try {
    auto id = a->accessor.GetCodeId();
    if (!id) return UINT32_MAX;
    return id->GetOffset();
} catch (...) {
    return UINT32_MAX;
}
}

uint32_t abc_method_debug_info_off(AbcMethodAccessor *a) {
try {
    auto id = a->accessor.GetDebugInfoId();
    if (!id) return UINT32_MAX;
    return id->GetOffset();
} catch (...) {
    return UINT32_MAX;
}
}


uint32_t abc_method_get_proto_id(const AbcMethodAccessor *a) {
try {
    return a->accessor.GetProtoId().GetOffset();
} catch (...) {
    return UINT32_MAX;
}
}


uint8_t abc_method_get_source_lang(AbcMethodAccessor *a) {
try {
    auto lang = a->accessor.GetSourceLang();
    if (!lang) return UINT8_MAX;
    return static_cast<uint8_t>(*lang);
} catch (...) {
    return UINT8_MAX;
}
}

int abc_method_enumerate_annotations(AbcMethodAccessor *a, AbcAnnotationCb cb, void *ctx) {
try {
    if (!a || !cb) return -1;
    a->accessor.EnumerateAnnotations([&](File::EntityId id) {
        cb(id.GetOffset(), ctx);
    });
    return 0;
} catch (...) {
    return -1;
}
}

int abc_method_enumerate_runtime_annotations(AbcMethodAccessor *a, AbcAnnotationCb cb, void *ctx) {
try {
    if (!a || !cb) return -1;
    a->accessor.EnumerateRuntimeAnnotations([&](File::EntityId id) {
        cb(id.GetOffset(), ctx);
    });
    return 0;
} catch (...) {
    return -1;
}
}

uint32_t abc_method_get_param_annotation_id(AbcMethodAccessor *a) {
try {
    auto id = a->accessor.GetParamAnnotationId();
    if (!id) return UINT32_MAX;
    return id->GetOffset();
} catch (...) {
    return UINT32_MAX;
}
}

uint32_t abc_method_get_runtime_param_annotation_id(AbcMethodAccessor *a) {
try {
    auto id = a->accessor.GetRuntimeParamAnnotationId();
    if (!id) return UINT32_MAX;
    return id->GetOffset();
} catch (...) {
    return UINT32_MAX;
}
}

int abc_param_annotations_enumerate(const AbcFileHandle *f, uint32_t item_off,
                                    AbcParamAnnotationCb cb, void *ctx) {
try {
    // Layout (vendor ParamAnnotationsItem::Write, file_items.cpp:449):
    // u32 num_params, then per param: u32 annotation count followed by
    // count * ID_SIZE (4-byte) annotation item offsets.
    auto sp = f->file->GetSpanFromId(File::EntityId(item_off));
    if (sp.Size() < sizeof(uint32_t)) return -1;
    uint32_t num_params = panda::panda_file::helpers::Read<sizeof(uint32_t)>(&sp);
    for (uint32_t param_idx = 0; param_idx < num_params; ++param_idx) {
        // A short span makes helpers::Read throw INVALID_SPAN_OFFSET; the
        // catch guard below maps that to -1.
        uint32_t count = panda::panda_file::helpers::Read<sizeof(uint32_t)>(&sp);
        for (uint32_t i = 0; i < count; ++i) {
            uint32_t annotation_off = panda::panda_file::helpers::Read<sizeof(uint32_t)>(&sp);
            if (cb(param_idx, annotation_off, ctx) != 0) return 0;
        }
    }
    return 0;
} catch (...) {
    return -1;
}
}


int abc_method_enumerate_type_annotations(AbcMethodAccessor *a, AbcAnnotationCb cb, void *ctx) {
try {
    if (!a || !cb) return -1;
    a->accessor.EnumerateTypeAnnotations([&](File::EntityId id) {
        cb(id.GetOffset(), ctx);
    });
    return 0;
} catch (...) {
    return -1;
}
}

int abc_method_enumerate_runtime_type_annotations(AbcMethodAccessor *a, AbcAnnotationCb cb, void *ctx) {
try {
    if (!a || !cb) return -1;
    a->accessor.EnumerateRuntimeTypeAnnotations([&](File::EntityId id) {
        cb(id.GetOffset(), ctx);
    });
    return 0;
} catch (...) {
    return -1;
}
}


uint32_t abc_method_get_method_id(const AbcMethodAccessor *a) {
try {
    return a->accessor.GetMethodId().GetOffset();
} catch (...) {
    return UINT32_MAX;
}
}

int abc_method_has_valid_proto(const AbcMethodAccessor *a) {
try {
    return a->accessor.HasValidProto() ? 1 : 0;
} catch (...) {
    return 0;
}
}


size_t abc_method_get_name_utf16(const AbcMethodAccessor *a, uint16_t *buf, size_t buf_len) {
try {
    auto sd = a->accessor.GetName();
    if (!sd.data) return 0;
    const File &file = a->accessor.GetPandaFile();
    if (!buf || buf_len == 0) {
        // Query: VALIDATE the item, then report the tag-declared unit
        // count; 0 on malformed (this function's existing error sentinel).
        return convert_string_utf16_bounded(file, sd, nullptr, 0) ? sd.utf16_length : 0;
    }
    if (buf_len < sd.utf16_length) return 0;
    // Fill: same bounded conversion; writes at most sd.utf16_length units.
    if (!convert_string_utf16_bounded(file, sd, buf, buf_len)) return 0;
    return sd.utf16_length;
} catch (...) {
    return 0;
}
}


/* ========== Code Data Accessor ========== */

AbcCodeAccessor *abc_code_open(const AbcFileHandle *f, uint32_t offset) {
try {
    return new (std::nothrow) AbcCodeAccessor(*f->file, File::EntityId(offset));
} catch (...) {
    return nullptr;
}
}

void abc_code_close(AbcCodeAccessor *a) {
try {
    delete a;
} catch (...) {
    return;
}
}

uint32_t abc_code_num_vregs(const AbcCodeAccessor *a) {
try {
    return a->accessor.GetNumVregs();
} catch (...) {
    return 0;
}
}

uint32_t abc_code_num_args(const AbcCodeAccessor *a) {
try {
    return a->accessor.GetNumArgs();
} catch (...) {
    return 0;
}
}

uint32_t abc_code_code_size(const AbcCodeAccessor *a) {
try {
    return a ? a->accessor.GetCodeSize() : 0;
} catch (...) {
    return 0;
}
}

uint32_t abc_code_tries_size(const AbcCodeAccessor *a) {
try {
    return a ? a->accessor.GetTriesSize() : 0;
} catch (...) {
    return 0;
}
}

const uint8_t *abc_code_instructions(const AbcCodeAccessor *a) {
try {
    return a ? a->accessor.GetInstructions() : nullptr;
} catch (...) {
    return nullptr;
}
}


int abc_code_enumerate_try_blocks_full(AbcCodeAccessor *a, AbcTryBlockFullCb cb, void *ctx) {
try {
    if (!a || !cb) return -1;
    uint32_t expected_tries = a->accessor.GetTriesSize();
    uint32_t seen_tries = 0;
    bool truncated = false;
    a->accessor.EnumerateTryBlocks([&](CodeDA::TryBlock &try_block) {
        AbcTryBlockInfo ti;
        ti.start_pc = try_block.GetStartPc();
        ti.length = try_block.GetLength();
        uint32_t wire_catches = try_block.GetNumCatches();

        std::vector<AbcCatchBlockInfo> catches;
        catches.reserve(std::min<size_t>(wire_catches, 256));
        try_block.EnumerateCatchBlocks([&](CodeDA::CatchBlock &catch_block) {
            AbcCatchBlockInfo ci;
            ci.type_idx = catch_block.GetTypeIdx();
            ci.handler_pc = catch_block.GetHandlerPc();
            ci.code_size = catch_block.GetCodeSize();
            catches.push_back(ci);
            return true;  // continue
        });
        if (catches.size() != wire_catches) {
            truncated = true;
            return false;
        }
        ti.num_catches = static_cast<uint32_t>(catches.size());

        cb(&ti, catches.data(), ctx);
        seen_tries++;
        return true;  // continue
    });
    if (truncated || seen_tries != expected_tries) {
        return -1;
    }
    return 0;
} catch (...) {
    return -1;
}
}


/* ========== Field Data Accessor ========== */

AbcFieldAccessor *abc_field_open(const AbcFileHandle *f, uint32_t offset) {
try {
    return new (std::nothrow) AbcFieldAccessor(*f->file, File::EntityId(offset));
} catch (...) {
    return nullptr;
}
}

void abc_field_close(AbcFieldAccessor *a) {
try {
    delete a;
} catch (...) {
    return;
}
}

uint32_t abc_field_name_off(const AbcFieldAccessor *a) {
try {
    return a->accessor.GetNameId().GetOffset();
} catch (...) {
    return UINT32_MAX;
}
}

uint32_t abc_field_type(AbcFieldAccessor *a) {
try {
    return a->accessor.GetType();
} catch (...) {
    return UINT32_MAX;
}
}

uint8_t abc_field_type_id(AbcFieldAccessor *a) {
try {
    uint32_t enc = a->accessor.GetType();
    return static_cast<uint8_t>(Type::GetTypeFromFieldEncoding(enc).GetId());
} catch (...) {
    return UINT8_MAX;
}
}

uint32_t abc_field_access_flags(AbcFieldAccessor *a) {
try {
    return a->accessor.GetAccessFlags();
} catch (...) {
    return UINT32_MAX;
}
}


int abc_field_enumerate_annotations(AbcFieldAccessor *a, AbcAnnotationCb cb, void *ctx) {
try {
    if (!a || !cb) return -1;
    a->accessor.EnumerateAnnotations([&](File::EntityId id) {
        cb(id.GetOffset(), ctx);
    });
    return 0;
} catch (...) {
    return -1;
}
}

int abc_field_enumerate_runtime_annotations(AbcFieldAccessor *a, AbcAnnotationCb cb, void *ctx) {
try {
    if (!a || !cb) return -1;
    a->accessor.EnumerateRuntimeAnnotations([&](File::EntityId id) {
        cb(id.GetOffset(), ctx);
    });
    return 0;
} catch (...) {
    return -1;
}
}

int abc_field_get_value_i32(AbcFieldAccessor *a, int32_t *out) {
try {
    auto val = a->accessor.GetValue<int32_t>();
    if (!val) return 0;
    *out = *val;
    return 1;
} catch (...) {
    return 0;
}
}

int abc_field_get_value_i64(AbcFieldAccessor *a, int64_t *out) {
try {
    auto val = a->accessor.GetValue<int64_t>();
    if (!val) return 0;
    *out = *val;
    return 1;
} catch (...) {
    return 0;
}
}

int abc_field_get_value_f32(AbcFieldAccessor *a, float *out) {
try {
    auto val = a->accessor.GetValue<float>();
    if (!val) return 0;
    *out = *val;
    return 1;
} catch (...) {
    return 0;
}
}

int abc_field_get_value_f64(AbcFieldAccessor *a, double *out) {
try {
    auto val = a->accessor.GetValue<double>();
    if (!val) return 0;
    *out = *val;
    return 1;
} catch (...) {
    return 0;
}
}

int abc_field_enumerate_type_annotations(AbcFieldAccessor *a, AbcAnnotationCb cb, void *ctx) {
try {
    if (!a || !cb) return -1;
    a->accessor.EnumerateTypeAnnotations([&](File::EntityId id) {
        cb(id.GetOffset(), ctx);
    });
    return 0;
} catch (...) {
    return -1;
}
}

int abc_field_enumerate_runtime_type_annotations(AbcFieldAccessor *a, AbcAnnotationCb cb, void *ctx) {
try {
    if (!a || !cb) return -1;
    a->accessor.EnumerateRuntimeTypeAnnotations([&](File::EntityId id) {
        cb(id.GetOffset(), ctx);
    });
    return 0;
} catch (...) {
    return -1;
}
}


uint32_t abc_field_get_field_id(const AbcFieldAccessor *a) {
try {
    return a->accessor.GetFieldId().GetOffset();
} catch (...) {
    return UINT32_MAX;
}
}


/* ========== Literal Data Accessor ========== */

AbcLiteralAccessor *abc_literal_open(const AbcFileHandle *f, uint32_t literal_data_off) {
try {
    return new (std::nothrow) AbcLiteralAccessor(*f->file, File::EntityId(literal_data_off));
} catch (...) {
    return nullptr;
}
}

void abc_literal_close(AbcLiteralAccessor *a) {
try {
    delete a;
} catch (...) {
    return;
}
}


// Tolerant literal-array enumerator. The vendor
// LiteralDataAccessor::EnumerateLiteralVals aborts on LiteralTag 0x00
// (TAGVALUE / INTEGER_8 — a legal 1-byte integer literal in real 12.x
// files, audit finding #A1) and on any unknown tag. This walk keeps the
// vendor [tag][value] pair semantics (count = 2N) but:
//   - treats tag 0x00 as a 1-byte INTEGER_8,
//   - bounds-checks every read,
//   - stops (never aborts) on unknown tags or truncated items.
static constexpr size_t TAG_SIZE_BC = 1;

// #13: pin every tag literal used in the switch below to the vendored
// LiteralTag enum, so an upstream renumber fails to compile instead of
// silently corrupting decode. TAGVALUE and INTEGER_8 are the same value
// (0x00) upstream; we pin TAGVALUE only.
static_assert(static_cast<uint8_t>(LiteralTag::TAGVALUE) == 0x00);  // INTEGER_8 aliases TAGVALUE
static_assert(static_cast<uint8_t>(LiteralTag::BOOL) == 0x01);
static_assert(static_cast<uint8_t>(LiteralTag::INTEGER) == 0x02);
static_assert(static_cast<uint8_t>(LiteralTag::FLOAT) == 0x03);
static_assert(static_cast<uint8_t>(LiteralTag::DOUBLE) == 0x04);
static_assert(static_cast<uint8_t>(LiteralTag::STRING) == 0x05);
static_assert(static_cast<uint8_t>(LiteralTag::METHOD) == 0x06);
static_assert(static_cast<uint8_t>(LiteralTag::GENERATORMETHOD) == 0x07);
static_assert(static_cast<uint8_t>(LiteralTag::ACCESSOR) == 0x08);
static_assert(static_cast<uint8_t>(LiteralTag::METHODAFFILIATE) == 0x09);
static_assert(static_cast<uint8_t>(LiteralTag::ARRAY_U1) == 0x0a);
static_assert(static_cast<uint8_t>(LiteralTag::ARRAY_U8) == 0x0b);
static_assert(static_cast<uint8_t>(LiteralTag::ARRAY_I8) == 0x0c);
static_assert(static_cast<uint8_t>(LiteralTag::ARRAY_U16) == 0x0d);
static_assert(static_cast<uint8_t>(LiteralTag::ARRAY_I16) == 0x0e);
static_assert(static_cast<uint8_t>(LiteralTag::ARRAY_U32) == 0x0f);
static_assert(static_cast<uint8_t>(LiteralTag::ARRAY_I32) == 0x10);
static_assert(static_cast<uint8_t>(LiteralTag::ARRAY_U64) == 0x11);
static_assert(static_cast<uint8_t>(LiteralTag::ARRAY_I64) == 0x12);
static_assert(static_cast<uint8_t>(LiteralTag::ARRAY_F32) == 0x13);
static_assert(static_cast<uint8_t>(LiteralTag::ARRAY_F64) == 0x14);
static_assert(static_cast<uint8_t>(LiteralTag::ARRAY_STRING) == 0x15);
static_assert(static_cast<uint8_t>(LiteralTag::ASYNCGENERATORMETHOD) == 0x16);
static_assert(static_cast<uint8_t>(LiteralTag::LITERALBUFFERINDEX) == 0x17);
static_assert(static_cast<uint8_t>(LiteralTag::LITERALARRAY) == 0x18);
static_assert(static_cast<uint8_t>(LiteralTag::BUILTINTYPEINDEX) == 0x19);
static_assert(static_cast<uint8_t>(LiteralTag::GETTER) == 0x1a);
static_assert(static_cast<uint8_t>(LiteralTag::SETTER) == 0x1b);
static_assert(static_cast<uint8_t>(LiteralTag::ETS_IMPLEMENTS) == 0x1c);
static_assert(static_cast<uint8_t>(LiteralTag::NULLVALUE) == 0xff);

static void abc_literal_enumerate_vals_tolerant(const File *file, uint32_t array_off,
                                                AbcLiteralValCb cb, void *ctx) {
    auto sp = file->GetSpanFromId(File::EntityId(array_off));
    if (sp.Size() < sizeof(uint32_t)) {
        return;
    }
    uint32_t count = panda::panda_file::helpers::Read<sizeof(uint32_t)>(&sp);
    AbcLiteralVal out;
    for (uint32_t i = 0; i < count; i += 2U) {
        out.data.u64_val = 0;
        out.str_data = nullptr;
        out.str_utf16_len = 0;
        if (sp.Size() < TAG_SIZE_BC) {
            return;
        }
        uint8_t tag = sp[0];
        sp = sp.SubSpan(TAG_SIZE_BC);
        auto read_u8 = [&sp]() -> bool {
            if (sp.Size() < 1) return false;
            return true;
        };
        switch (tag) {
            case 0x00:  // TAGVALUE / INTEGER_8: one-byte integer
                if (!read_u8()) return;
                out.tag = 0x00;
                out.data.u8_val = sp[0];
                sp = sp.SubSpan(1);
                break;
            case 0x01:  // BOOL
                if (!read_u8()) return;
                out.tag = 0x01;
                out.data.bool_val = sp[0];
                sp = sp.SubSpan(1);
                break;
            case 0x02:  // INTEGER
            case 0x17:  // LITERALBUFFERINDEX
                if (sp.Size() < 4) return;
                out.tag = tag;
                out.data.u32_val = panda::panda_file::helpers::Read<sizeof(uint32_t)>(&sp);
                break;
            case 0x03:  // FLOAT
                if (sp.Size() < 4) return;
                out.tag = tag;
                out.data.u32_val = panda::panda_file::helpers::Read<sizeof(uint32_t)>(&sp);
                break;
            case 0x04:  // DOUBLE
                if (sp.Size() < 8) return;
                out.tag = tag;
                out.data.u64_val = panda::panda_file::helpers::Read<sizeof(uint64_t)>(&sp);
                break;
            case 0x05:  // STRING
            case 0x06:  // METHOD
            case 0x07:  // GENERATORMETHOD
            case 0x16:  // ASYNCGENERATORMETHOD
            case 0x18:  // LITERALARRAY
            case 0x1a:  // GETTER
            case 0x1b:  // SETTER
            case 0x1c:  // ETS_IMPLEMENTS
                if (sp.Size() < 4) return;
                out.tag = tag;
                out.data.u32_val = panda::panda_file::helpers::Read<sizeof(uint32_t)>(&sp);
                break;
            case 0x08:  // ACCESSOR
            case 0x19:  // BUILTINTYPEINDEX
            case 0xff:  // NULLVALUE
                if (!read_u8()) return;
                out.tag = tag;
                out.data.u8_val = sp[0];
                sp = sp.SubSpan(1);
                break;
            case 0x09:  // METHODAFFILIATE
                if (sp.Size() < 2) return;
                out.tag = tag;
                out.data.u16_val = panda::panda_file::helpers::Read<sizeof(uint16_t)>(&sp);
                break;
            case 0x0a:  // ARRAY_U1
            case 0x0b:  // ARRAY_U8
            case 0x0c:  // ARRAY_I8
            case 0x0d:  // ARRAY_U16
            case 0x0e:  // ARRAY_I16
            case 0x0f:  // ARRAY_U32
            case 0x10:  // ARRAY_I32
            case 0x11:  // ARRAY_U64
            case 0x12:  // ARRAY_I64
            case 0x13:  // ARRAY_F32
            case 0x14:  // ARRAY_F64
            case 0x15:  // ARRAY_STRING: value = offset of the typed array data
                out.tag = tag;
                out.data.u32_val = file->GetIdFromPointer(sp.data()).GetOffset();
                // Vendor semantics (literal_data_accessor-inl.h:94-115):
                // deliver the array-data offset once, then stop — the rest
                // of the item is the array payload.
                cb(&out, ctx);
                return;
            default:
                return;  // unknown tag: stop, never abort
        }
        cb(&out, ctx);
    }
}

void abc_literal_enumerate_vals(AbcLiteralAccessor *a, uint32_t array_off,
                                AbcLiteralValCb cb, void *ctx) {
try {
    abc_literal_enumerate_vals_tolerant(&a->accessor.GetPandaFile(), array_off, cb, ctx);
} catch (...) {
    return;
}
}

static bool offset_overlaps_range(uint32_t off, uint32_t base, uint64_t byte_len) {
    if (byte_len == 0) return false;
    uint64_t end = static_cast<uint64_t>(base) + byte_len;
    return static_cast<uint64_t>(off) >= static_cast<uint64_t>(base) &&
           static_cast<uint64_t>(off) < end;
}

int abc_literal_enumerate_vals_checked(const AbcFileHandle *f, uint32_t array_off,
                                       AbcLiteralValCb cb, void *ctx) {
try {
    if (!f || !f->file) return -1;
    const File *file = f->file.get();
    const auto *hdr = file->GetHeader();
    if (offset_overlaps_range(array_off, hdr->foreign_off, hdr->foreign_size) ||
        offset_overlaps_range(array_off, hdr->class_idx_off,
                              static_cast<uint64_t>(hdr->num_classes) * sizeof(uint32_t)) ||
        offset_overlaps_range(array_off, hdr->lnp_idx_off,
                              static_cast<uint64_t>(hdr->num_lnps) * sizeof(uint32_t)) ||
        offset_overlaps_range(array_off, hdr->literalarray_idx_off,
                              static_cast<uint64_t>(hdr->num_literalarrays) * sizeof(uint32_t)) ||
        offset_overlaps_range(array_off, hdr->index_section_off,
                              static_cast<uint64_t>(hdr->num_indexes) * sizeof(File::IndexHeader))) {
        return -1;
    }

    auto sp = file->GetSpanFromId(File::EntityId(array_off));
    if (sp.Size() < sizeof(uint32_t)) return -1;
    uint32_t count = panda::panda_file::helpers::Read<sizeof(uint32_t)>(&sp);
    if (count > sp.Size()) return -1;

    AbcLiteralVal out;
    for (uint32_t i = 0; i < count; i += 2U) {
        out.data.u64_val = 0;
        out.str_data = nullptr;
        out.str_utf16_len = 0;
        if (sp.Size() < TAG_SIZE_BC) return -1;
        uint8_t tag = sp[0];
        sp = sp.SubSpan(TAG_SIZE_BC);
        switch (tag) {
            case 0x00:  // TAGVALUE / INTEGER_8
                if (i + 1U >= count || sp.Size() < 1) return -1;
                out.tag = 0x00;
                out.data.u8_val = sp[0];
                sp = sp.SubSpan(1);
                break;
            case 0x01:  // BOOL
                if (i + 1U >= count || sp.Size() < 1) return -1;
                out.tag = 0x01;
                out.data.bool_val = sp[0];
                sp = sp.SubSpan(1);
                break;
            case 0x02:  // INTEGER
            case 0x03:  // FLOAT
            case 0x17:  // LITERALBUFFERINDEX
                if (i + 1U >= count || sp.Size() < 4) return -1;
                out.tag = tag;
                out.data.u32_val = panda::panda_file::helpers::Read<sizeof(uint32_t)>(&sp);
                break;
            case 0x04:  // DOUBLE
                if (i + 1U >= count || sp.Size() < 8) return -1;
                out.tag = tag;
                out.data.u64_val = panda::panda_file::helpers::Read<sizeof(uint64_t)>(&sp);
                break;
            case 0x05:  // STRING
            case 0x1c: {  // ETS_IMPLEMENTS
                if (i + 1U >= count || sp.Size() < 4) return -1;
                uint32_t str_off = panda::panda_file::helpers::Read<sizeof(uint32_t)>(&sp);
                if (!File::EntityId(str_off).IsValid() || str_off >= hdr->file_size) return -1;
                out.tag = tag;
                out.data.u32_val = str_off;
                break;
            }
            case 0x18:  // LITERALARRAY (child offset is validated on resolution/encode)
            case 0x06:  // METHOD
            case 0x07:  // GENERATORMETHOD
            case 0x16:  // ASYNCGENERATORMETHOD
            case 0x1a:  // GETTER
            case 0x1b:  // SETTER
                if (i + 1U >= count || sp.Size() < 4) return -1;
                out.tag = tag;
                out.data.u32_val = panda::panda_file::helpers::Read<sizeof(uint32_t)>(&sp);
                break;
            case 0x08:  // ACCESSOR
            case 0x19:  // BUILTINTYPEINDEX
            case 0xff:  // NULLVALUE
                if (i + 1U >= count || sp.Size() < 1) return -1;
                out.tag = tag;
                out.data.u8_val = sp[0];
                sp = sp.SubSpan(1);
                break;
            case 0x09:  // METHODAFFILIATE
                if (i + 1U >= count || sp.Size() < 2) return -1;
                out.tag = tag;
                out.data.u16_val = panda::panda_file::helpers::Read<sizeof(uint16_t)>(&sp);
                break;
            case 0x0a:  // ARRAY_U1
            case 0x0b:  // ARRAY_U8
            case 0x0c:  // ARRAY_I8
            case 0x0d:  // ARRAY_U16
            case 0x0e:  // ARRAY_I16
            case 0x0f:  // ARRAY_U32
            case 0x10:  // ARRAY_I32
            case 0x11:  // ARRAY_U64
            case 0x12:  // ARRAY_I64
            case 0x13:  // ARRAY_F32
            case 0x14:  // ARRAY_F64
            case 0x15: {  // ARRAY_STRING
                if (i != 0 || sp.Size() < sizeof(uint32_t)) return -1;
                uint64_t elem_size = 1;
                if (tag == 0x0d || tag == 0x0e) {
                    elem_size = 2;
                } else if (tag == 0x0f || tag == 0x10 || tag == 0x13 || tag == 0x15) {
                    elem_size = 4;
                } else if (tag == 0x11 || tag == 0x12 || tag == 0x14) {
                    elem_size = 8;
                }
                auto len_sp = sp;
                uint32_t arr_len = panda::panda_file::helpers::Read<sizeof(uint32_t)>(&len_sp);
                if (static_cast<uint64_t>(len_sp.Size()) < static_cast<uint64_t>(arr_len) * elem_size) {
                    return -1;
                }
                out.tag = tag;
                out.data.u32_val = file->GetIdFromPointer(sp.data()).GetOffset();
                if (cb) cb(&out, ctx);
                return 0;
            }
            default:
                return -1;
        }
        if (cb) cb(&out, ctx);
    }
    return 0;
} catch (...) {
    return -1;
}
}


int32_t abc_literal_read_typed_array(const AbcFileHandle *f, uint32_t payload_off,
                                     uint32_t element_size,
                                     uint64_t *out_values, uint32_t max_count) {
try {
    if (!f || !f->file) return -1;
    if (element_size != 1 && element_size != 2 && element_size != 4 && element_size != 8) {
        return -1;
    }
    auto sp = f->file->GetSpanFromId(File::EntityId(payload_off));
    if (sp.Size() < sizeof(uint32_t)) return -1;
    uint32_t len = panda::panda_file::helpers::Read<sizeof(uint32_t)>(&sp);
    if (len > static_cast<uint32_t>(INT32_MAX)) return -1;
    if (static_cast<uint64_t>(sp.Size()) < static_cast<uint64_t>(len) * element_size) {
        return -1;
    }
    if (out_values != nullptr) {
        if (max_count < len) return -1;
        const uint8_t *base = sp.data();
        for (uint32_t i = 0; i < len; ++i) {
            uint64_t val = 0;
            std::memcpy(&val, base + static_cast<size_t>(i) * element_size, element_size);
            out_values[i] = val;
        }
    }
    return static_cast<int32_t>(len);
} catch (...) {
    return -1;
}
}


/* ========== Module Data Accessor ========== */

AbcModuleAccessor *abc_module_open(const AbcFileHandle *f, uint32_t offset) {
try {
    if (!f || !f->file) return nullptr;
    auto sp = f->file->GetSpanFromId(File::EntityId(offset));
    if (sp.Size() < 2 * sizeof(uint32_t)) return nullptr;
    uint32_t num_reqs = 0;
    std::memcpy(&num_reqs, sp.data() + sizeof(uint32_t), sizeof(uint32_t));
    if (static_cast<uint64_t>(sp.Size()) <
        2ULL * sizeof(uint32_t) + static_cast<uint64_t>(num_reqs) * sizeof(uint32_t)) {
        return nullptr;
    }
    return new (std::nothrow) AbcModuleAccessor(*f->file, File::EntityId(offset));
} catch (...) {
    return nullptr;
}
}

void abc_module_close(AbcModuleAccessor *a) {
try {
    delete a;
} catch (...) {
    return;
}
}

uint32_t abc_module_num_requests(const AbcModuleAccessor *a) {
try {
    return a ? static_cast<uint32_t>(a->accessor.getRequestModules().size()) : 0;
} catch (...) {
    return 0;
}
}

uint32_t abc_module_request_off(const AbcModuleAccessor *a, uint32_t idx) {
try {
    if (!a) return UINT32_MAX;
    auto &reqs = a->accessor.getRequestModules();
    if (idx >= reqs.size()) return UINT32_MAX;
    return reqs[idx];
} catch (...) {
    return UINT32_MAX;
}
}

int abc_module_enumerate_records(AbcModuleAccessor *a, AbcModuleRecordCb cb, void *ctx) {
try {
    if (!a || !cb) return -1;
    a->accessor.EnumerateModuleRecord(
        [&](ModuleTag tag, uint32_t export_name_off, uint32_t module_request_idx,
            uint32_t import_name_off, uint32_t local_name_off) {
            cb(static_cast<uint8_t>(tag), export_name_off, module_request_idx,
               import_name_off, local_name_off, ctx);
        });
    return 0;
} catch (...) {
    return -1;
}
}


/* Module-request-phase blob (`moduleRequestPhaseIdx` field values): an
 * UNTAGGED literal-array-slot blob of one u8 lazy-import flag per module
 * request. Layout from the vendored runtime reader
 * (arkcompiler_ets_runtime-master ecmascript/module/
 * module_data_extractor.cpp ModuleLazyImportFlagAccessor:178-189):
 * [u32 count][u8 flag]*. The upstream disassembler excludes these offsets
 * from tagged literal-array disassembly for the same reason
 * (disassembler.cpp:372, 1007-1008). Returns the flag count, or -1 on
 * error; cb receives each flag in order. */
int32_t abc_module_request_phase_read(const AbcFileHandle *f, uint32_t offset,
                                      void (*cb)(uint8_t flag, void *ctx), void *ctx) {
try {
    if (f == nullptr || cb == nullptr) return -1;
    auto sp = f->file->GetSpanFromId(File::EntityId(offset));
    uint32_t count = panda::panda_file::helpers::Read<sizeof(uint32_t)>(&sp);
    for (uint32_t i = 0; i < count; i++) {
        if (sp.empty()) return -1;
        cb(static_cast<uint8_t>(panda::panda_file::helpers::Read<sizeof(uint8_t)>(&sp)), ctx);
    }
    return static_cast<int32_t>(count);
} catch (...) {
    return -1;
}
}

/* ========== Annotation Data Accessor ========== */

AbcAnnotationAccessor *abc_annotation_open(const AbcFileHandle *f, uint32_t offset) {
try {
    if (!f || !f->file) return nullptr;
    auto sp = f->file->GetSpanFromId(File::EntityId(offset));
    // Pre-validate 2-byte class_idx + 2-byte count + count * (8-byte elem + 1-byte tag):
    // upstream AnnotationDataAccessor checks only count * 8, omitting the count tag bytes.
    if (sp.Size() < 4) return nullptr;
    uint16_t count = 0;
    std::memcpy(&count, sp.data() + 2, sizeof(uint16_t));
    if (static_cast<uint64_t>(sp.Size()) < 4ULL + static_cast<uint64_t>(count) * 9ULL) {
        return nullptr;
    }
    return new (std::nothrow) AbcAnnotationAccessor(*f->file, File::EntityId(offset));
} catch (...) {
    return nullptr;
}
}

void abc_annotation_close(AbcAnnotationAccessor *a) {
try {
    delete a;
} catch (...) {
    return;
}
}

uint32_t abc_annotation_class_off(const AbcAnnotationAccessor *a) {
try {
    return a->accessor.GetClassId().GetOffset();
} catch (...) {
    return UINT32_MAX;
}
}

uint32_t abc_annotation_count(const AbcAnnotationAccessor *a) {
try {
    return a->accessor.GetCount();
} catch (...) {
    return 0;
}
}


int abc_annotation_get_element(const AbcAnnotationAccessor *a, uint32_t idx,
                               struct AbcAnnotationElem *out) {
try {
    if (idx >= a->accessor.GetCount()) return -1;
    auto elem = a->accessor.GetElement(idx);
    auto tag = a->accessor.GetTag(idx);
    out->name_off = elem.GetNameId().GetOffset();
    out->tag = static_cast<uint8_t>(tag.GetItem());
    out->value = elem.GetScalarValue().GetValue();
    return 0;
} catch (...) {
    return -1;
}
}

int abc_annotation_get_array_element(const AbcAnnotationAccessor *a, uint32_t idx,
                                      struct AbcAnnotationArrayVal *out) {
try {
    if (idx >= a->accessor.GetCount()) return -1;
    auto elem = a->accessor.GetElement(idx);
    auto arr = elem.GetArrayValue();
    uint32_t count = arr.GetCount();
    // N83: the count is a file-declared ULEB128 that the safe caller feeds
    // straight to its allocator (`vec![0u64; count]` — 32 GiB for
    // u32::MAX). The vendored ArrayValue yields it unchecked, so bound it
    // here at the boundary (the N81 bounded-string pattern): every element
    // occupies >= 1 byte, hence a well-formed array's count can never
    // exceed the payload bytes between the count prefix and the end of the
    // declared file. A count past that is malformed input — fail loudly
    // instead of yielding an allocation-sized number.
    auto sp = a->file.GetSpanFromId(arr.GetId());
    if (sp.empty()) return -1;
    auto [cnt, prefix_len, ok] = panda::leb128::DecodeUnsigned<uint32_t>(sp.data());
    // The vendored ArrayValue ctor already read this prefix through
    // helpers::ReadULeb128, which throws unless it is complete and inside
    // the span, so prefix_len <= sp.Size() holds here.
    if (!ok) return -1;
    if (static_cast<uint64_t>(count) > sp.Size() - prefix_len) return -1;
    out->count = count;
    out->entity_off = arr.GetId().GetOffset();
    return 0;
} catch (...) {
    return -1;
}
}


int abc_annotation_get_value_i64(const AbcAnnotationAccessor *a, uint32_t idx, int64_t *out) {
try {
    if (idx >= a->accessor.GetCount()) return -1;
    auto elem = a->accessor.GetElement(idx);
    *out = elem.GetScalarValue().Get<int64_t>();
    return 0;
} catch (...) {
    return -1;
}
}

int abc_annotation_get_value_u64(const AbcAnnotationAccessor *a, uint32_t idx, uint64_t *out) {
try {
    if (idx >= a->accessor.GetCount()) return -1;
    auto elem = a->accessor.GetElement(idx);
    *out = elem.GetScalarValue().Get<uint64_t>();
    return 0;
} catch (...) {
    return -1;
}
}

int abc_annotation_get_value_f64(const AbcAnnotationAccessor *a, uint32_t idx, double *out) {
try {
    if (idx >= a->accessor.GetCount()) return -1;
    auto elem = a->accessor.GetElement(idx);
    *out = elem.GetScalarValue().Get<double>();
    return 0;
} catch (...) {
    return -1;
}
}

int abc_annotation_array_read(const AbcFileHandle *f, uint32_t entity_off,
                               uint32_t element_size, uint32_t count,
                               uint64_t *out_values, uint32_t max_count) {
try {
    // #10: element_size feeds memcpy into an 8-byte uint64_t — whitelist it.
    if (element_size != 1 && element_size != 2 && element_size != 4 && element_size != 8) return -1;
    auto sp = f->file->GetSpanFromId(File::EntityId(entity_off));
    if (sp.empty()) return -1;

    // Skip the ULEB128 count prefix. The raw-pointer decode reads at most 5
    // bytes and the handle's buffer is zero-padded (audit #A3), but the
    // prefix must still lie inside the span — otherwise SubSpan's size
    // would underflow.
    auto [cnt, bytes_read, ok] = panda::leb128::DecodeUnsigned<uint32_t>(sp.data());
    if (!ok || bytes_read > sp.Size()) return -1;
    auto data = sp.SubSpan(bytes_read);

    // N83: clamp the element count by the payload span. The loop below
    // already stops at the span end (same return value either way); making
    // the bound explicit keeps the u32 product element_size*i below
    // data.Size(), so it can never wrap for a pathological caller count.
    uint32_t n = std::min(count, max_count);
    uint64_t span_cap = data.Size() / element_size;
    if (span_cap < n) n = static_cast<uint32_t>(span_cap);
    for (uint32_t i = 0; i < n; ++i) {
        auto elem = data.SubSpan(element_size * i);
        if (elem.Size() < element_size) return static_cast<int>(i);
        uint64_t val = 0;
        std::memcpy(&val, elem.data(), element_size);
        out_values[i] = val;
    }
    return static_cast<int>(n);
} catch (...) {
    return -1;
}
}

/* ========== MethodHandle ========== */

int abc_method_handle_read(const AbcFileHandle *f, uint32_t offset,
                           uint8_t *out_type, uint32_t *out_entity_off) {
try {
    if (!f || !f->file || !out_type || !out_entity_off) return -1;
    auto sp = f->file->GetSpanFromId(File::EntityId(offset));
    // MethodHandleItem is 1-byte type (0..=8) + 1..=5-byte ULEB128 entity offset.
    // The file buffer carries 16 zero-padding slack bytes so DecodeUnsigned never
    // reads past the allocation; check `1 + n <= sp.Size()` against true file_size.
    if (sp.Size() < 2) return -1;
    uint8_t mh_type = sp[0];
    if (mh_type > 8) return -1;

    auto [entity_off, n, ok] = panda::leb128::DecodeUnsigned<uint32_t>(sp.data() + 1);
    if (!ok || 1 + n > sp.Size()) return -1;
    *out_type = mh_type;
    *out_entity_off = entity_off;
    return 0;
} catch (...) {
    return -1;
}
}

/* ========== Debug Info Extractor ========== */

AbcDebugInfo *abc_debug_info_open(const AbcFileHandle *f) {
try {
    return new (std::nothrow) AbcDebugInfo(f->file.get());
} catch (...) {
    return nullptr;
}
}

void abc_debug_info_close(AbcDebugInfo *d) {
try {
    delete d;
} catch (...) {
    return;
}
}

void abc_debug_get_line_table(const AbcDebugInfo *d, uint32_t method_off,
                              AbcLineEntryCb cb, void *ctx) {
try {
    auto &table = d->extractor.GetLineNumberTable(File::EntityId(method_off));
    for (auto &entry : table) {
        AbcLineEntry e;
        e.offset = entry.offset;
        e.line = static_cast<uint32_t>(entry.line);
        if (cb(&e, ctx) != 0) break;
    }
} catch (...) {
    return;
}
}

void abc_debug_get_column_table(const AbcDebugInfo *d, uint32_t method_off,
                                AbcColumnEntryCb cb, void *ctx) {
try {
    auto &table = d->extractor.GetColumnNumberTable(File::EntityId(method_off));
    for (auto &entry : table) {
        AbcColumnEntry e;
        e.offset = entry.offset;
        e.column = static_cast<uint32_t>(entry.column);
        if (cb(&e, ctx) != 0) break;
    }
} catch (...) {
    return;
}
}

void abc_debug_get_local_vars(const AbcDebugInfo *d, uint32_t method_off,
                              AbcLocalVarCb cb, void *ctx) {
try {
    auto &table = d->extractor.GetLocalVariableTable(File::EntityId(method_off));
    for (auto &info : table) {
        AbcLocalVarInfo v;
        v.name = info.name.c_str();
        v.type = info.type.c_str();
        v.type_signature = info.type_signature.c_str();
        v.reg_number = info.reg_number;
        v.start_offset = info.start_offset;
        v.end_offset = info.end_offset;
        if (cb(&v, ctx) != 0) break;
    }
} catch (...) {
    return;
}
}

const char *abc_debug_get_source_file(const AbcDebugInfo *d, uint32_t method_off) {
try {
    return d->extractor.GetSourceFile(File::EntityId(method_off));
} catch (...) {
    return nullptr;
}
}

const char *abc_debug_get_source_code(const AbcDebugInfo *d, uint32_t method_off) {
try {
    return d->extractor.GetSourceCode(File::EntityId(method_off));
} catch (...) {
    return nullptr;
}
}

void abc_debug_get_parameter_info(const AbcDebugInfo *d, uint32_t method_off,
                                   AbcParamInfoCb cb, void *ctx) {
try {
    auto &params = d->extractor.GetParameterInfo(File::EntityId(method_off));
    for (auto &p : params) {
        AbcParamInfo info;
        info.name = p.name.c_str();
        info.signature = p.signature.c_str();
        if (cb(&info, ctx) != 0) break;
    }
} catch (...) {
    return;
}
}


/* ========== Index Accessor ========== */

AbcIndexAccessor *abc_index_open(const AbcFileHandle *f, uint32_t method_off) {
try {
    return new (std::nothrow) AbcIndexAccessor(*f->file, File::EntityId(method_off));
} catch (...) {
    return nullptr;
}
}

void abc_index_close(AbcIndexAccessor *a) {
try {
    delete a;
} catch (...) {
    return;
}
}


uint8_t abc_index_get_function_kind(const AbcIndexAccessor *a) {
try {
    MethodDA mda(*a->file, a->method_id);
    uint32_t flags = mda.GetAccessFlags();
    return static_cast<uint8_t>((flags & panda::panda_file::FUNCTION_KIND_MASK) >>
                               panda::panda_file::FLAG_WIDTH);
} catch (...) {
    return UINT8_MAX;
}
}


/* ========== ABC Builder ========== */

/* Line-number-program ops are staged and flushed after the first
 * ComputeLayout: operands such as EmitSetFile encode string item offsets,
 * which do not exist before layout. Flushing happens in finalize and in
 * every dedup entry point (dedup must hash fully-built programs). */

enum AbcLnpOp : uint8_t {
    ABC_LNP_OP_END = 0,
    ABC_LNP_OP_ADVANCE_PC,
    ABC_LNP_OP_ADVANCE_LINE,
    ABC_LNP_OP_SPECIAL,
    ABC_LNP_OP_COLUMN,
    ABC_LNP_OP_START_LOCAL,
    ABC_LNP_OP_START_LOCAL_EXTENDED,
    ABC_LNP_OP_END_LOCAL,
    ABC_LNP_OP_SET_FILE,
    ABC_LNP_OP_SET_SOURCE_CODE,
};

struct AbcStagedLnpOp {
    uint8_t op;
    uint32_t lnp;
    uint32_t debug;
    uint32_t a;  // u32 payload / first string handle
    int32_t b;   // i32 payload (register numbers, line deltas)
    uint32_t c;  // second string handle (start_local type)
    uint32_t d;  // third string handle (start_local_extended signature)
};

struct AbcBuilder {
    // Upstream uses process-global API settings. Keep each builder's policy
    // here and activate it only while calling version-sensitive writer code.
    uint8_t api = 0;
    std::string sub_api = panda::panda_file::DEFAULT_SUB_API_VERSION;
    ItemContainer container;
    std::vector<uint8_t> output;
    // Handle tables: index → raw pointer (owned by container)
    std::vector<ClassItem *> classes;
    std::vector<ForeignClassItem *> foreign_classes;
    std::vector<StringItem *> strings;
    std::vector<LiteralArrayItem *> literal_arrays;
    std::vector<std::string> literal_array_ids;
    std::vector<MethodItem *> methods;
    std::vector<std::vector<std::vector<AnnotationItem *>>> method_compile_param_anns;
    std::vector<std::vector<std::vector<AnnotationItem *>>> method_runtime_param_anns;
    struct CodeIdRelocation {
        MethodItem *owner;
        uint32_t byte_offset;
        uint32_t operand;
        panda::panda_file::IndexedItem *target;
    };
    // Registered code-id relocations, applied at finalize after layout.
    // Deliberately NOT cleared at finalize: vendored
    // BytecodeInst::UpdateId overwrites the operand field (plain Write), so
    // re-applying is idempotent when layout is unchanged and CORRECTIVE when
    // items added after a first finalize shifted the layout (clearing would
    // leave the old patches stale). Pinned by
    // erek-abc-file/tests/double_finalize.rs.
    std::vector<CodeIdRelocation> code_id_relocations;
    std::vector<FieldItem *> fields;
    std::vector<CodeItem *> code_items;
    // Owner method per code item (upstream keeps this in CodeItem::methods_;
    // we keep a parallel table because the bridge needs it before the method
    // is attached — CatchBlock stores the MethodItem for region-index lookup).
    std::vector<MethodItem *> code_owners;
    struct PendingCatch {
        uint32_t type_class_handle;  // UINT32_MAX = catch-all
        uint32_t handler_pc;
        uint32_t code_size;
    };
    struct PendingTryBlock {
        uint32_t start_pc;
        uint32_t length;
        std::vector<PendingCatch> catches;
    };
    // Indexed directly by `code_handle` (`O(T_method)` flush on `method_set_code`).
    std::vector<std::vector<PendingTryBlock>> pending_try_blocks_by_code;
    std::vector<DebugInfoItem *> debug_infos;
    std::vector<LineNumberProgramItem *> lnps;
    std::vector<AnnotationItem *> annotations;
    std::vector<ProtoItem *> protos;
    std::vector<ForeignFieldItem *> foreign_fields;
    std::vector<ForeignMethodItem *> foreign_methods;
    std::vector<MethodHandleItem *> method_handle_items;
    // Staged literal items: flushed to LiteralArrayItem in finalize.
    // Deliberately NOT cleared at finalize: vendored LiteralArrayItem::AddItems
    // is items_.assign (replace, not append), so re-flushing is idempotent,
    // and retaining the staging keeps items staged AFTER a first finalize
    // accumulating correctly (a cleared staging + assign would drop the
    // earlier items). Second finalize is therefore byte-identical — pinned by
    // erek-abc-file/tests/double_finalize.rs.
    std::vector<std::vector<panda::panda_file::LiteralItem>> literal_items_staging;
    // Staged line-number-program ops: flushed after the first ComputeLayout
    std::vector<AbcStagedLnpOp> lnp_staging;

    // Resolve tagged class handle: high bit = foreign class
    BaseClassItem *ResolveClassHandle(uint32_t handle) {
        if (handle & 0x80000000u) {
            uint32_t idx = handle & 0x7FFFFFFFu;
            if (idx >= foreign_classes.size()) return nullptr;
            return foreign_classes[idx];
        }
        if (handle >= classes.size()) return nullptr;
        return classes[handle];
    }
};

static std::mutex g_builder_version_mutex;

class BuilderVersionScope {
public:
    explicit BuilderVersionScope(const AbcBuilder *b)
        : lock_(g_builder_version_mutex), previous_api_(ItemContainer::GetApi()),
          previous_sub_api_(ItemContainer::GetSubApi()) {
        ItemContainer::SetApi(b->api);
        ItemContainer::SetSubApi(b->sub_api);
    }
    ~BuilderVersionScope() {
        ItemContainer::SetApi(previous_api_);
        ItemContainer::SetSubApi(previous_sub_api_);
    }
private:
    std::unique_lock<std::mutex> lock_;
    uint8_t previous_api_;
    std::string previous_sub_api_;
};

AbcBuilder *abc_builder_new(void) {
try {
    // ItemContainer's member LineNumberProgramIndexItem -> IndexItem reads
    // ItemContainer::GetApi() / GetSubApi() during default construction.
    std::lock_guard<std::mutex> lock(g_builder_version_mutex);
    return new (std::nothrow) AbcBuilder();
} catch (...) {
    return nullptr;
}
}

void abc_builder_free(AbcBuilder *b) {
try {
    delete b;
} catch (...) {
    return;
}
}

// Helper: resolve type_id to TypeItem*, using class_handle for reference types
static TypeItem *resolve_type(AbcBuilder *b, uint8_t type_id, uint32_t class_handle) {
    if (static_cast<Type::TypeId>(type_id) == Type::TypeId::REFERENCE) {
        auto *cls = b->ResolveClassHandle(class_handle);
        return cls;  // BaseClassItem extends TypeItem
    }
    return b->container.GetOrCreatePrimitiveTypeItem(static_cast<Type::TypeId>(type_id));
}

void abc_builder_set_api(AbcBuilder *b, uint8_t api, const char *sub_api) {
try {
    b->api = api;
    b->sub_api = sub_api ? sub_api : panda::panda_file::DEFAULT_SUB_API_VERSION;
    b->container.InvalidateComputeLayout();
} catch (...) {
    return;
}
}

int abc_builder_set_file_version(AbcBuilder *b, const uint8_t version[4]) {
    try {
        if (!b || !version) return 0;
        std::array<uint8_t, File::VERSION_SIZE> requested;
        std::memcpy(requested.data(), version, requested.size());
        // Try the upstream default subversion and the unqualified table entry.
        // No ABC tuples, API-level correspondences, or beta names are repeated
        // here. Unknown tuples must not use GetVersionByApi's fallback.
        const std::array<std::string, 2> sub_apis {
            panda::panda_file::DEFAULT_SUB_API_VERSION, std::string {}
        };
        for (const auto &entry : panda::panda_file::api_version_map) {
            for (const auto &sub_api : sub_apis) {
                auto mapped = panda::panda_file::GetVersionByApi(entry.first, sub_api);
                if (mapped && *mapped == requested) {
                    abc_builder_set_api(b, entry.first, sub_api.c_str());
                    return 1;
                }
            }
        }
        return 0;
    } catch (...) { return 0; }
}

uint32_t abc_builder_add_string(AbcBuilder *b, const char *str) {
try {
    auto *item = b->container.GetOrCreateStringItem(str);
    uint32_t idx = static_cast<uint32_t>(b->strings.size());
    b->strings.push_back(item);
    return idx;
} catch (...) {
    return UINT32_MAX;
}
}

uint32_t abc_builder_add_class(AbcBuilder *b, const char *descriptor) {
try {
    auto *item = b->container.GetOrCreateClassItem(descriptor);
    uint32_t idx = static_cast<uint32_t>(b->classes.size());
    b->classes.push_back(item);
    return idx;
} catch (...) {
    return UINT32_MAX;
}
}

uint32_t abc_builder_add_foreign_class(AbcBuilder *b, const char *descriptor) {
try {
    auto *item = b->container.GetOrCreateForeignClassItem(descriptor);
    uint32_t idx = static_cast<uint32_t>(b->foreign_classes.size());
    b->foreign_classes.push_back(item);
    // Return the tagged handle (high bit = foreign) so it can be passed
    // directly to APIs that resolve class handles.
    return idx | 0x80000000u;
} catch (...) {
    return UINT32_MAX;
}
}

uint32_t abc_builder_add_global_class(AbcBuilder *b) {
try {
    auto *item = b->container.GetOrCreateGlobalClassItem();
    uint32_t idx = static_cast<uint32_t>(b->classes.size());
    b->classes.push_back(item);
    return idx;
} catch (...) {
    return UINT32_MAX;
}
}

uint32_t abc_builder_add_literal_array(AbcBuilder *b, const char *id) {
try {
    if (!b || !id) return UINT32_MAX;
    auto *item = b->container.GetOrCreateLiteralArrayItem(id);
    uint32_t idx = static_cast<uint32_t>(b->literal_arrays.size());
    b->literal_arrays.push_back(item);
    b->literal_array_ids.emplace_back(id);
    b->literal_items_staging.emplace_back();
    return idx;
} catch (...) {
    return UINT32_MAX;
}
}

uint32_t abc_builder_class_add_field(AbcBuilder *b, uint32_t class_handle,
                                      const char *name, uint8_t type_id,
                                      uint32_t access_flags) {
try {
    if (class_handle >= b->classes.size()) return UINT32_MAX;
    auto *cls = b->classes[class_handle];

    auto *name_item = b->container.GetOrCreateStringItem(name);
    auto *type_item = b->container.GetOrCreatePrimitiveTypeItem(
        static_cast<Type::TypeId>(type_id));

    auto *field = cls->AddField(name_item, type_item, access_flags);

    uint32_t idx = static_cast<uint32_t>(b->fields.size());
    b->fields.push_back(field);
    return idx;
} catch (...) {
    return UINT32_MAX;
}
}

uint32_t abc_builder_class_add_field_ex(AbcBuilder *b, uint32_t class_handle,
                                         const char *name, uint8_t type_id,
                                         uint32_t ref_class_handle, uint32_t access_flags) {
try {
    if (class_handle >= b->classes.size()) return UINT32_MAX;
    auto *cls = b->classes[class_handle];
    auto *name_item = b->container.GetOrCreateStringItem(name);
    auto *type_item = resolve_type(b, type_id, ref_class_handle);
    if (!type_item) return UINT32_MAX;
    auto *field = cls->AddField(name_item, type_item, access_flags);
    uint32_t idx = static_cast<uint32_t>(b->fields.size());
    b->fields.push_back(field);
    return idx;
} catch (...) {
    return UINT32_MAX;
}
}

void abc_builder_literal_array_add_u8(AbcBuilder *b, uint32_t lit_handle, uint8_t val) {
try {
    if (lit_handle >= b->literal_items_staging.size()) return;
    b->literal_items_staging[lit_handle].emplace_back(val);
} catch (...) {
    return;
}
}

void abc_builder_literal_array_add_u16(AbcBuilder *b, uint32_t lit_handle, uint16_t val) {
try {
    if (lit_handle >= b->literal_items_staging.size()) return;
    b->literal_items_staging[lit_handle].emplace_back(val);
} catch (...) {
    return;
}
}

void abc_builder_literal_array_add_u32(AbcBuilder *b, uint32_t lit_handle, uint32_t val) {
try {
    if (lit_handle >= b->literal_items_staging.size()) return;
    b->literal_items_staging[lit_handle].emplace_back(val);
} catch (...) {
    return;
}
}

void abc_builder_literal_array_add_u64(AbcBuilder *b, uint32_t lit_handle, uint64_t val) {
try {
    if (lit_handle >= b->literal_items_staging.size()) return;
    b->literal_items_staging[lit_handle].emplace_back(val);
} catch (...) {
    return;
}
}

void abc_builder_literal_array_add_bool(AbcBuilder *b, uint32_t lit_handle, uint8_t val) {
try {
    if (lit_handle >= b->literal_items_staging.size()) return;
    b->literal_items_staging[lit_handle].emplace_back(static_cast<uint8_t>(val ? 1 : 0));
} catch (...) {
    return;
}
}


void abc_builder_literal_array_add_string(AbcBuilder *b, uint32_t lit_handle, uint32_t string_handle) {
try {
    if (lit_handle >= b->literal_items_staging.size()) return;
    if (string_handle >= b->strings.size()) return;
    b->literal_items_staging[lit_handle].emplace_back(b->strings[string_handle]);
} catch (...) {
    return;
}
}

void abc_builder_literal_array_add_method(AbcBuilder *b, uint32_t lit_handle, uint32_t method_handle) {
try {
    if (lit_handle >= b->literal_items_staging.size()) return;
    if (method_handle >= b->methods.size()) return;
    b->literal_items_staging[lit_handle].emplace_back(b->methods[method_handle]);
} catch (...) {
    return;
}
}

void abc_builder_literal_array_add_literalarray(AbcBuilder *b, uint32_t lit_handle, uint32_t ref_handle) {
try {
    if (lit_handle >= b->literal_items_staging.size()) return;
    if (ref_handle >= b->literal_arrays.size()) return;
    b->literal_items_staging[lit_handle].emplace_back(b->literal_arrays[ref_handle]);
} catch (...) {
    return;
}
}

int32_t abc_builder_literal_array_add_module_data(AbcBuilder *b, uint32_t lit_handle,
                                                  const uint32_t *request_handles,
                                                  uint32_t num_requests,
                                                  const AbcModuleRecordDef *records,
                                                  uint32_t num_records) {
try {
    if (lit_handle >= b->literal_items_staging.size()) return -1;
    if (num_requests > 0 && request_handles == nullptr) return -1;
    if (num_records > 0 && records == nullptr) return -1;
    auto string_item = [&](uint32_t handle) -> StringItem * {
        if (handle >= b->strings.size()) return nullptr;
        return b->strings[handle];
    };
    // Validate everything BEFORE staging so a failure leaves no partial blob.
    for (uint32_t i = 0; i < num_requests; i++) {
        if (string_item(request_handles[i]) == nullptr) return -1;
    }
    for (uint32_t i = 0; i < num_records; i++) {
        const auto &rec = records[i];
        if (rec.module_request_idx > UINT16_MAX) return -1;
        // Required names per vendored layout (module_data_accessor-inl.h).
        switch (static_cast<ModuleTag>(rec.tag)) {
            case ModuleTag::REGULAR_IMPORT:
                if (string_item(rec.local_name_handle) == nullptr) return -1;
                if (string_item(rec.import_name_handle) == nullptr) return -1;
                break;
            case ModuleTag::NAMESPACE_IMPORT:
                if (string_item(rec.local_name_handle) == nullptr) return -1;
                break;
            case ModuleTag::LOCAL_EXPORT:
                if (string_item(rec.local_name_handle) == nullptr) return -1;
                if (string_item(rec.export_name_handle) == nullptr) return -1;
                break;
            case ModuleTag::INDIRECT_EXPORT:
                if (string_item(rec.export_name_handle) == nullptr) return -1;
                if (string_item(rec.import_name_handle) == nullptr) return -1;
                break;
            case ModuleTag::STAR_EXPORT:
                break;
            default:
                return -1;  // unknown ModuleTag
        }
    }

    auto &staging = b->literal_items_staging[lit_handle];
    // Blob layout (module_data_accessor.cpp ctor): after the u32 item-count
    // header written by LiteralArrayItem itself come the module requests...
    staging.emplace_back(num_requests);
    for (uint32_t i = 0; i < num_requests; i++) {
        staging.emplace_back(string_item(request_handles[i]));
    }
    // ...then per-tag sections in vendored enumeration order
    // (module_data_accessor-inl.h EnumerateModuleRecord).
    static constexpr ModuleTag SECTION_ORDER[] = {
        ModuleTag::REGULAR_IMPORT,
        ModuleTag::NAMESPACE_IMPORT,
        ModuleTag::LOCAL_EXPORT,
        ModuleTag::INDIRECT_EXPORT,
        ModuleTag::STAR_EXPORT,
    };
    for (auto section : SECTION_ORDER) {
        uint32_t count = 0;
        for (uint32_t i = 0; i < num_records; i++) {
            if (records[i].tag == static_cast<uint8_t>(section)) count++;
        }
        staging.emplace_back(count);
        for (uint32_t i = 0; i < num_records; i++) {
            const auto &rec = records[i];
            if (rec.tag != static_cast<uint8_t>(section)) continue;
            const auto idx = static_cast<uint16_t>(rec.module_request_idx);
            switch (section) {
                case ModuleTag::REGULAR_IMPORT:
                    staging.emplace_back(string_item(rec.local_name_handle));
                    staging.emplace_back(string_item(rec.import_name_handle));
                    staging.emplace_back(idx);
                    break;
                case ModuleTag::NAMESPACE_IMPORT:
                    staging.emplace_back(string_item(rec.local_name_handle));
                    staging.emplace_back(idx);
                    break;
                case ModuleTag::LOCAL_EXPORT:
                    staging.emplace_back(string_item(rec.local_name_handle));
                    staging.emplace_back(string_item(rec.export_name_handle));
                    break;
                case ModuleTag::INDIRECT_EXPORT:
                    staging.emplace_back(string_item(rec.export_name_handle));
                    staging.emplace_back(string_item(rec.import_name_handle));
                    staging.emplace_back(idx);
                    break;
                case ModuleTag::STAR_EXPORT:
                    staging.emplace_back(idx);
                    break;
                default:
                    return -1;  // unreachable: tags pre-validated above
            }
        }
    }
    return 0;
} catch (...) {
    return -1;
}
}

/* Stage a module-request-phase blob: one raw u8 per flag after the u32
 * item-count header LiteralArrayItem writes itself. UNtagged — the runtime
 * reader (ModuleLazyImportFlagAccessor) expects no LiteralTag bytes, unlike
 * every other literal-array writer here. */
int32_t abc_builder_literal_array_add_module_request_phase(AbcBuilder *b, uint32_t lit_handle,
                                                           const uint8_t *flags, uint32_t num_flags) {
try {
    if (lit_handle >= b->literal_items_staging.size()) return -1;
    if (num_flags > 0 && flags == nullptr) return -1;
    auto &staging = b->literal_items_staging[lit_handle];
    for (uint32_t i = 0; i < num_flags; i++) {
        staging.emplace_back(flags[i]);
    }
    return 0;
} catch (...) {
    return -1;
}
}

/* --- 3.1 Proto --- */

uint32_t abc_builder_create_proto(AbcBuilder *b, uint8_t ret_type_id,
                                   const uint8_t *param_type_ids, uint32_t num_params) {
try {
    BuilderVersionScope version_scope(b);
    auto *ret_type = b->container.GetOrCreatePrimitiveTypeItem(
        static_cast<Type::TypeId>(ret_type_id));
    std::vector<panda::panda_file::MethodParamItem> params;
    for (uint32_t i = 0; i < num_params; i++) {
        auto *pt = b->container.GetOrCreatePrimitiveTypeItem(
            static_cast<Type::TypeId>(param_type_ids[i]));
        params.emplace_back(pt);
    }
    auto *proto = b->container.GetOrCreateProtoItem(ret_type, params);
    uint32_t idx = static_cast<uint32_t>(b->protos.size());
    b->protos.push_back(proto);
    return idx;
} catch (...) {
    return UINT32_MAX;
}
}

uint32_t abc_builder_create_proto_ex(AbcBuilder *b, uint8_t ret_type_id, uint32_t ret_class_handle,
                                      const struct AbcProtoParam *params_def, uint32_t num_params) {
try {
    BuilderVersionScope version_scope(b);
    auto *ret_type = resolve_type(b, ret_type_id, ret_class_handle);
    if (!ret_type) return UINT32_MAX;
    std::vector<panda::panda_file::MethodParamItem> params;
    for (uint32_t i = 0; i < num_params; i++) {
        auto *pt = resolve_type(b, params_def[i].type_id, params_def[i].class_handle);
        if (!pt) return UINT32_MAX;
        params.emplace_back(pt);
    }
    auto *proto = b->container.GetOrCreateProtoItem(ret_type, params);
    uint32_t idx = static_cast<uint32_t>(b->protos.size());
    b->protos.push_back(proto);
    return idx;
} catch (...) {
    return UINT32_MAX;
}
}

uint32_t abc_builder_class_add_method_with_proto(AbcBuilder *b, uint32_t class_handle,
    const char *name, uint32_t proto_handle, uint32_t access_flags,
    const uint8_t *code, uint32_t code_size, uint32_t num_vregs, uint32_t num_args) {
try {
    if (class_handle >= b->classes.size()) return UINT32_MAX;
    if (proto_handle >= b->protos.size()) return UINT32_MAX;
    auto *cls = b->classes[class_handle];
    auto *proto = b->protos[proto_handle];

    auto *name_item = b->container.GetOrCreateStringItem(name);
    auto *method = cls->AddMethod(name_item, proto, access_flags,
                                   std::vector<panda::panda_file::MethodParamItem>{});

    if (code && code_size > 0) {
        std::vector<uint8_t> insns(code, code + code_size);
        auto *code_item = b->container.CreateItem<CodeItem>(num_vregs, num_args, std::move(insns));
        method->SetCode(code_item);
    }

    uint32_t idx = static_cast<uint32_t>(b->methods.size());
    b->methods.push_back(method);
    b->method_compile_param_anns.emplace_back();
    b->method_runtime_param_anns.emplace_back();
    return idx;
} catch (...) {
    return UINT32_MAX;
}
}

/* --- 3.2 Class configuration --- */

void abc_builder_class_set_access_flags(AbcBuilder *b, uint32_t class_handle, uint32_t flags) {
try {
    if (class_handle >= b->classes.size()) return;
    b->classes[class_handle]->SetAccessFlags(flags);
} catch (...) {
    return;
}
}

void abc_builder_class_set_source_lang(AbcBuilder *b, uint32_t class_handle, uint8_t lang) {
try {
    if (class_handle >= b->classes.size()) return;
    b->classes[class_handle]->SetSourceLang(static_cast<SourceLang>(lang));
} catch (...) {
    return;
}
}

void abc_builder_class_set_super_class(AbcBuilder *b, uint32_t class_handle, uint32_t super_handle) {
try {
    if (class_handle >= b->classes.size()) return;
    auto *super_cls = b->ResolveClassHandle(super_handle);
    if (!super_cls) return;
    b->classes[class_handle]->SetSuperClass(super_cls);
} catch (...) {
    return;
}
}

void abc_builder_class_add_interface(AbcBuilder *b, uint32_t class_handle, uint32_t iface_handle) {
try {
    if (class_handle >= b->classes.size()) return;
    auto *iface = b->ResolveClassHandle(iface_handle);
    if (!iface) return;
    b->classes[class_handle]->AddInterface(iface);
} catch (...) {
    return;
}
}

void abc_builder_class_set_source_file(AbcBuilder *b, uint32_t class_handle, uint32_t string_handle) {
try {
    if (class_handle >= b->classes.size()) return;
    if (string_handle >= b->strings.size()) return;
    b->classes[class_handle]->SetSourceFile(b->strings[string_handle]);
} catch (...) {
    return;
}
}

/* --- 3.3 Method configuration --- */

void abc_builder_method_set_source_lang(AbcBuilder *b, uint32_t method_handle, uint8_t lang) {
try {
    if (method_handle >= b->methods.size()) return;
    b->methods[method_handle]->SetSourceLang(static_cast<SourceLang>(lang));
} catch (...) {
    return;
}
}

void abc_builder_method_set_function_kind(AbcBuilder *b, uint32_t method_handle, uint8_t kind) {
try {
    if (method_handle >= b->methods.size()) return;
    b->methods[method_handle]->SetFunctionKind(static_cast<FunctionKind>(kind));
} catch (...) {
    return;
}
}

void abc_builder_method_set_debug_info(AbcBuilder *b, uint32_t method_handle, uint32_t debug_handle) {
try {
    if (method_handle >= b->methods.size()) return;
    if (debug_handle >= b->debug_infos.size()) return;
    b->methods[method_handle]->SetDebugInfo(b->debug_infos[debug_handle]);
} catch (...) {
    return;
}
}

/* --- 3.4 Field initial values --- */

void abc_builder_field_set_value_i32(AbcBuilder *b, uint32_t field_handle, int32_t value) {
try {
    if (field_handle >= b->fields.size()) return;
    auto *val = b->container.CreateItem<ScalarValueItem>(static_cast<uint32_t>(value));
    b->fields[field_handle]->SetValue(val);
} catch (...) {
    return;
}
}

void abc_builder_field_set_value_i64(AbcBuilder *b, uint32_t field_handle, int64_t value) {
try {
    if (field_handle >= b->fields.size()) return;
    auto *val = b->container.CreateItem<ScalarValueItem>(static_cast<uint64_t>(value));
    b->fields[field_handle]->SetValue(val);
} catch (...) {
    return;
}
}

void abc_builder_field_set_value_f32(AbcBuilder *b, uint32_t field_handle, float value) {
try {
    if (field_handle >= b->fields.size()) return;
    auto *val = b->container.CreateItem<ScalarValueItem>(value);
    b->fields[field_handle]->SetValue(val);
} catch (...) {
    return;
}
}

void abc_builder_field_set_value_f64(AbcBuilder *b, uint32_t field_handle, double value) {
try {
    if (field_handle >= b->fields.size()) return;
    auto *val = b->container.CreateItem<ScalarValueItem>(value);
    b->fields[field_handle]->SetValue(val);
} catch (...) {
    return;
}
}

int32_t abc_builder_field_set_value_literalarray(AbcBuilder *b, uint32_t field_handle,
                                                 uint32_t lit_handle) {
try {
    if (field_handle >= b->fields.size()) return -1;
    if (lit_handle >= b->literal_arrays.size()) return -1;
    // ScalarValueItem Type::ID: FieldItem writes FieldTag::VALUE + the item's
    // layout offset inline (vendor file_items.cpp FieldItem::WriteValue), so
    // the reference relocates with the literal-array item automatically.
    auto *val = b->container.GetOrCreateIdValueItem(b->literal_arrays[lit_handle]);
    b->fields[field_handle]->SetValue(val);
    return 0;
} catch (...) {
    return -1;
}
}

int32_t abc_builder_field_set_value_string(AbcBuilder *b, uint32_t field_handle,
                                           uint32_t string_handle) {
try {
    if (field_handle >= b->fields.size()) return -1;
    if (string_handle >= b->strings.size()) return -1;
    // ScalarValueItem Type::ID over StringItem: FieldItem writes
    // FieldTag::VALUE + the string item's layout offset inline, matching
    // es2panda Emitter::GenJsonContentRecord (`jsonFileContent`).
    auto *val = b->container.GetOrCreateIdValueItem(b->strings[string_handle]);
    b->fields[field_handle]->SetValue(val);
    return 0;
} catch (...) {
    return -1;
}
}

/* --- 3.5 Try-Catch blocks --- */

uint32_t abc_builder_create_code(AbcBuilder *b, uint32_t num_vregs, uint32_t num_args,
                                  const uint8_t *instructions, uint32_t code_size) {
try {
    std::vector<uint8_t> insns;
    if (instructions && code_size > 0) {
        insns.assign(instructions, instructions + code_size);
    }
    auto *item = b->container.CreateItem<CodeItem>(
        static_cast<size_t>(num_vregs), static_cast<size_t>(num_args), std::move(insns));
    uint32_t idx = static_cast<uint32_t>(b->code_items.size());
    b->code_items.push_back(item);
    b->code_owners.push_back(nullptr);
    b->pending_try_blocks_by_code.emplace_back();
    return idx;
} catch (...) {
    return UINT32_MAX;
}
}

void abc_builder_code_add_try_block(AbcBuilder *b, uint32_t code_handle,
    uint32_t start_pc, uint32_t length,
    const struct AbcCatchBlockDef *catches, uint32_t num_catches) {
try {
    if (!b || code_handle >= b->code_items.size()) return;
    if (num_catches > 0 && !catches) return;
    // CatchBlock stores the owner MethodItem (region-index lookup); when the
    // method is not attached yet (try block added before method_set_code),
    // defer construction in the per-code bucket until the owner is known.
    if (b->code_owners[code_handle] == nullptr) {
        AbcBuilder::PendingTryBlock pending;
        pending.start_pc = start_pc;
        pending.length = length;
        pending.catches.reserve(num_catches);
        for (uint32_t i = 0; i < num_catches; i++) {
            pending.catches.push_back({catches[i].type_class_handle,
                                       catches[i].handler_pc, catches[i].code_size});
        }
        b->pending_try_blocks_by_code[code_handle].push_back(std::move(pending));
        return;
    }
    std::vector<CodeItem::CatchBlock> catch_blocks;
    catch_blocks.reserve(num_catches);
    for (uint32_t i = 0; i < num_catches; i++) {
        BaseClassItem *type_cls = nullptr;
        if (catches[i].type_class_handle != UINT32_MAX) {
            type_cls = b->ResolveClassHandle(catches[i].type_class_handle);
            // The catch type must sit in the owner method's region class
            // index table (upstream registers bytecode id dependencies the
            // same way); without this, CatchBlock::CalculateSize dereferences
            // a missing index at layout time.
            if (type_cls != nullptr) {
                b->code_owners[code_handle]->AddIndexDependency(type_cls);
            }
        }
        catch_blocks.emplace_back(b->code_owners[code_handle], type_cls,
                                   static_cast<size_t>(catches[i].handler_pc),
                                   static_cast<size_t>(catches[i].code_size));
    }
    CodeItem::TryBlock try_block(static_cast<size_t>(start_pc),
                                  static_cast<size_t>(length),
                                  std::move(catch_blocks));
    b->code_items[code_handle]->AddTryBlock(try_block);
} catch (...) {
    return;
}
}

void abc_builder_method_set_code(AbcBuilder *b, uint32_t method_handle, uint32_t code_handle) {
try {
    if (!b || method_handle >= b->methods.size()) return;
    if (code_handle >= b->code_items.size()) return;
    b->methods[method_handle]->SetCode(b->code_items[code_handle]);
    // Mirror upstream SetCodeAndDebugInfo (code->AddMethod(method)) and
    // record the owner for CatchBlock region-index lookups.
    b->code_items[code_handle]->AddMethod(b->methods[method_handle]);
    b->code_owners[code_handle] = b->methods[method_handle];
    // Flush try blocks staged in this code item's bucket in O(T_method).
    auto &bucket = b->pending_try_blocks_by_code[code_handle];
    for (auto &pending : bucket) {
        std::vector<CodeItem::CatchBlock> catch_blocks;
        catch_blocks.reserve(pending.catches.size());
        for (auto &cb : pending.catches) {
            BaseClassItem *type_cls = nullptr;
            if (cb.type_class_handle != UINT32_MAX) {
                type_cls = b->ResolveClassHandle(cb.type_class_handle);
                if (type_cls != nullptr) {
                    b->methods[method_handle]->AddIndexDependency(type_cls);
                }
            }
            catch_blocks.emplace_back(b->methods[method_handle], type_cls,
                                      static_cast<size_t>(cb.handler_pc),
                                      static_cast<size_t>(cb.code_size));
        }
        CodeItem::TryBlock try_block(static_cast<size_t>(pending.start_pc),
                                      static_cast<size_t>(pending.length),
                                      std::move(catch_blocks));
        b->code_items[code_handle]->AddTryBlock(try_block);
    }
    bucket.clear();
} catch (...) {
    return;
}
}

/* --- 3.6 Debug Info --- */

/* Line-number-program ops are staged and flushed after the first
 * ComputeLayout: operands such as EmitSetFile encode string item offsets,
 * which do not exist before layout. Flushing happens in finalize and in
 * every dedup entry point (dedup must hash fully-built programs). */

/* Flush staged literal items to their LiteralArrayItems. AddItems replaces
 * (assign), so re-flushing is idempotent, and the staging is intentionally
 * retained (see the field comment): items staged after a first finalize keep
 * accumulating correctly.
 *
 * This MUST run before any layout pass whose offsets get baked into other
 * items (F-new-1): the LNP flush below bakes StringItem offsets into debug
 * constant pools, and applying the staged items grows the LiteralArrayItems,
 * shifting every item laid out after them in the container's
 * creation-ordered list. Previously the bake happened against a layout
 * computed while the arrays were still empty, so string items created after
 * a literal array (P3-era: ALL strings when arrays were created before
 * classes) kept stale offsets — observed as SET_FILE decoding "main.js" as
 * "n_0". */
static void abc_builder_flush_literal_staging(AbcBuilder *b) {
    for (size_t i = 0; i < b->literal_items_staging.size(); i++) {
        if (!b->literal_items_staging[i].empty()) {
            b->literal_arrays[i]->AddItems(b->literal_items_staging[i]);
        }
    }
}

static void abc_builder_flush_lnp_staging(AbcBuilder *b) {
    if (b->lnp_staging.empty()) {
        return;
    }
    abc_builder_flush_literal_staging(b);
    b->container.ComputeLayout();
    for (const auto &op : b->lnp_staging) {
        if (op.lnp >= b->lnps.size()) continue;
        auto *lnp = b->lnps[op.lnp];
        switch (op.op) {
            case ABC_LNP_OP_END:
                lnp->EmitEnd();
                break;
            case ABC_LNP_OP_ADVANCE_PC:
                if (op.debug >= b->debug_infos.size()) continue;
                lnp->EmitAdvancePc(b->debug_infos[op.debug]->GetConstantPool(), op.a);
                break;
            case ABC_LNP_OP_ADVANCE_LINE:
                if (op.debug >= b->debug_infos.size()) continue;
                lnp->EmitAdvanceLine(b->debug_infos[op.debug]->GetConstantPool(), op.b);
                break;
            case ABC_LNP_OP_SPECIAL: {
                if (op.debug >= b->debug_infos.size()) continue;
                if (!lnp->EmitSpecialOpcode(op.a, op.b)) {
                    auto *cp = b->debug_infos[op.debug]->GetConstantPool();
                    if (op.a != 0) {
                        lnp->EmitAdvancePc(cp, op.a);
                    }
                    if (op.b != 0) {
                        lnp->EmitAdvanceLine(cp, op.b);
                    }
                    lnp->EmitSpecialOpcode(0, 0);
                }
                break;
            }
            case ABC_LNP_OP_COLUMN:
                if (op.debug >= b->debug_infos.size()) continue;
                lnp->EmitColumn(b->debug_infos[op.debug]->GetConstantPool(), op.a, op.c);
                break;
            case ABC_LNP_OP_START_LOCAL: {
                if (op.debug >= b->debug_infos.size()) continue;
                StringItem *name = (op.a < b->strings.size()) ? b->strings[op.a] : nullptr;
                StringItem *type = (op.c < b->strings.size()) ? b->strings[op.c] : nullptr;
                if (!name || !type) continue;
                lnp->EmitStartLocal(b->debug_infos[op.debug]->GetConstantPool(), op.b, name, type);
                break;
            }
            case ABC_LNP_OP_START_LOCAL_EXTENDED: {
                if (op.debug >= b->debug_infos.size()) continue;
                StringItem *name = (op.a < b->strings.size()) ? b->strings[op.a] : nullptr;
                StringItem *type = (op.c < b->strings.size()) ? b->strings[op.c] : nullptr;
                StringItem *sig = (op.d < b->strings.size()) ? b->strings[op.d] : nullptr;
                if (!name || !type) continue;
                lnp->EmitStartLocalExtended(b->debug_infos[op.debug]->GetConstantPool(), op.b,
                                            name, type, sig);
                break;
            }
            case ABC_LNP_OP_END_LOCAL:
                lnp->EmitEndLocal(op.b);
                break;
            case ABC_LNP_OP_SET_FILE: {
                if (op.debug >= b->debug_infos.size()) continue;
                StringItem *file = (op.a < b->strings.size()) ? b->strings[op.a] : nullptr;
                lnp->EmitSetFile(b->debug_infos[op.debug]->GetConstantPool(), file);
                break;
            }
            case ABC_LNP_OP_SET_SOURCE_CODE: {
                if (op.debug >= b->debug_infos.size()) continue;
                StringItem *code = (op.a < b->strings.size()) ? b->strings[op.a] : nullptr;
                lnp->EmitSetSourceCode(b->debug_infos[op.debug]->GetConstantPool(), code);
                break;
            }
            default:
                continue;
        }
    }
    b->lnp_staging.clear();
    b->container.InvalidateComputeLayout();
}

uint32_t abc_builder_create_lnp(AbcBuilder *b) {
try {
    auto *item = b->container.CreateLineNumberProgramItem();
    uint32_t idx = static_cast<uint32_t>(b->lnps.size());
    b->lnps.push_back(item);
    return idx;
} catch (...) {
    return UINT32_MAX;
}
}

void abc_builder_lnp_emit_end(AbcBuilder *b, uint32_t lnp_handle) {
try {
    if (lnp_handle >= b->lnps.size()) return;
    b->lnp_staging.push_back({ABC_LNP_OP_END, lnp_handle, 0, 0, 0, 0, 0});
} catch (...) {
    return;
}
}

void abc_builder_lnp_emit_advance_pc(AbcBuilder *b, uint32_t lnp_handle,
                                      uint32_t debug_handle, uint32_t value) {
try {
    if (lnp_handle >= b->lnps.size()) return;
    if (debug_handle >= b->debug_infos.size()) return;
    b->lnp_staging.push_back({ABC_LNP_OP_ADVANCE_PC, lnp_handle, debug_handle, value, 0, 0, 0});
} catch (...) {
    return;
}
}

void abc_builder_lnp_emit_advance_line(AbcBuilder *b, uint32_t lnp_handle,
                                        uint32_t debug_handle, int32_t value) {
try {
    if (lnp_handle >= b->lnps.size()) return;
    if (debug_handle >= b->debug_infos.size()) return;
    b->lnp_staging.push_back({ABC_LNP_OP_ADVANCE_LINE, lnp_handle, debug_handle, 0, value, 0, 0});
} catch (...) {
    return;
}
}

void abc_builder_lnp_emit_special_opcode(AbcBuilder *b, uint32_t lnp_handle,
                                          uint32_t debug_handle,
                                          uint32_t pc_inc, int32_t line_inc) {
try {
    if (lnp_handle >= b->lnps.size()) return;
    if (debug_handle >= b->debug_infos.size()) return;
    b->lnp_staging.push_back({ABC_LNP_OP_SPECIAL, lnp_handle, debug_handle, pc_inc, line_inc, 0, 0});
} catch (...) {
    return;
}
}

void abc_builder_lnp_emit_column(AbcBuilder *b, uint32_t lnp_handle,
                                  uint32_t debug_handle, uint32_t pc_inc, uint32_t column) {
try {
    if (lnp_handle >= b->lnps.size()) return;
    if (debug_handle >= b->debug_infos.size()) return;
    b->lnp_staging.push_back({ABC_LNP_OP_COLUMN, lnp_handle, debug_handle, pc_inc, 0, column, 0});
} catch (...) {
    return;
}
}

void abc_builder_lnp_emit_start_local(AbcBuilder *b, uint32_t lnp_handle,
    uint32_t debug_handle, int32_t reg, uint32_t name_handle, uint32_t type_handle) {
try {
    if (!b || lnp_handle >= b->lnps.size()) return;
    if (debug_handle >= b->debug_infos.size()) return;
    if (name_handle >= b->strings.size() || type_handle >= b->strings.size()) return;
    b->lnp_staging.push_back(
        {ABC_LNP_OP_START_LOCAL, lnp_handle, debug_handle, name_handle, reg, type_handle, 0});
} catch (...) {
    return;
}
}

void abc_builder_lnp_emit_start_local_extended(AbcBuilder *b, uint32_t lnp_handle,
    uint32_t debug_handle, int32_t reg,
    uint32_t name_handle, uint32_t type_handle, uint32_t type_sig_handle) {
try {
    if (!b || lnp_handle >= b->lnps.size()) return;
    if (debug_handle >= b->debug_infos.size()) return;
    if (name_handle >= b->strings.size() || type_handle >= b->strings.size()) return;
    b->lnp_staging.push_back({ABC_LNP_OP_START_LOCAL_EXTENDED, lnp_handle, debug_handle,
                              name_handle, reg, type_handle, type_sig_handle});
} catch (...) {
    return;
}
}

void abc_builder_lnp_emit_end_local(AbcBuilder *b, uint32_t lnp_handle, int32_t reg) {
try {
    if (lnp_handle >= b->lnps.size()) return;
    b->lnp_staging.push_back({ABC_LNP_OP_END_LOCAL, lnp_handle, 0, 0, reg, 0, 0});
} catch (...) {
    return;
}
}

void abc_builder_lnp_emit_set_file(AbcBuilder *b, uint32_t lnp_handle,
                                    uint32_t debug_handle, uint32_t source_file_handle) {
try {
    if (lnp_handle >= b->lnps.size()) return;
    if (debug_handle >= b->debug_infos.size()) return;
    if (source_file_handle >= b->strings.size()) return;
    b->lnp_staging.push_back(
        {ABC_LNP_OP_SET_FILE, lnp_handle, debug_handle, source_file_handle, 0, 0, 0});
} catch (...) {
    return;
}
}

void abc_builder_lnp_emit_set_source_code(AbcBuilder *b, uint32_t lnp_handle,
                                           uint32_t debug_handle, uint32_t source_code_handle) {
try {
    if (lnp_handle >= b->lnps.size()) return;
    if (debug_handle >= b->debug_infos.size()) return;
    if (source_code_handle >= b->strings.size()) return;
    b->lnp_staging.push_back(
        {ABC_LNP_OP_SET_SOURCE_CODE, lnp_handle, debug_handle, source_code_handle, 0, 0, 0});
} catch (...) {
    return;
}
}

uint32_t abc_builder_create_debug_info(AbcBuilder *b, uint32_t lnp_handle, uint32_t line_number) {
try {
    if (lnp_handle >= b->lnps.size()) return UINT32_MAX;
    auto *item = b->container.CreateItem<DebugInfoItem>(b->lnps[lnp_handle]);
    item->SetLineNumber(static_cast<size_t>(line_number));
    uint32_t idx = static_cast<uint32_t>(b->debug_infos.size());
    b->debug_infos.push_back(item);
    return idx;
} catch (...) {
    return UINT32_MAX;
}
}

void abc_builder_debug_add_param(AbcBuilder *b, uint32_t debug_handle, uint32_t name_string_handle) {
try {
    if (debug_handle >= b->debug_infos.size()) return;
    if (name_string_handle >= b->strings.size()) return;
    b->debug_infos[debug_handle]->AddParameter(b->strings[name_string_handle]);
} catch (...) {
    return;
}
}

/* --- 3.7 Annotations --- */

uint32_t abc_builder_create_annotation(AbcBuilder *b, uint32_t class_handle,
    const struct AbcAnnotationElemDef *elements, uint32_t num_elements) {
try {
    auto *cls = b->ResolveClassHandle(class_handle);
    if (!cls) return UINT32_MAX;

    std::vector<AnnotationItem::Elem> elems;
    std::vector<AnnotationItem::Tag> tags;
    for (uint32_t i = 0; i < num_elements; i++) {
        StringItem *name = nullptr;
        if (elements[i].name_string_handle < b->strings.size()) {
            name = b->strings[elements[i].name_string_handle];
        }
        auto *val = b->container.CreateItem<ScalarValueItem>(elements[i].value);
        elems.emplace_back(name, val);
        tags.emplace_back(elements[i].tag);
    }

    auto *ann = b->container.CreateItem<AnnotationItem>(cls, std::move(elems), std::move(tags));
    uint32_t idx = static_cast<uint32_t>(b->annotations.size());
    b->annotations.push_back(ann);
    return idx;
} catch (...) {
    return UINT32_MAX;
}
}

// Resolve an entity handle to a BaseItem* based on the annotation tag
// character. Scalar chars: C=String, D=Record, E=Method, F=Enum,
// G=Annotation, J=MethodHandle, #=LiteralArray. Array chars:
// V=String, W=Record, X=Method, Y=Enum, Z=Annotation, @=MethodHandle
// (audit finding #B1: entity array elements must resolve to item offsets,
// never fall back to raw handle indices).
static BaseItem *resolve_entity_by_tag(AbcBuilder *b, char tag, uint32_t handle) {
    switch (tag) {
        case 'C':  // String (scalar)
        case 'V':  // String (array element)
            if (handle < b->strings.size()) return b->strings[handle];
            break;
        case 'D':  // Record (scalar)
        case 'W':  // Record (array element)
            return b->ResolveClassHandle(handle);
        case 'E':  // Method (scalar)
        case 'X':  // Method (array element)
            if (handle & 0x80000000u) {
                uint32_t idx = handle & 0x7FFFFFFFu;
                if (idx < b->foreign_methods.size()) return b->foreign_methods[idx];
            } else if (handle < b->methods.size()) {
                return b->methods[handle];
            }
            break;
        case 'F':  // Enum (scalar)
        case 'Y':  // Enum (array element)
            if (handle & 0x80000000u) {
                uint32_t idx = handle & 0x7FFFFFFFu;
                if (idx < b->foreign_fields.size()) return b->foreign_fields[idx];
            } else if (handle < b->fields.size()) {
                return b->fields[handle];
            }
            break;
        case 'G':  // Annotation (scalar)
        case 'Z':  // Annotation (array element)
            if (handle < b->annotations.size()) return b->annotations[handle];
            break;
        case 'J':  // MethodHandle (scalar)
        case '@':  // MethodHandle (array element)
            if (handle < b->method_handle_items.size()) return b->method_handle_items[handle];
            break;
        case '#':  // LiteralArray
            if (handle < b->literal_arrays.size()) return b->literal_arrays[handle];
            break;
        default: break;
    }
    return nullptr;
}

// Map annotation array tag to panda Type::TypeId for ArrayValueItem component type.
static Type::TypeId component_type_from_tag(char tag) {
    switch (tag) {
        case 'K': return Type::TypeId::U1;   // ArrayU1
        case 'L': return Type::TypeId::I8;   // ArrayI8
        case 'M': return Type::TypeId::U8;   // ArrayU8
        case 'N': return Type::TypeId::I16;  // ArrayI16
        case 'O': return Type::TypeId::U16;  // ArrayU16
        case 'P': return Type::TypeId::I32;  // ArrayI32
        case 'Q': return Type::TypeId::U32;  // ArrayU32
        case 'R': return Type::TypeId::I64;  // ArrayI64
        case 'S': return Type::TypeId::U64;  // ArrayU64
        case 'T': return Type::TypeId::F32;  // ArrayF32
        case 'U': return Type::TypeId::F64;  // ArrayF64
        default:  return Type::TypeId::U32;  // Fallback
    }
}

uint32_t abc_builder_create_annotation_ex(AbcBuilder *b, uint32_t class_handle,
    const struct AbcAnnotationElemDefEx *elements, uint32_t num_elements) {
try {
    auto *cls = b->ResolveClassHandle(class_handle);
    if (!cls) return UINT32_MAX;

    std::vector<AnnotationItem::Elem> elems;
    std::vector<AnnotationItem::Tag> tags;
    for (uint32_t i = 0; i < num_elements; i++) {
        StringItem *name = nullptr;
        if (elements[i].name_string_handle < b->strings.size()) {
            name = b->strings[elements[i].name_string_handle];
        }
        if (elements[i].is_array == 1) {
            // Scalar array: construct ScalarValueItem matching ArrayValueItem::Write's
            // std::variant expectation (uint32_t for K..Q, float for T, uint64_t for R/S,
            // double for U).
            std::vector<ScalarValueItem> items;
            items.reserve(elements[i].array_count);
            char t = elements[i].tag;
            for (uint32_t j = 0; j < elements[i].array_count; j++) {
                uint64_t raw = elements[i].array_values[j];
                if (t == 'R' || t == 'S') {
                    items.emplace_back(raw);
                } else if (t == 'U') {
                    double dv;
                    std::memcpy(&dv, &raw, sizeof(double));
                    items.emplace_back(dv);
                } else if (t == 'T') {
                    uint32_t r32 = static_cast<uint32_t>(raw);
                    float fv;
                    std::memcpy(&fv, &r32, sizeof(float));
                    items.emplace_back(fv);
                } else {
                    items.emplace_back(static_cast<uint32_t>(raw));
                }
            }
            auto comp_type = component_type_from_tag(elements[i].tag);
            auto *arr_val = b->container.CreateItem<ArrayValueItem>(
                Type(comp_type), std::move(items));
            elems.emplace_back(name, arr_val);
        } else if (elements[i].is_array == 2) {
            // 64-bit scalar: use tag to pick the right ScalarValueItem constructor.
            char t = elements[i].tag;
            if (t == 'B') {
                // F64: reinterpret bits as double.
                double dv;
                std::memcpy(&dv, &elements[i].scalar_value_64, sizeof(double));
                auto *val = b->container.CreateItem<ScalarValueItem>(dv);
                elems.emplace_back(name, val);
            } else {
                // I64 / U64: store as uint64_t.
                auto *val = b->container.CreateItem<ScalarValueItem>(elements[i].scalar_value_64);
                elems.emplace_back(name, val);
            }
        } else if (elements[i].is_array == 3) {
            // Entity reference: scalar_value is a handle index, resolve by tag.
            BaseItem *entity = resolve_entity_by_tag(b, elements[i].tag, elements[i].scalar_value);
            if (entity) {
                auto *val = b->container.CreateItem<ScalarValueItem>(entity);
                elems.emplace_back(name, val);
            } else {
                // Fallback: raw scalar
                auto *val = b->container.CreateItem<ScalarValueItem>(elements[i].scalar_value);
                elems.emplace_back(name, val);
            }
        } else if (elements[i].is_array == 4) {
            // Array of entity references
            std::vector<ScalarValueItem> items;
            items.reserve(elements[i].array_count);
            for (uint32_t j = 0; j < elements[i].array_count; j++) {
                uint32_t raw_h = static_cast<uint32_t>(elements[i].array_values[j]);
                BaseItem *entity = resolve_entity_by_tag(b, elements[i].tag, raw_h);
                if (entity) {
                    items.emplace_back(entity);
                } else {
                    items.emplace_back(raw_h);
                }
            }
            auto comp_type = component_type_from_tag(elements[i].tag);
            auto *arr_val = b->container.CreateItem<ArrayValueItem>(
                Type(comp_type), std::move(items));
            elems.emplace_back(name, arr_val);
        } else {
            auto *val = b->container.CreateItem<ScalarValueItem>(elements[i].scalar_value);
            elems.emplace_back(name, val);
        }
        tags.emplace_back(elements[i].tag);
    }

    auto *ann = b->container.CreateItem<AnnotationItem>(cls, std::move(elems), std::move(tags));
    uint32_t idx = static_cast<uint32_t>(b->annotations.size());
    b->annotations.push_back(ann);
    return idx;
} catch (...) {
    return UINT32_MAX;
}
}

void abc_builder_class_add_annotation(AbcBuilder *b, uint32_t class_handle, uint32_t ann_handle) {
try {
    if (class_handle >= b->classes.size()) return;
    if (ann_handle >= b->annotations.size()) return;
    b->classes[class_handle]->AddAnnotation(b->annotations[ann_handle]);
} catch (...) {
    return;
}
}

void abc_builder_class_add_runtime_annotation(AbcBuilder *b, uint32_t class_handle, uint32_t ann_handle) {
try {
    if (class_handle >= b->classes.size()) return;
    if (ann_handle >= b->annotations.size()) return;
    b->classes[class_handle]->AddAnnotation(b->annotations[ann_handle]);
} catch (...) {
    return;
}
}

void abc_builder_class_add_type_annotation(AbcBuilder *b, uint32_t class_handle, uint32_t ann_handle) {
try {
    if (class_handle >= b->classes.size()) return;
    if (ann_handle >= b->annotations.size()) return;
    b->classes[class_handle]->AddAnnotation(b->annotations[ann_handle]);
} catch (...) {
    return;
}
}

void abc_builder_class_add_runtime_type_annotation(AbcBuilder *b, uint32_t class_handle, uint32_t ann_handle) {
try {
    if (class_handle >= b->classes.size()) return;
    if (ann_handle >= b->annotations.size()) return;
    b->classes[class_handle]->AddAnnotation(b->annotations[ann_handle]);
} catch (...) {
    return;
}
}

void abc_builder_method_add_annotation(AbcBuilder *b, uint32_t method_handle, uint32_t ann_handle) {
try {
    if (method_handle >= b->methods.size()) return;
    if (ann_handle >= b->annotations.size()) return;
    b->methods[method_handle]->AddAnnotation(b->annotations[ann_handle]);
} catch (...) {
    return;
}
}

void abc_builder_method_add_runtime_annotation(AbcBuilder *b, uint32_t method_handle, uint32_t ann_handle) {
try {
    if (method_handle >= b->methods.size()) return;
    if (ann_handle >= b->annotations.size()) return;
    b->methods[method_handle]->AddAnnotation(b->annotations[ann_handle]);
} catch (...) {
    return;
}
}

void abc_builder_method_add_type_annotation(AbcBuilder *b, uint32_t method_handle, uint32_t ann_handle) {
try {
    if (method_handle >= b->methods.size()) return;
    if (ann_handle >= b->annotations.size()) return;
    b->methods[method_handle]->AddAnnotation(b->annotations[ann_handle]);
} catch (...) {
    return;
}
}

void abc_builder_method_add_runtime_type_annotation(AbcBuilder *b, uint32_t method_handle, uint32_t ann_handle) {
try {
    if (method_handle >= b->methods.size()) return;
    if (ann_handle >= b->annotations.size()) return;
    b->methods[method_handle]->AddAnnotation(b->annotations[ann_handle]);
} catch (...) {
    return;
}
}

/* --- Method parameter annotations --- */

uint32_t abc_builder_method_add_param(AbcBuilder *b, uint32_t method_handle, uint8_t type_id) {
try {
    if (!b || method_handle >= b->methods.size()) return UINT32_MAX;
    auto *type_item = b->container.GetOrCreatePrimitiveTypeItem(
        static_cast<Type::TypeId>(type_id));
    auto &params = b->methods[method_handle]->GetParams();
    uint32_t idx = static_cast<uint32_t>(params.size());
    params.emplace_back(type_item);
    b->method_compile_param_anns[method_handle].emplace_back();
    b->method_runtime_param_anns[method_handle].emplace_back();
    return idx;
} catch (...) {
    return UINT32_MAX;
}
}

uint32_t abc_builder_method_add_param_ex(AbcBuilder *b, uint32_t method_handle,
    uint8_t type_id, uint32_t class_handle) {
try {
    if (!b || method_handle >= b->methods.size()) return UINT32_MAX;
    auto *type_item = resolve_type(b, type_id, class_handle);
    if (!type_item) return UINT32_MAX;
    auto &params = b->methods[method_handle]->GetParams();
    uint32_t idx = static_cast<uint32_t>(params.size());
    params.emplace_back(type_item);
    b->method_compile_param_anns[method_handle].emplace_back();
    b->method_runtime_param_anns[method_handle].emplace_back();
    return idx;
} catch (...) {
    return UINT32_MAX;
}
}

void abc_builder_method_param_add_annotation(AbcBuilder *b, uint32_t method_handle,
    uint32_t param_idx, uint32_t ann_handle) {
try {
    if (!b || method_handle >= b->methods.size()) return;
    if (ann_handle >= b->annotations.size()) return;
    auto &bucket = b->method_compile_param_anns[method_handle];
    if (param_idx >= bucket.size()) return;
    bucket[param_idx].push_back(b->annotations[ann_handle]);
} catch (...) {
    return;
}
}

void abc_builder_method_param_add_runtime_annotation(AbcBuilder *b, uint32_t method_handle,
    uint32_t param_idx, uint32_t ann_handle) {
try {
    if (!b || method_handle >= b->methods.size()) return;
    if (ann_handle >= b->annotations.size()) return;
    auto &bucket = b->method_runtime_param_anns[method_handle];
    if (param_idx >= bucket.size()) return;
    bucket[param_idx].push_back(b->annotations[ann_handle]);
} catch (...) {
    return;
}
}

void abc_builder_method_param_add_type_annotation(AbcBuilder *b, uint32_t method_handle,
    uint32_t param_idx, uint32_t ann_handle) {
try {
    if (!b || method_handle >= b->methods.size()) return;
    if (ann_handle >= b->annotations.size()) return;
    auto &bucket = b->method_compile_param_anns[method_handle];
    if (param_idx >= bucket.size()) return;
    bucket[param_idx].push_back(b->annotations[ann_handle]);
} catch (...) {
    return;
}
}

void abc_builder_method_param_add_runtime_type_annotation(AbcBuilder *b, uint32_t method_handle,
    uint32_t param_idx, uint32_t ann_handle) {
try {
    if (!b || method_handle >= b->methods.size()) return;
    if (ann_handle >= b->annotations.size()) return;
    auto &bucket = b->method_runtime_param_anns[method_handle];
    if (param_idx >= bucket.size()) return;
    bucket[param_idx].push_back(b->annotations[ann_handle]);
} catch (...) {
    return;
}
}

int abc_builder_method_seal_param_annotations(AbcBuilder *b, uint32_t method_handle, int is_runtime) {
try {
    if (!b || method_handle >= b->methods.size()) return 0;
    auto *method = b->methods[method_handle];
    auto &params = method->GetParams();
    const auto &staged = (is_runtime != 0)
                             ? b->method_runtime_param_anns[method_handle]
                             : b->method_compile_param_anns[method_handle];
    // Vendored MethodParamItem keeps a single annotations_ vector; rebuild each
    // MethodParamItem with ONLY the requested bucket's annotations before
    // constructing ParamAnnotationsItem (which snapshots GetAnnotations() by
    // value), then clear params' temporary vectors so compile-time and runtime
    // buckets remain strictly isolated regardless of seal order.
    for (size_t i = 0; i < params.size(); ++i) {
        panda::panda_file::MethodParamItem clean_param(params[i].GetType());
        if (i < staged.size()) {
            for (auto *ann : staged[i]) {
                clean_param.AddAnnotation(ann);
            }
        }
        params[i] = std::move(clean_param);
    }
    b->container.CreateItem<ParamAnnotationsItem>(method, is_runtime != 0);
    for (size_t i = 0; i < params.size(); ++i) {
        params[i] = panda::panda_file::MethodParamItem(params[i].GetType());
    }
    return 1;
} catch (...) {
    return 0;
}
}

void abc_builder_field_add_annotation(AbcBuilder *b, uint32_t field_handle, uint32_t ann_handle) {
try {
    if (field_handle >= b->fields.size()) return;
    if (ann_handle >= b->annotations.size()) return;
    b->fields[field_handle]->AddAnnotation(b->annotations[ann_handle]);
} catch (...) {
    return;
}
}

void abc_builder_field_add_runtime_annotation(AbcBuilder *b, uint32_t field_handle, uint32_t ann_handle) {
try {
    if (field_handle >= b->fields.size()) return;
    if (ann_handle >= b->annotations.size()) return;
    b->fields[field_handle]->AddAnnotation(b->annotations[ann_handle]);
} catch (...) {
    return;
}
}

void abc_builder_field_add_type_annotation(AbcBuilder *b, uint32_t field_handle, uint32_t ann_handle) {
try {
    if (field_handle >= b->fields.size()) return;
    if (ann_handle >= b->annotations.size()) return;
    b->fields[field_handle]->AddAnnotation(b->annotations[ann_handle]);
} catch (...) {
    return;
}
}

void abc_builder_field_add_runtime_type_annotation(AbcBuilder *b, uint32_t field_handle, uint32_t ann_handle) {
try {
    if (field_handle >= b->fields.size()) return;
    if (ann_handle >= b->annotations.size()) return;
    b->fields[field_handle]->AddAnnotation(b->annotations[ann_handle]);
} catch (...) {
    return;
}
}

/* --- 3.8 Foreign items --- */

uint32_t abc_builder_add_foreign_field(AbcBuilder *b, uint32_t class_handle,
                                        const char *name, uint8_t type_id) {
try {
    auto *cls = b->ResolveClassHandle(class_handle);
    if (!cls) return UINT32_MAX;
    auto *name_item = b->container.GetOrCreateStringItem(name);
    auto *type_item = b->container.GetOrCreatePrimitiveTypeItem(
        static_cast<Type::TypeId>(type_id));
    auto *item = b->container.CreateItem<ForeignFieldItem>(cls, name_item, type_item);
    uint32_t idx = static_cast<uint32_t>(b->foreign_fields.size());
    b->foreign_fields.push_back(item);
    // Tagged handle (high bit = foreign), matching the class-handle convention.
    return idx | 0x80000000u;
} catch (...) {
    return UINT32_MAX;
}
}

uint32_t abc_builder_add_foreign_method(AbcBuilder *b, uint32_t class_handle,
                                         const char *name, uint32_t proto_handle, uint32_t access_flags) {
try {
    auto *cls = b->ResolveClassHandle(class_handle);
    if (!cls) return UINT32_MAX;
    if (proto_handle >= b->protos.size()) return UINT32_MAX;
    auto *name_item = b->container.GetOrCreateStringItem(name);
    auto *item = b->container.CreateItem<ForeignMethodItem>(
        cls, name_item, b->protos[proto_handle], access_flags);
    uint32_t idx = static_cast<uint32_t>(b->foreign_methods.size());
    b->foreign_methods.push_back(item);
    // Tagged handle (high bit = foreign), matching the class-handle convention.
    return idx | 0x80000000u;
} catch (...) {
    return UINT32_MAX;
}
}

/* --- 3.8b MethodHandle items --- */

uint32_t abc_builder_create_method_handle(AbcBuilder *b, uint8_t type, uint32_t entity_handle) {
try {
    BaseItem *entity = nullptr;
    auto mh_type = static_cast<MethodHandleType>(type);
    if (type <= 3) {
        // field op (PutStatic, GetStatic, PutInstance, GetInstance)
        if (entity_handle & 0x80000000u) {
            uint32_t idx = entity_handle & 0x7FFFFFFFu;
            if (idx < b->foreign_fields.size()) entity = b->foreign_fields[idx];
        } else if (entity_handle < b->fields.size()) {
            entity = b->fields[entity_handle];
        }
    } else {
        // method op (InvokeStatic..InvokeInterface)
        if (entity_handle & 0x80000000u) {
            uint32_t idx = entity_handle & 0x7FFFFFFFu;
            if (idx < b->foreign_methods.size()) entity = b->foreign_methods[idx];
        } else if (entity_handle < b->methods.size()) {
            entity = b->methods[entity_handle];
        }
    }
    if (!entity) return UINT32_MAX;
    auto *item = b->container.CreateItem<MethodHandleItem>(mh_type, entity);
    uint32_t idx = static_cast<uint32_t>(b->method_handle_items.size());
    b->method_handle_items.push_back(item);
    return idx;
} catch (...) {
    return UINT32_MAX;
}
}

/* --- 3.9 Deduplication --- */

// Deduplication hashes items through IndexedItem::GetIndex, which requires
// the per-item index ranges populated by ComputeLayout. DeduplicateItems
// therefore runs with computeLayout=true (ComputeLayout -> dedup ->
// InvalidateComputeLayout); the finalize step recomputes the layout.

void abc_builder_deduplicate(AbcBuilder *b) {
try {
    BuilderVersionScope version_scope(b);
    abc_builder_flush_lnp_staging(b);
    b->container.DeduplicateItems(true);
} catch (...) {
    return;
}
}

void abc_builder_deduplicate_code_and_debug_info(AbcBuilder *b) {
try {
    BuilderVersionScope version_scope(b);
    abc_builder_flush_lnp_staging(b);
    b->container.ComputeLayout();
    b->container.DeduplicateCodeAndDebugInfo();
    b->container.InvalidateComputeLayout();
} catch (...) {
    return;
}
}

void abc_builder_deduplicate_annotations(AbcBuilder *b) {
try {
    BuilderVersionScope version_scope(b);
    abc_builder_flush_lnp_staging(b);
    b->container.ComputeLayout();
    b->container.DeduplicateAnnotations();
    b->container.InvalidateComputeLayout();
} catch (...) {
    return;
}
}

int abc_builder_relocate_code_id(AbcBuilder *b, uint32_t method_handle,
    uint32_t byte_offset, uint32_t operand, enum AbcCodeEntityKind kind, uint32_t target_handle) {
    try {
        if (method_handle >= b->methods.size()) return 0;
        auto *owner = b->methods[method_handle];
        auto *code = owner->GetCode();
        if (!code || byte_offset >= code->GetCodeSize()) return 0;
        panda::panda_file::IndexedItem *target = nullptr;
        // Foreign method/field handles follow the existing builder tagging.
        bool foreign = (target_handle & 0x80000000u) != 0;
        auto index = target_handle & 0x7fffffffu;
        switch (kind) {
            case ABC_CODE_STRING:
                if (target_handle < b->strings.size()) target = b->strings[target_handle];
                break;
            case ABC_CODE_METHOD:
                if (foreign) {
                    if (index < b->foreign_methods.size()) target = b->foreign_methods[index];
                } else if (index < b->methods.size()) target = b->methods[index];
                break;
            case ABC_CODE_LITERAL_ARRAY:
                if (target_handle < b->literal_arrays.size()) target = b->literal_arrays[target_handle];
                break;
            case ABC_CODE_CLASS:
                target = b->ResolveClassHandle(target_handle);
                break;
            case ABC_CODE_FIELD:
                if (foreign) {
                    if (index < b->foreign_fields.size()) target = b->foreign_fields[index];
                } else if (index < b->fields.size()) target = b->fields[index];
                break;
            default: return 0;
        }
        if (!target) return 0;
        owner->AddIndexDependency(target);
        b->code_id_relocations.push_back({owner, byte_offset, operand, target});
        b->container.InvalidateComputeLayout();
        return 1;
    } catch (...) { return 0; }
}

const uint8_t *abc_builder_finalize_with_code_ids(AbcBuilder *b, uint32_t *out_len,
    AbcCodeIdUpdater updater) {
    try {
        BuilderVersionScope version_scope(b);
        // Flush staged line-number-program ops (their operands encode item
        // offsets; the flush applies the literal staging first — F-new-1 —
        // then runs its own layout pass).
        abc_builder_flush_lnp_staging(b);
        // Flush staged literal items (no-op if the LNP flush already did).
        abc_builder_flush_literal_staging(b);
        b->container.ComputeLayout();
        for (const auto &reloc : b->code_id_relocations) {
            if (!updater || !reloc.target->HasIndex(reloc.owner)) return nullptr;
            auto *code = reloc.owner->GetCode();
            if (!code) return nullptr;
            auto *instructions = code->GetInstructions();
            if (!updater(instructions->data(), instructions->size(), reloc.byte_offset,
                         reloc.operand, reloc.target->GetIndex(reloc.owner))) return nullptr;
        }
        MemoryWriter writer;
        if (!b->container.Write(&writer)) {
            return nullptr;
        }
        b->output = writer.GetData();
        // Deterministic header.literalarray_idx (`N20` / `R1-7`): upstream
        // ItemContainer::Write iterates `std::unordered_map literalarray_map_`
        // when `ContainsLiteralArrayInHeader` holds (`<= 12.0.6.0`). Rewrite
        // the header's `literalarray_idx` table in unique handle-creation order
        // BEFORE computing the Adler-32 checksum.
        if (b->output.size() >= sizeof(File::Header)) {
            File::Header hdr{};
            std::memcpy(&hdr, b->output.data(), sizeof(hdr));
            if (hdr.num_literalarrays != panda::panda_file::INVALID_INDEX &&
                hdr.num_literalarrays > 0) {
                uint64_t idx_bytes = static_cast<uint64_t>(hdr.num_literalarrays) * sizeof(uint32_t);
                if (static_cast<uint64_t>(hdr.literalarray_idx_off) + idx_bytes <= b->output.size()) {
                    auto *la_map = b->container.GetLiteralArrayItemMap();
                    std::vector<uint32_t> ordered_offsets;
                    ordered_offsets.reserve(hdr.num_literalarrays);
                    std::set<std::string> seen_keys;
                    for (const auto &key : b->literal_array_ids) {
                        if (!seen_keys.insert(key).second) continue;
                        auto it = la_map->find(key);
                        if (it != la_map->end() && it->second != nullptr) {
                            ordered_offsets.push_back(it->second->GetOffset());
                        }
                    }
                    if (ordered_offsets.size() == hdr.num_literalarrays) {
                        std::memcpy(b->output.data() + hdr.literalarray_idx_off,
                                    ordered_offsets.data(),
                                    ordered_offsets.size() * sizeof(uint32_t));
                    }
                }
            }
        }
        *out_len = static_cast<uint32_t>(b->output.size());
        // MemoryWriter performs no checksum counting (upstream FileWriter
        // does); backfill adler32 over [version..end] — audit finding #A8.
        if (b->output.size() > File::MAGIC_SIZE + sizeof(uint32_t)) {
            uint32_t checksum = adler32(1, b->output.data() + File::MAGIC_SIZE + sizeof(uint32_t),
                                        static_cast<uint32_t>(b->output.size()) -
                                            (File::MAGIC_SIZE + sizeof(uint32_t)));
            std::memcpy(b->output.data() + File::MAGIC_SIZE, &checksum, sizeof(checksum));
        }
        return b->output.data();
    } catch (...) {
        return nullptr;
    }
}

const uint8_t *abc_builder_finalize(AbcBuilder *b, uint32_t *out_len) {
    return abc_builder_finalize_with_code_ids(b, out_len, nullptr);
}

} /* extern "C" */
