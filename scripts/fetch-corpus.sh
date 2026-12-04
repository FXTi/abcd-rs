#!/usr/bin/env bash
# fetch-corpus.sh — Zero-Docker HTTPS fixture hydration for cloud dev & CI.
#
# Reads exact URLs and SHA-256 digests from root `oracles.lock.toml` and populates
# `exports/corpus/`, `exports/corpus/wild/`, `exports/hbc-corpus/`, and/or
# `exports/hermes-cli/` over HTTPS without invoking Docker (compliant with AGENTS.md §4).
#
# Usage:
#   ./scripts/fetch-corpus.sh corpus      # 7,435 compiled ABC + 128 PA fixtures -> exports/corpus/
#   ./scripts/fetch-corpus.sh wild        # 156 Apache-2.0 OHOS rk3568 HAPs -> exports/corpus/wild/
#   ./scripts/fetch-corpus.sh both        # both public ABC datasets (default)
#   ./scripts/fetch-corpus.sh hbc         # compiled HBC (v84..v99) + RN APK/IPA fixtures -> exports/hbc-corpus/
#   ./scripts/fetch-corpus.sh hermes-cli  # Linux x64 Hermes v84/v89/v96/v98/v99 CLI binaries -> exports/hermes-cli/
#   ./scripts/fetch-corpus.sh hbc-all     # hbc + hermes-cli
#   ./scripts/fetch-corpus.sh private     # private modules.abc from erek-rs/erek-private-bench (requires gh auth)
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "${ROOT}"

MODE="${1:-both}"

if [ "${MODE}" = "private" ]; then
  echo "==> Fetching private commercial fixtures from erek-rs/erek-private-bench..."
  TMP="$(mktemp -d)"
  trap 'rm -rf "${TMP}"' EXIT
  gh release download fixtures-v1 --repo erek-rs/erek-private-bench --dir "${TMP}"
  (
    cd "${TMP}"
    if command -v sha256sum >/dev/null 2>&1; then
      sha256sum -c SHA256SUMS
    else
      shasum -a 256 -c SHA256SUMS
    fi
  )
  cp "${TMP}/modules.abc" "${ROOT}/modules.abc"
  echo "==> Hydrated ${ROOT}/modules.abc"
  exit 0
fi

eval "$(python3 - <<'PY'
import tomllib
from pathlib import Path

doc = tomllib.loads(Path("oracles.lock.toml").read_text(encoding="utf-8"))
abc = doc["abc"]
abc_base = f"https://github.com/{abc['repo']}/releases/download/{abc['corpus_release']}"
print(f"CORPUS_URL='{abc_base}/{abc['corpus_archive']}'")
print(f"CORPUS_SHA='{abc['corpus_sha256']}'")
print(f"WILD_URL='{abc_base}/{abc['wild_archive']}'")
print(f"WILD_SHA='{abc['wild_sha256']}'")

hbc = doc["hbc"]
hbc_repo = hbc["repo"]
print(f"HBC_CORPUS_URL='https://github.com/{hbc_repo}/releases/download/{hbc['corpus_release']}/{hbc['corpus_archive']}'")
print(f"HBC_CORPUS_SHA='{hbc['corpus_sha256']}'")
print(f"HERMES_CLI_URL='https://github.com/{hbc_repo}/releases/download/{hbc['toolchain_release']}/{hbc['toolchain_archive']}'")
print(f"HERMES_CLI_SHA='{hbc['toolchain_sha256']}'")
PY
)"

verify_sha256() {
  local file="$1"
  local expected="$2"
  local actual
  if command -v sha256sum >/dev/null 2>&1; then
    actual="$(sha256sum "${file}" | awk '{print $1}')"
  else
    actual="$(shasum -a 256 "${file}" | awk '{print $1}')"
  fi
  if [ "${actual}" != "${expected}" ]; then
    echo "FATAL: SHA-256 mismatch for ${file}: expected ${expected}, got ${actual}" >&2
    exit 1
  fi
}

TMP="$(mktemp -d)"
PRESERVED_WILD=""
cleanup() {
  if [ -n "${PRESERVED_WILD}" ] && [ -d "${PRESERVED_WILD}" ]; then
    mkdir -p exports/corpus
    rm -rf exports/corpus/wild
    mv "${PRESERVED_WILD}" exports/corpus/wild || true
  fi
  rm -rf "${TMP}"
}
trap cleanup EXIT

case "${MODE}" in
  corpus|wild|both|hbc|hermes-cli|hbc-all)
    ;;
  *)
    echo "unknown mode '${MODE}' (expected: corpus | wild | both | hbc | hermes-cli | hbc-all | private)" >&2
    exit 1
    ;;
esac

is_hydrated_with_sha() {
  local marker="$1"
  local sentinel="$2"
  local expected="$3"
  [ -f "${sentinel}" ] && [ -f "${marker}" ] && [ "$(cat "${marker}" 2>/dev/null || true)" = "${expected}" ]
}

if [ "${MODE}" = "corpus" ] || [ "${MODE}" = "both" ]; then
  if ! is_hydrated_with_sha "exports/corpus/.sha256" "exports/corpus/index.jsonl" "${CORPUS_SHA}"; then
    echo "==> Downloading ${CORPUS_URL}..."
    curl -fsSL --retry 3 -o "${TMP}/corpus.tar.zst" "${CORPUS_URL}"
    verify_sha256 "${TMP}/corpus.tar.zst" "${CORPUS_SHA}"
    if [ -d exports/corpus/wild ]; then
      PRESERVED_WILD="exports/.preserved-wild.$$"
      rm -rf "${PRESERVED_WILD}"
      mv exports/corpus/wild "${PRESERVED_WILD}"
    fi
    rm -rf exports/corpus
    mkdir -p exports/corpus
    tar --zstd -xf "${TMP}/corpus.tar.zst" -C exports/corpus
    if [ -n "${PRESERVED_WILD}" ] && [ -d "${PRESERVED_WILD}" ]; then
      mv "${PRESERVED_WILD}" exports/corpus/wild
      PRESERVED_WILD=""
    fi
    printf '%s\n' "${CORPUS_SHA}" > exports/corpus/.sha256
    rm -f "${TMP}/corpus.tar.zst"
  else
    echo "==> exports/corpus/index.jsonl (${CORPUS_SHA}) already present; skipping corpus download."
  fi
fi

if [ "${MODE}" = "wild" ] || [ "${MODE}" = "both" ]; then
  if ! is_hydrated_with_sha "exports/corpus/wild/.sha256" "exports/corpus/wild/wild-haps/manifest.json" "${WILD_SHA}"; then
    echo "==> Downloading ${WILD_URL}..."
    curl -fsSL --retry 3 -o "${TMP}/wild.tar.zst" "${WILD_URL}"
    verify_sha256 "${TMP}/wild.tar.zst" "${WILD_SHA}"
    mkdir -p exports/corpus/wild
    tar --zstd -xf "${TMP}/wild.tar.zst" -C exports/corpus/wild
    printf '%s\n' "${WILD_SHA}" > exports/corpus/wild/.sha256
    rm -f "${TMP}/wild.tar.zst"
  else
    echo "==> exports/corpus/wild/wild-haps/manifest.json (${WILD_SHA}) already present; skipping wild download."
  fi
fi

if [ "${MODE}" = "hbc" ] || [ "${MODE}" = "hbc-all" ]; then
  if ! is_hydrated_with_sha "exports/hbc-corpus/.sha256" "exports/hbc-corpus/index.jsonl" "${HBC_CORPUS_SHA}"; then
    echo "==> Downloading ${HBC_CORPUS_URL}..."
    curl -fsSL --retry 3 -o "${TMP}/hbc-corpus.tar.zst" "${HBC_CORPUS_URL}"
    verify_sha256 "${TMP}/hbc-corpus.tar.zst" "${HBC_CORPUS_SHA}"
    rm -rf exports/hbc-corpus
    mkdir -p exports/hbc-corpus
    tar --zstd -xf "${TMP}/hbc-corpus.tar.zst" -C exports/hbc-corpus
    printf '%s\n' "${HBC_CORPUS_SHA}" > exports/hbc-corpus/.sha256
    rm -f "${TMP}/hbc-corpus.tar.zst"
  else
    echo "==> exports/hbc-corpus/index.jsonl (${HBC_CORPUS_SHA}) already present; skipping hbc-corpus download."
  fi
fi

if [ "${MODE}" = "hermes-cli" ] || [ "${MODE}" = "hbc-all" ]; then
  if ! is_hydrated_with_sha "exports/hermes-cli/.sha256" "exports/hermes-cli/manifest.json" "${HERMES_CLI_SHA}"; then
    echo "==> Downloading ${HERMES_CLI_URL}..."
    curl -fsSL --retry 3 -o "${TMP}/hermes-cli.tar.zst" "${HERMES_CLI_URL}"
    verify_sha256 "${TMP}/hermes-cli.tar.zst" "${HERMES_CLI_SHA}"
    rm -rf exports/hermes-cli
    mkdir -p exports/hermes-cli
    tar --zstd -xf "${TMP}/hermes-cli.tar.zst" -C exports/hermes-cli
    printf '%s\n' "${HERMES_CLI_SHA}" > exports/hermes-cli/.sha256
    rm -f "${TMP}/hermes-cli.tar.zst"
  else
    echo "==> exports/hermes-cli/manifest.json (${HERMES_CLI_SHA}) already present; skipping hermes-cli download."
  fi
fi
