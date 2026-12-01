#!/usr/bin/env bash
# fetch-corpus.sh — Zero-Docker HTTPS fixture hydration for cloud dev & CI.
#
# Reads exact URLs and SHA-256 digests from root `oracles.lock.toml` and populates
# `exports/corpus/` and/or `exports/corpus/wild/` over HTTPS without invoking Docker
# (compliant with AGENTS.md §4).
#
# Usage:
#   ./scripts/fetch-corpus.sh corpus    # 5,517 compiled ABC/PA fixtures -> exports/corpus/
#   ./scripts/fetch-corpus.sh wild      # 156 Apache-2.0 OHOS rk3568 HAPs -> exports/corpus/wild/
#   ./scripts/fetch-corpus.sh both      # both public datasets
#   ./scripts/fetch-corpus.sh private   # private modules.abc from erek-rs/erek-private-bench (requires gh auth)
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

lock = tomllib.loads(Path("oracles.lock.toml").read_text(encoding="utf-8"))["abc"]
repo = lock["repo"]
rel = lock["corpus_release"]
base = f"https://github.com/{repo}/releases/download/{rel}"
print(f"CORPUS_URL='{base}/{lock['corpus_archive']}'")
print(f"CORPUS_SHA='{lock['corpus_sha256']}'")
print(f"WILD_URL='{base}/{lock['wild_archive']}'")
print(f"WILD_SHA='{lock['wild_sha256']}'")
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
trap 'rm -rf "${TMP}"' EXIT

if [ "${MODE}" = "corpus" ] || [ "${MODE}" = "both" ]; then
  if [ ! -f "exports/corpus/index.jsonl" ]; then
    echo "==> Downloading ${CORPUS_URL}..."
    curl -fsSL --retry 3 -o "${TMP}/corpus.tar.zst" "${CORPUS_URL}"
    verify_sha256 "${TMP}/corpus.tar.zst" "${CORPUS_SHA}"
    mkdir -p exports/corpus
    tar --zstd -xf "${TMP}/corpus.tar.zst" -C exports/corpus
    rm -f "${TMP}/corpus.tar.zst"
  else
    echo "==> exports/corpus/index.jsonl already present; skipping corpus download."
  fi
fi

if [ "${MODE}" = "wild" ] || [ "${MODE}" = "both" ]; then
  if [ ! -f "exports/corpus/wild/wild-haps/manifest.json" ]; then
    echo "==> Downloading ${WILD_URL}..."
    curl -fsSL --retry 3 -o "${TMP}/wild.tar.zst" "${WILD_URL}"
    verify_sha256 "${TMP}/wild.tar.zst" "${WILD_SHA}"
    mkdir -p exports/corpus/wild
    tar --zstd -xf "${TMP}/wild.tar.zst" -C exports/corpus/wild
    rm -f "${TMP}/wild.tar.zst"
  else
    echo "==> exports/corpus/wild/wild-haps/manifest.json already present; skipping wild download."
  fi
fi
