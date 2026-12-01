#!/usr/bin/env bash
# bootstrap-cloud.sh — Idempotent cloud host setup, 32 GiB cgroup cap, Git identity guard & warmup.
#
# Prepares a fresh Linux/macOS cloud workspace (e.g., `refmon3`) for EREK with
# zero C++, zero Ruby, and zero Docker dependency for the default workspace:
#   1. Configures shared `erek.slice` (`MemoryHigh=28G`, `MemoryMax=32G`, `MemorySwapMax=0`)
#      via `scripts/run-capped.sh` so EREK never starves co-located PVE/CI workloads,
#      and ensures `~/.cargo/bin` toolchains (`stable` + MSRV `1.88.0`, `rustfmt`,
#      `clippy`, `cargo-nextest`) plus pure-Rust host tools (`python3`, `zstd`, `jq`, `curl`).
#   2. Locks repo-local Git `user.name` / `user.email` (when supplied or already
#      configured) and installs a `.git/hooks/pre-commit` guard preventing
#      accidental commits under non-GitHub host/GitLab identities.
#   3. Hydrates SHA-256-verified public corpora via `./scripts/fetch-corpus.sh both`.
#   4. Runs `./scripts/test-local.sh full` to warm `target/` and verify L1 gates.
#
# Usage:
#   ./scripts/bootstrap-cloud.sh [--git-name "FXTi" --git-email "zjxiang1998@gmail.com"] [--skip-tests]
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "${ROOT}"

# Provision and enter the shared 32 GiB cgroup v2 slice (`erek.slice`) immediately.
if [ "${GITHUB_ACTIONS:-}" != "true" ] && [ "${CI:-}" != "true" ] \
    && [ "$(uname -s)" = "Linux" ] && command -v systemd-run >/dev/null 2>&1 \
    && [ -r /proc/self/cgroup ] && ! grep -q '/erek\.slice/' /proc/self/cgroup; then
    exec "${ROOT}/scripts/run-capped.sh" "${ROOT}/scripts/bootstrap-cloud.sh" "$@"
fi

export PATH="${HOME}/.cargo/bin:${PATH}"

GIT_NAME="${EREK_GIT_NAME:-}"
GIT_EMAIL="${EREK_GIT_EMAIL:-}"
SKIP_TESTS=0

while [ $# -gt 0 ]; do
  case "$1" in
    --git-name)
      GIT_NAME="$2"
      shift 2
      ;;
    --git-email)
      GIT_EMAIL="$2"
      shift 2
      ;;
    --skip-tests)
      SKIP_TESTS=1
      shift
      ;;
    *)
      echo "Unknown option: $1" >&2
      exit 2
      ;;
  esac
done

echo "==> [1/4] Checking cloud host toolchains (zero C++ / zero Ruby default workspace)..."
if ! command -v rustup >/dev/null 2>&1; then
  echo "==> Installing rustup (stable + rustfmt + clippy)..."
  curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs \
    | sh -s -- -y --default-toolchain stable --profile minimal -c rustfmt -c clippy
fi

rustup component add rustfmt clippy >/dev/null
if ! rustup toolchain list | grep -q '^1\.88'; then
  echo "==> Installing MSRV Rust 1.88.0 toolchain..."
  rustup toolchain install 1.88.0 --profile minimal
fi

if ! cargo nextest --version >/dev/null 2>&1; then
  if [ "$(uname -s)" = "Linux" ] && [ "$(uname -m)" = "x86_64" ]; then
    echo "==> Installing prebuilt cargo-nextest into ~/.cargo/bin..."
    mkdir -p "${HOME}/.cargo/bin"
    curl -LsSf https://get.nexte.st/latest/linux | tar zxf - -C "${HOME}/.cargo/bin"
  else
    echo "WARN: cargo-nextest not installed (optional for test-local.sh, recommended for archive runs)."
  fi
fi

MISSING=()
for cmd in git python3 curl jq zstd; do
  if ! command -v "${cmd}" >/dev/null 2>&1; then
    MISSING+=("${cmd}")
  fi
done
if ! command -v cc >/dev/null 2>&1 && ! command -v gcc >/dev/null 2>&1 && ! command -v clang >/dev/null 2>&1; then
  MISSING+=("cc (gcc/clang host linker)")
fi
if [ "${#MISSING[@]}" -gt 0 ]; then
  echo "FATAL: Missing required host packages: ${MISSING[*]}" >&2
  echo "Hint (Debian/Ubuntu): sudo apt-get update && sudo apt-get install -y zstd jq curl python3 gcc libc6-dev" >&2
  exit 1
fi

echo "    rustc:   $(rustc --version)"
echo "    msrv:    $(cargo +1.88.0 --version)"
echo "    python3: $(python3 --version)"
echo "    zstd:    $(zstd --version | head -n1)"
if command -v c++ >/dev/null 2>&1 || command -v g++ >/dev/null 2>&1 || command -v clang++ >/dev/null 2>&1; then
  echo "    c++17:   present (optional ./scripts/test-local.sh oracle available)"
else
  echo "    c++17:   absent (not required for default workspace; only needed for ./scripts/test-local.sh oracle)"
fi

echo "==> [2/4] Verifying Git identity isolation & installing pre-commit guard..."
if [ -n "${GIT_NAME}" ]; then
  git config --local user.name "${GIT_NAME}"
fi
if [ -n "${GIT_EMAIL}" ]; then
  git config --local user.email "${GIT_EMAIL}"
fi

EFFECTIVE_NAME="$(git config user.name || true)"
EFFECTIVE_EMAIL="$(git config user.email || true)"
if [ -z "${EFFECTIVE_NAME}" ] || [ -z "${EFFECTIVE_EMAIL}" ]; then
  echo "FATAL: Git user.name / user.email not set. Pass --git-name and --git-email." >&2
  exit 1
fi

HOOK_DIR="$(git rev-parse --git-common-dir)/hooks"
mkdir -p "${HOOK_DIR}"
cat > "${HOOK_DIR}/pre-commit" <<'HOOK'
#!/usr/bin/env bash
set -euo pipefail
expected_email="$(git config --local user.email || git config user.email || true)"
author_email="${GIT_AUTHOR_EMAIL:-$(git config user.email || true)}"
committer_email="${GIT_COMMITTER_EMAIL:-$(git config user.email || true)}"
case "${author_email}:${committer_email}" in
  *protonmail.com*|*tokenseed.dev*|*localhost*)
    echo "FATAL: Refusing commit with non-GitHub host/GitLab email (${author_email} / ${committer_email})." >&2
    exit 1
    ;;
esac
if [ -n "${expected_email}" ] && { [ "${author_email}" != "${expected_email}" ] || [ "${committer_email}" != "${expected_email}" ]; }; then
  echo "FATAL: Git email mismatch (got ${author_email}/${committer_email}, expected ${expected_email})." >&2
  exit 1
fi
HOOK
chmod +x "${HOOK_DIR}/pre-commit"
echo "    git identity: ${EFFECTIVE_NAME} <${EFFECTIVE_EMAIL}> (pre-commit guard installed at ${HOOK_DIR}/pre-commit)"

if command -v gh >/dev/null 2>&1; then
  if gh auth status --hostname github.com >/dev/null 2>&1; then
    echo "    gh auth:      authenticated to github.com"
  else
    echo "    gh auth:      NOT YET AUTHENTICATED (run: gh auth login --hostname github.com --git-protocol https --with-token && gh auth setup-git --hostname github.com)"
  fi
fi

echo "==> [3/4] Hydrating SHA-256-locked public corpora (zero Docker)..."
./scripts/fetch-corpus.sh both

if [ "${SKIP_TESTS}" -eq 0 ]; then
  echo "==> [4/4] Running ./scripts/test-local.sh full to warm target/ cache..."
  ./scripts/test-local.sh full
else
  echo "==> [4/4] Skipping test-local.sh full (--skip-tests)."
fi

echo "==> Cloud workspace bootstrap complete!"
