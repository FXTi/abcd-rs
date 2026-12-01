#!/usr/bin/env bash
# run-capped.sh — Hard 32 GiB cgroup v2 memory ceiling for shared PVE / cloud dev hosts.
#
# On shared physical/PVE hosts (such as `refmon3`, which co-hosts team GitLab CI
# runners), EREK builds, corpus sweeps, and static analyses must NEVER exceed
# 32 GiB of combined physical RAM or spill into host swap.
#
# Behavior:
#   - In GitHub Actions / CI (`GITHUB_ACTIONS=true` or `CI=true`): zero-overhead
#     `exec "$@"` passthrough (dedicated ephemeral CI VMs manage their own limits).
#   - On Linux hosts with `systemd-run --user`: idempotently configures the shared
#     `~/.config/systemd/user/erek.slice` fixed at `MemoryHigh=28G`, `MemoryMax=32G`,
#     `MemorySwapMax=0` (never raised above 32G; optional `EREK_MEMORY_MAX` may only
#     tighten the per-invocation scope at or below 32 GiB), and sets polite default
#     thread counts (`8`) unless explicitly overridden.
set -euo pipefail

if [ "$#" -eq 0 ]; then
    echo "usage: scripts/run-capped.sh <command> [args...]" >&2
    exit 2
fi

# Dedicated ephemeral CI runners pass straight through without systemd user bus.
if [ "${GITHUB_ACTIONS:-}" = "true" ] || [ "${CI:-}" = "true" ]; then
    exec "$@"
fi

HARD_SLICE_MAX="32G"
HARD_SLICE_HIGH="28G"
HARD_MAX_BYTES=34359738368 # 32 * 1024^3

parse_bytes() {
    local raw="$1"
    case "${raw}" in
        *[Gg]) echo $(( ${raw%[Gg]} * 1024 * 1024 * 1024 )) ;;
        *[Mm]) echo $(( ${raw%[Mm]} * 1024 * 1024 )) ;;
        *[Kk]) echo $(( ${raw%[Kk]} * 1024 )) ;;
        *[0-9]) echo "${raw}" ;;
        *) echo "${HARD_MAX_BYTES}" ;;
    esac
}

REQ_MAX="${EREK_MEMORY_MAX:-${HARD_SLICE_MAX}}"
REQ_BYTES="$(parse_bytes "${REQ_MAX}")"
if [ "${REQ_BYTES}" -gt "${HARD_MAX_BYTES}" ] || [ "${REQ_BYTES}" -le 0 ]; then
    echo "WARN: [run-capped.sh] clamping EREK_MEMORY_MAX=${REQ_MAX} to hard ceiling ${HARD_SLICE_MAX}" >&2
    SCOPE_MAX="${HARD_SLICE_MAX}"
else
    SCOPE_MAX="${REQ_MAX}"
fi

# Polite concurrency defaults on shared multi-tenant hosts (32-vCPU PVE).
export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-8}"
export RUST_TEST_THREADS="${RUST_TEST_THREADS:-8}"
export RAYON_NUM_THREADS="${RAYON_NUM_THREADS:-8}"

if [ "$(uname -s)" = "Linux" ]; then
    # Already inside `erek.slice` -> execute directly without nesting a new scope.
    if [ -r /proc/self/cgroup ] && grep -q '/erek\.slice/' /proc/self/cgroup; then
        exec "$@"
    fi

    if command -v systemd-run >/dev/null 2>&1 && systemctl --user show-environment >/dev/null 2>&1; then
        SLICE_DIR="${XDG_CONFIG_HOME:-${HOME}/.config}/systemd/user"
        SLICE_FILE="${SLICE_DIR}/erek.slice"
        DESIRED_SLICE="[Unit]
Description=EREK shared ${HARD_SLICE_MAX} memory-capped slice on shared host

[Slice]
MemoryAccounting=yes
MemoryHigh=${HARD_SLICE_HIGH}
MemoryMax=${HARD_SLICE_MAX}
MemorySwapMax=0"

        mkdir -p "${SLICE_DIR}"
        if [ ! -f "${SLICE_FILE}" ] || [ "$(cat "${SLICE_FILE}")" != "${DESIRED_SLICE}" ]; then
            printf '%s\n' "${DESIRED_SLICE}" > "${SLICE_FILE}"
            systemctl --user daemon-reload
        fi

        exec systemd-run --user --scope --quiet --collect \
            --slice=erek.slice \
            -p "MemoryHigh=${HARD_SLICE_HIGH}" \
            -p "MemoryMax=${SCOPE_MAX}" \
            -p "MemorySwapMax=0" \
            -- "$@"
    fi

    echo "WARN: [run-capped.sh] systemd --user bus unavailable; cgroup v2 MemoryMax=${HARD_SLICE_MAX} not active (falling back to job/thread caps)" >&2
fi

exec "$@"
