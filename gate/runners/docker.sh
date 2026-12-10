#!/usr/bin/env bash
# FloodLean Docker verification gate runner (portable Linux / macOS / Windows WSL2).
#
# Usage:
#   bash gate/runners/docker.sh --domain domains/swmm [--image floodlean-gate:v4.36.0] [--paranoid 1|0]
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
DOMAIN=""
IMAGE="${FLOODLEAN_DOCKER_IMAGE:-floodlean-gate:v4.36.0}"
PARANOID="${GATE_PARANOID:-1}"
CACHE_VOL="${FLOODLEAN_MATHLIB_VOLUME:-floodlean-mathlib-v4.36.0}"

usage() {
  cat <<'EOF' >&2
Usage: bash gate/runners/docker.sh --domain domains/<name> [--image TAG] [--paranoid 1|0]
EOF
  exit 2
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --domain) DOMAIN="$2"; shift 2 ;;
    --image) IMAGE="$2"; shift 2 ;;
    --paranoid) PARANOID="$2"; shift 2 ;;
    -h|--help) usage ;;
    *) echo "Unknown argument: $1" >&2; usage ;;
  esac
done

[ -n "$DOMAIN" ] || usage
[ -d "$REPO_ROOT/$DOMAIN" ] || { echo "ERROR: domain directory not found: $DOMAIN" >&2; exit 2; }
command -v docker >/dev/null 2>&1 || { echo "ERROR: docker is required" >&2; exit 2; }

if ! docker image inspect "$IMAGE" >/dev/null 2>&1; then
  echo "Building Docker image $IMAGE from gate/runners/Dockerfile ..."
  docker build -f "$REPO_ROOT/gate/runners/Dockerfile" -t "$IMAGE" "$REPO_ROOT"
fi

# Note: running bubblewrap inside Docker requires --security-opt seccomp=unconfined
# and --security-opt apparmor=unconfined (or CAP_SYS_ADMIN). If nested bwrap is
# blocked by host policy, set GATE_UNSANDBOXED=1 for local dev checks only.
docker run --rm \
  --security-opt seccomp=unconfined \
  --security-opt apparmor=unconfined \
  -v "${REPO_ROOT}:/src:ro" \
  -v "${CACHE_VOL}:/cache" \
  -e "DOMAIN=${DOMAIN}" \
  -e "GATE_PARANOID=${PARANOID}" \
  -e "GATE_UNSANDBOXED=${GATE_UNSANDBOXED:-0}" \
  "$IMAGE" -lc '
    set -euo pipefail
    WORK="$(mktemp -d /tmp/floodlean-docker-XXXXXX)"
    trap "rm -rf $WORK" EXIT
    tar -C /src --exclude=.lake --exclude=build -cf - "$DOMAIN" gate | tar -C "$WORK" -xf -
    mkdir -p "$WORK/$DOMAIN/.lake"
    if [ -d /cache/packages ]; then
      cp -a /cache/packages "$WORK/$DOMAIN/.lake/packages"
    fi
    # Repo-relative --domain so the log prints DOMAIN=domains/<name> (DF-B1).
    (cd "$WORK" && bash gate/gate.sh --domain "$DOMAIN")
    if [ ! -d /cache/packages ] && [ -d "$WORK/$DOMAIN/.lake/packages" ]; then
      cp -a "$WORK/$DOMAIN/.lake/packages" /cache/packages
    fi
  '
