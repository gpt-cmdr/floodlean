#!/usr/bin/env bash
# FloodLean native Linux bubblewrap runner (Tier B local sandbox witness).
# Exports a clean git archive of the target domain + gate/, runs GATE_SH_VERSION=3
# with bubblewrap + paranoid multi-checker checking, and leaves the repo untouched.
#
# Usage:
#   bash gate/runners/local_bwrap.sh --domain domains/swmm [--paranoid 1|0] [--mathlib-dir DIR]
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
DOMAIN=""
PARANOID="${GATE_PARANOID:-1}"
MATHLIB_DIR="${FLOODLEAN_MATHLIB_PACKAGES:-}"

usage() {
  cat <<'EOF' >&2
Usage: bash gate/runners/local_bwrap.sh --domain domains/<name> [--paranoid 1|0] [--mathlib-dir DIR]
EOF
  exit 2
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --domain) DOMAIN="$2"; shift 2 ;;
    --paranoid) PARANOID="$2"; shift 2 ;;
    --mathlib-dir) MATHLIB_DIR="$2"; shift 2 ;;
    -h|--help) usage ;;
    *) echo "Unknown argument: $1" >&2; usage ;;
  esac
done

[ -n "$DOMAIN" ] || usage
[ -d "$REPO_ROOT/$DOMAIN" ] || { echo "ERROR: domain directory not found: $DOMAIN" >&2; exit 2; }
command -v bwrap >/dev/null 2>&1 || { echo "ERROR: bubblewrap (bwrap) is required" >&2; exit 2; }

unset GATE_UNSANDBOXED COMPARATOR_BWRAP
WORK="$(mktemp -d "${TMPDIR:-/tmp}/floodlean-bwrap-XXXXXX")"
cleanup() { rm -rf "$WORK"; }
trap cleanup EXIT

t0=$(date +%s%3N)
COMMIT="$(git -C "$REPO_ROOT" rev-parse HEAD 2>/dev/null || echo unknown)"
ARCHIVE="$WORK/source.tar"

if [ "$COMMIT" != "unknown" ] && [ -z "$(git -C "$REPO_ROOT" status --porcelain -- "$DOMAIN")" ]; then
  git -C "$REPO_ROOT" archive --format=tar HEAD "$DOMAIN" gate > "$ARCHIVE"
  ARCHIVE_SHA="$(sha256sum "$ARCHIVE" | cut -d' ' -f1)"
  SOURCE_KIND="git-archive"
else
  tar -C "$REPO_ROOT" --exclude='.lake' --exclude='build' -cf "$ARCHIVE" "$DOMAIN" gate
  ARCHIVE_SHA="$(sha256sum "$ARCHIVE" | cut -d' ' -f1)"
  SOURCE_KIND="working-tree"
fi

mkdir -p "$WORK/src"
tar -C "$WORK/src" -xf "$ARCHIVE"

if [ -n "$MATHLIB_DIR" ] && [ -d "$MATHLIB_DIR" ]; then
  mkdir -p "$WORK/src/$DOMAIN/.lake"
  ln -s "$MATHLIB_DIR" "$WORK/src/$DOMAIN/.lake/packages"
  export GATE_SKIP_CACHE=1
fi

echo "[meta] host=local-sandbox job=none cpus=$(nproc)"
echo "[meta] commit=${COMMIT} source=${SOURCE_KIND} archive_sha256=${ARCHIVE_SHA}"
echo "[env] $(lean --version)"
echo "[env] $(bwrap --version)"
bwrap --ro-bind / / --dev /dev --proc /proc --unshare-all -- /bin/true
echo "[check] native bubblewrap probe passed"

rc=0
# Run from the archive root with the repo-relative domain so the log prints DOMAIN=domains/<name>
# (gate.sh also normalizes absolute paths; DF-B1).
(cd "$WORK/src" && GATE_PARANOID="$PARANOID" bash gate/gate.sh --domain "$DOMAIN") || rc=$?
t1=$(date +%s%3N)
echo "[timing] host=local-sandbox total_ms=$((t1 - t0)) exit_code=${rc}"
exit "$rc"
