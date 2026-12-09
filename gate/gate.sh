#!/usr/bin/env bash
# FloodLean hardened 7-step zero-sorry verification gate (GATE_SH_VERSION=2).
#
# Usage:
#   bash gate/gate.sh --domain domains/swmm
#   GATE_PARANOID=1 bash gate/gate.sh --domain domains/swmm
#   GATE_UNSANDBOXED=1 bash gate/gate.sh --domain domains/swmm   # local dev only; never for Tier A/B
#   GATE_SKIP_CACHE=1 bash gate/gate.sh --domain domains/swmm    # Mathlib oleans already mounted
#
# Each domain hashes ONLY its own Lean tree (never gate/ or gate/runners/).
set -euo pipefail

GATE_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TOOLCHAIN="leanprover/lean4:v4.36.0"
DOMAIN_ARG=""
LIB_ARG=""

usage() {
  cat <<'EOF' >&2
Usage: gate/gate.sh --domain domains/<name> [--lib <LeanLibName>]
EOF
  exit 2
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --domain)
      [ "$#" -ge 2 ] || usage
      DOMAIN_ARG="$2"
      shift 2
      ;;
    --lib)
      [ "$#" -ge 2 ] || usage
      LIB_ARG="$2"
      shift 2
      ;;
    -h|--help)
      usage
      ;;
    *)
      echo "Unknown argument: $1" >&2
      usage
      ;;
  esac
done

step() { printf '\n== %s\n' "$*"; }
die()  { printf 'GATE FAIL: %s\n' "$*" >&2; exit 1; }
lfsum() { sed -z 's/\r\n/\n/g' -- "$1" | sha256sum | cut -d' ' -f1; }

treehash() {
  find . -type d \( -name .lake -o -name build -o -name __pycache__ \) -prune -o -type f ! -name '*.olean' \
    ! -name '*.ilean' ! -name '*.c' ! -name '*.pyc' ! -name '*.log' ! -name '*.out' -printf '%P\n' |
    LC_ALL=C sort | while IFS= read -r f; do printf '%s\0%s\n' "$f" "$(lfsum "$f")"; done | sha256sum | cut -d' ' -f1
}

detect_lib() {
  if [ -n "$LIB_ARG" ]; then
    printf '%s' "$LIB_ARG"
    return
  fi
  if [ -f lakefile.toml ]; then
    local parsed
    parsed="$(sed -n 's/^[[:space:]]*name[[:space:]]*=[[:space:]]*"\([^"]*\)".*/\1/p' lakefile.toml | head -n 1)"
    if [ -n "$parsed" ]; then
      printf '%s' "$parsed"
      return
    fi
  fi
  die "could not determine Lean library name; pass --lib <Name> or set name = \"...\" in lakefile.toml"
}

main() {
  if [ -n "$DOMAIN_ARG" ]; then
    [ -d "$DOMAIN_ARG" ] || die "domain directory does not exist: $DOMAIN_ARG"
    cd "$DOMAIN_ARG"
  fi
  local LIB
  LIB="$(detect_lib)"
  [ -d "$LIB" ] || die "Lean library directory '$LIB/' not found in $(pwd)"

  step "1/7 toolchain pin"
  [ -f lean-toolchain ] || die "lean-toolchain missing"
  [ "$(tr -d '\r\n' < lean-toolchain)" = "$TOOLCHAIN" ] || die "lean-toolchain is not $TOOLCHAIN"
  [ -f lake-manifest.json ] || die "lake-manifest.json missing (commit it)"

  step "1b/7 frozen files (Spec, Challenge, headline list) match spec/SHA256SUMS.txt"
  # Challenge/ imports $LIB/Spec/, so a changed definition would be invisible to lake comparator.
  # Only spec authors and auditors may regenerate spec/SHA256SUMS.txt.
  [ -f spec/SHA256SUMS.txt ] || die "spec/SHA256SUMS.txt missing"
  sha256sum --check --strict --quiet spec/SHA256SUMS.txt || die "a frozen file differs from spec/SHA256SUMS.txt"
  local frozen_file
  while IFS= read -r frozen_file; do
    grep -qF " *$frozen_file" spec/SHA256SUMS.txt || die "$frozen_file is in a frozen directory but not in spec/SHA256SUMS.txt"
  done < <(find "$LIB/Spec" Challenge -type f -name '*.lean' 2>/dev/null)
  if [ -f Challenge.lean ]; then
    grep -qF " *Challenge.lean" spec/SHA256SUMS.txt || die "Challenge.lean is not in spec/SHA256SUMS.txt"
  fi

  # Bind this log to the exact domain tree under test, before any project code runs.
  # Must equal formal_tree_hash() in scripts/registry_lib.py (LF-normalised content).
  local tree names
  tree="$(treehash)"
  names="$(tr -d '\r\n' < comparator.json | sed 's/.*"theorem_names"[[:space:]]*:[[:space:]]*\[\([^]]*\)\].*/\1/' |
    grep -o '"[^"]*"' | tr -d '"')" || die "no theorem_names in comparator.json"
  if [ -n "$DOMAIN_ARG" ]; then
    printf 'DOMAIN=%s\n' "$DOMAIN_ARG"
  fi
  printf 'FORMAL_TREE_SHA256=%s\n' "$tree"
  printf 'COMPARATOR_THEOREMS_SHA256=%s\n' "$(printf '%s\n' "$names" | sha256sum | cut -d' ' -f1)"
  printf 'COMPARATOR_THEOREMS=%s\n' "$(printf '%s' "$names" | tr '\n' ' ')"
  printf 'GATE_SH_VERSION=2\n'

  step "2/7 banned constructs (fast fail, before any build)"
  if grep -rnE --include='*.lean' 'debug\.skipKernelTC|implemented_by|@\[extern|native_decide|bv_decide|(^|[[:space:]])unsafe[[:space:]]|^[[:space:]]*(private[[:space:]]+)?axiom[[:space:]]' "$LIB"; then
    die "banned construct in $LIB/"
  fi

  step "3/7 every headline theorem is frozen in comparator.json"
  while read -r thm _; do
    case "$thm" in ''|'#'*) continue ;; esac
    grep -qF "\"$thm\"" comparator.json || die "$thm is in spec/headline.txt but not in comparator.json"
  done < <(tr -d '\r' < spec/headline.txt)

  step "4/7 build, warnings are errors"
  [ "${GATE_UNSANDBOXED:-0}" = 1 ] || [ ! -e .lake/build ] || die "inherited .lake/build"
  [ "${GATE_SKIP_CACHE:-0}" = 1 ] || lake exe cache get
  lake build --wfail "$LIB"

  step "5/7 axiom allowlist + non-vacuity witnesses"
  lake env lean --run "$GATE_DIR/AxiomAudit.lean" "$LIB"

  step "6/7 kernel replay of project .olean files"
  # Replay every module under $LIB independently (one leanchecker process each).
  local replayed=0 f m
  while IFS= read -r f; do
    m="${f%.lean}"; m="${m//\//.}"
    lake env leanchecker "$m" || die "leanchecker failed on $m"
    replayed=$((replayed + 1))
  done < <(find "$LIB" -type f -name '*.lean' | sort)
  [ "$replayed" -gt 0 ] || die "no modules replayed"
  echo "replayed $replayed modules"

  step "7/7 frozen statements (lake comparator)"
  local flags=()
  [ "${GATE_PARANOID:-0}" = 1 ] && flags+=(--paranoid)
  if [ "${GATE_UNSANDBOXED:-0}" = 1 ]; then
    flags+=(--inadvisably-no-sandbox)
    printf '[sandbox] mode=unsandboxed\n'
  else
    command -v bwrap >/dev/null 2>&1 || die "bubblewrap not found; install it, or set GATE_UNSANDBOXED=1 for a local non-attesting run"
    [ "$(treehash)" = "$tree" ] || die "domain tree changed during the run"
    sha256sum --check --strict --quiet spec/SHA256SUMS.txt || die "a frozen file changed during the run"
    [ -d .lake ] && find .lake -mindepth 1 -maxdepth 1 ! -name packages -exec rm -rf {} +
    printf '[sandbox] mode=bubblewrap bwrap=%s rebuilt=1\n' "$(command -v bwrap)"
  fi
  lake comparator ${flags[@]+"${flags[@]}"}
  [ "$(treehash)" = "$tree" ] || die "domain tree changed in step 7"
  printf 'FORMAL_TREE_SHA256_FINAL=%s\n' "$tree"

  printf '\nGATE PASS\n'
}

main "$@"
