#!/usr/bin/env bash
# FloodLean hardened 7-step zero-sorry verification gate (GATE_SH_VERSION=3).
#
# v3 (self-dogfooding pass, DF-B1/DF-M1):
#   * DOMAIN= is always the canonical repo-relative id `domains/<name>`, derived from the physical
#     domain directory, even when --domain is an absolute scratch path inside a sandbox runner.
#   * comparator.json is parsed as strict JSON (theorem_names required, non-empty, unique names).
#   * lake-manifest.json packages must be pinned to commit SHAs; toolchain/manifest entries in
#     spec/SHA256SUMS.txt are reported (warn by default, enforced with GATE_REQUIRE_PINNED_SUMS=1)
#     so existing frozen SHA256SUMS.txt files stay valid.
#   * Solution.lean is scanned in step 2 and must be a declaration-free import root over $LIB, so
#     the $LIB axiom audit (step 5) and kernel replay (step 6) cover everything it exports.
#
# Usage:
#   bash gate/gate.sh --domain domains/swmm
#   GATE_PARANOID=1 bash gate/gate.sh --domain domains/swmm
#   GATE_UNSANDBOXED=1 bash gate/gate.sh --domain domains/swmm   # local dev only; never for Tier A/B
#   GATE_SKIP_CACHE=1 bash gate/gate.sh --domain domains/swmm    # Mathlib oleans already mounted
#   GATE_PYTHON=/usr/bin/python3 ...                             # interpreter for strict JSON checks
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

find_python() {
  local c
  for c in "${GATE_PYTHON:-}" python3 python; do
    [ -n "$c" ] || continue
    if command -v "$c" >/dev/null 2>&1 && "$c" -I -B -c 'import json, sys; sys.exit(0 if sys.version_info >= (3, 8) else 1)' >/dev/null 2>&1; then
      printf '%s' "$c"
      return 0
    fi
  done
  return 1
}

# Canonical repo-relative domain id from the PHYSICAL current directory (DF-B1).
canonical_domain() {
  local here name parent
  here="$(pwd -P)"
  name="$(basename -- "$here")"
  parent="$(basename -- "$(dirname -- "$here")")"
  if [ "$parent" = domains ] && printf '%s\n' "$name" | grep -qE '^[a-z0-9][a-z0-9_-]{0,40}$'; then
    printf 'domains/%s' "$name"
  elif [ "$name" = formal ]; then
    printf 'formal'
  else
    return 1
  fi
}

# Strict comparator.json parse: one theorem name per line, or a non-zero exit with a reason.
comparator_names() {
  "$PY" -I -B -c '
import json, re, sys
try:
    with open("comparator.json", "rb") as fh:
        data = json.loads(fh.read().decode("utf-8"))
except (OSError, ValueError) as exc:
    sys.exit("comparator.json is not valid JSON: %s" % exc)
names = data.get("theorem_names") if isinstance(data, dict) else None
if not isinstance(names, list) or not names:
    sys.exit("comparator.json needs a non-empty \"theorem_names\" list")
decl = re.compile(r"[A-Za-z_][A-Za-z0-9_\x27.]{0,199}")
bad = [n for n in names if not isinstance(n, str) or not decl.fullmatch(n)]
if bad:
    sys.exit("comparator.json has invalid theorem name(s): %r" % bad[:3])
if len(set(names)) != len(names):
    sys.exit("comparator.json lists a theorem name twice")
sys.stdout.buffer.write("".join(n + "\n" for n in names).encode("utf-8"))
'
}

# Every lake-manifest.json package must be pinned to a full commit SHA.
manifest_pinned() {
  "$PY" -I -B -c '
import json, re, sys
try:
    with open("lake-manifest.json", "rb") as fh:
        data = json.loads(fh.read().decode("utf-8"))
except (OSError, ValueError) as exc:
    sys.exit("lake-manifest.json is not valid JSON: %s" % exc)
pkgs = data.get("packages") if isinstance(data, dict) else None
if not isinstance(pkgs, list):
    sys.exit("lake-manifest.json has no \"packages\" list")
for p in pkgs:
    if not isinstance(p, dict):
        sys.exit("lake-manifest.json package entry is not an object: %r" % (p,))
    rev = p.get("rev")
    if p.get("type", "git") == "git" and not (isinstance(rev, str) and re.fullmatch(r"[0-9a-f]{40}", rev)):
        sys.exit("lake-manifest.json package %r is not pinned to a commit SHA (rev=%r)" % (p.get("name"), rev))
'
}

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
  local LIB DOMAIN_ID
  LIB="$(detect_lib)"
  [ -d "$LIB" ] || die "Lean library directory '$LIB/' not found in $(pwd)"
  # DF-B1: never print a raw (possibly absolute) --domain path; registry_lib.DOMAIN_RE must match.
  DOMAIN_ID="$(canonical_domain)" || die "cannot derive a canonical domain id ('domains/<name>' or 'formal') from $(pwd -P)"
  PY="$(find_python)" || die "python3 (>= 3.8) is required for strict JSON checks; set GATE_PYTHON"

  step "1/7 toolchain pin"
  [ -f lean-toolchain ] || die "lean-toolchain missing"
  [ "$(tr -d '\r\n' < lean-toolchain)" = "$TOOLCHAIN" ] || die "lean-toolchain is not $TOOLCHAIN"
  [ -f lake-manifest.json ] || die "lake-manifest.json missing (commit it)"
  manifest_pinned || die "lake-manifest.json is not fully pinned"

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
  # comparator.json and spec/headline.txt define what is checked: they must be frozen too.
  local manifest_file
  for manifest_file in comparator.json spec/headline.txt; do
    grep -qF " *$manifest_file" spec/SHA256SUMS.txt || die "$manifest_file is not in spec/SHA256SUMS.txt"
  done
  # Toolchain pin files: warn (legacy freezes predate this rule) unless GATE_REQUIRE_PINNED_SUMS=1.
  for manifest_file in lean-toolchain lake-manifest.json; do
    if ! grep -qF " *$manifest_file" spec/SHA256SUMS.txt; then
      [ "${GATE_REQUIRE_PINNED_SUMS:-0}" = 1 ] && die "$manifest_file is not in spec/SHA256SUMS.txt"
      printf '[warn] %s is pinned but not listed in spec/SHA256SUMS.txt (add it at the next re-freeze)\n' "$manifest_file"
    fi
  done

  # Bind this log to the exact domain tree under test, before any project code runs.
  # Must equal formal_tree_hash() in scripts/registry_lib.py (LF-normalised content).
  local tree names
  tree="$(treehash)"
  names="$(comparator_names)" || die "comparator.json: theorem_names could not be read strictly"
  [ -n "$names" ] || die "comparator.json: empty theorem_names"
  printf 'DOMAIN=%s\n' "$DOMAIN_ID"
  printf 'FORMAL_TREE_SHA256=%s\n' "$tree"
  printf 'COMPARATOR_THEOREMS_SHA256=%s\n' "$(printf '%s\n' "$names" | sha256sum | cut -d' ' -f1)"
  printf 'COMPARATOR_THEOREMS=%s\n' "$(printf '%s' "$names" | tr '\n' ' ')"
  printf 'GATE_SH_VERSION=3\n'

  step "2/7 banned constructs (fast fail, before any build)"
  local banned='debug\.skipKernelTC|implemented_by|@\[extern|native_decide|bv_decide|(^|[[:space:]])unsafe[[:space:]]|^[[:space:]]*(private[[:space:]]+)?axiom[[:space:]]'
  local scan_targets=("$LIB")
  [ -f Solution.lean ] && scan_targets+=(Solution.lean)
  if grep -rnE --include='*.lean' "$banned" "${scan_targets[@]}"; then
    die "banned construct in $LIB/ or Solution.lean"
  fi
  if [ -f Solution.lean ]; then
    # Solution.lean must be a pure import root over $LIB: no sorry, no declarations, no foreign
    # imports. Then steps 5 and 6, which audit and replay every $LIB module, cover all it exports.
    if grep -nE '(^|[^A-Za-z0-9_.])sorry([^A-Za-z0-9_]|$)' Solution.lean; then
      die "sorry in Solution.lean"
    fi
    local sol_bad
    sol_bad="$("$PY" -I -B -c '
import re, sys
lib = sys.argv[1]
text = open("Solution.lean", "rb").read().decode("utf-8")
# Proper Lean 4 comment lexer: -- ignores /- until newline; /- ... -/ nests.
out, i, n_len, depth = [], 0, len(text), 0
while i < n_len:
    c2 = text[i:i + 2]
    if depth == 0 and c2 == "--":
        while i < n_len and text[i] != "\n":
            i += 1
    elif c2 == "/-":
        if depth == 0:
            depth = 1
            if i + 2 < n_len and text[i + 2] == "\n":
                out.append("\n")
            i += 3  # Lean whitespace starts finishCommentBlock after the char following /-
        else:
            depth += 1
            i += 2
    elif depth > 0 and c2 == "-/":
        depth -= 1
        i += 2
    elif depth > 0:
        if text[i] == "\n":
            out.append("\n")
        i += 1
    else:
        out.append(text[i])
        i += 1
bad = []
if depth != 0:
    bad.append("EOF: unclosed block comment")
for n, line in enumerate("".join(out).splitlines(), 1):
    s = line.strip()
    if not s or s == "module":
        continue
    m = re.fullmatch(r"(?:public\s+)?import\s+([A-Za-z0-9_.\x27]+)", s)
    if m and (m.group(1) == lib or m.group(1).startswith(lib + ".")):
        continue
    bad.append("%d: %s" % (n, s))
sys.stdout.write("\n".join(bad))
' "$LIB")" || die "could not scan Solution.lean"
    if [ -n "$sol_bad" ]; then
      printf '%s\n' "$sol_bad" >&2
      die "Solution.lean must contain only 'import $LIB.*' lines and comments"
    fi
    echo "Solution.lean: declaration-free import root over $LIB (covered by steps 5 and 6)"
  fi

  step "3/7 every headline theorem is frozen in comparator.json"
  while read -r thm _; do
    case "$thm" in ''|'#'*) continue ;; esac
    printf '%s\n' "$names" | grep -qxF -- "$thm" || die "$thm is in spec/headline.txt but not in comparator.json"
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
