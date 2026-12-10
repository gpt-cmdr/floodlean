#!/usr/bin/env python3
"""Single-command local pre-PR QA/QC runner for FloodLean v2.2.

Usage:
  python scripts/pre_pr_check.py [--root DIR] [--base REF] [--live-dois]
                                 [--paper DIR ...] [--review-receipt JSON] [--skip-dco]

Checks run:
  1. scripts/leak_scan.py (0 hits across scanned text files)
  2. DCO 'Signed-off-by:' trailer check on non-merge commits ahead of origin/main (or --base)
  3. scripts/check_claim_map.py (for --paper dirs or discovered papers/*/CLAIM_MAP.md)
  4. scripts/verify_citations.py (--offline by default; --live when --live-dois passed)
  5. Optional adversarial review-receipt JSON validation (normalized cross-family check,
     fresh_context == true, explicit accepted verdict, reviewed_commit vs HEAD,
     open_blockers == 0, open_majors == 0; schema 2 additionally requires
     first_unjustified_step, cleared R-A..R-F failure-mode lanes, an agreeing R-0
     re-derivation with no counterexample, and no FALSELY-CLEARED control)
  6. Optional scripts/validate_registry.py --strict-docs (when registry/items and
     validate_registry.py are present; skipped cleanly in standalone 4-script copies)
"""

from __future__ import annotations

import argparse
import glob
import io
import json
import os
import re
import subprocess
import sys
from contextlib import redirect_stdout

SCRIPTS_DIR = os.path.dirname(os.path.abspath(__file__))
DEFAULT_ROOT = os.path.dirname(SCRIPTS_DIR)
if SCRIPTS_DIR not in sys.path:
    sys.path.insert(0, SCRIPTS_DIR)

import check_claim_map  # noqa: E402
import leak_scan        # noqa: E402
import verify_citations # noqa: E402

DCO_RE = re.compile(r"^Signed-off-by:\s+.+\s+<.+@.+>$", re.M)
COMMIT_SHA_RE = re.compile(r"^[0-9a-fA-F]{7,40}$")
ACCEPTED_VERDICTS = frozenset({
    "ACCEPT",
    "ACCEPT-FOR-PUSH",
    "ACCEPT-AS-TECHNICAL-NOTE-DRAFT",
})

# Review-receipt schema 2 (adversarial-referee SKILL.md section 4).
SUPPORTED_RECEIPT_SCHEMAS = (1, 2)
REVIEW_LANES = ("R-A", "R-B", "R-C", "R-D", "R-E", "R-F")
REDERIVATION_LANE = "R-0"
CONTROL_RESULTS_OK = frozenset({"FLAGGED", "NOT-CLEARED", "N/A"})
SATURATION_STATES = frozenset({"NOT_REACHED", "SATURATED_HANDOVER"})

_EXACT_FAMILY_ALIASES = (
    ("anthropic", ("anthropic", "claude", "sonnet", "opus", "haiku")),
    ("google", ("google", "gemini", "gemma")),
    ("openai", ("openai", "gpt", "codex", "chatgpt", "o1", "o3", "o4")),
    ("meta", ("meta", "llama")),
    ("mistral", ("mistral", "mixtral", "codestral")),
    ("deepseek", ("deepseek",)),
    ("xai", ("xai", "grok")),
    ("qwen", ("qwen", "alibaba")),
)
_PREFIX_FAMILY_ALIASES = (
    ("anthropic", ("anthropic", "claude")),
    ("google", ("google", "gemini", "gemma")),
    ("openai", ("openai", "gpt", "codex")),
    ("meta", ("llama",)),
    ("mistral", ("mistral", "mixtral")),
    ("deepseek", ("deepseek",)),
    ("qwen", ("qwen",)),
)


def canonical_model_family(value: str) -> str:
    """Normalize a model/provider family label to a canonical vendor token."""
    raw = value.strip().lower()
    if not raw:
        return ""
    tokens = [t for t in re.split(r"[^a-z0-9]+", raw) if t]
    if not tokens:
        return raw
    token_set = set(tokens)
    for canonical, aliases in _EXACT_FAMILY_ALIASES:
        if any(alias in token_set for alias in aliases):
            return canonical
    for canonical, prefixes in _PREFIX_FAMILY_ALIASES:
        if any(any(tok.startswith(pref) for pref in prefixes) for tok in tokens):
            return canonical
    return "-".join(tokens)


def check_dco(root: str, base_ref: str | None = None) -> tuple[str, str]:
    """Check every non-merge commit in <base>..HEAD carries a DCO Signed-off-by trailer.

    Returns (status, message) where status is 'PASS', 'SKIP', or 'FAIL'.
    """
    if not os.path.exists(os.path.join(root, ".git")):
        if base_ref:
            return "FAIL", "explicit --base %r requested, but %s is not a git checkout" % (base_ref, root)
        return "SKIP", "not a git checkout"

    candidates = [base_ref] if base_ref else ["origin/main", "main"]
    resolved_base = None
    for ref in candidates:
        r = subprocess.run(
            ["git", "-C", root, "rev-parse", "--verify", "--quiet", ref],
            capture_output=True, text=True,
        )
        if r.returncode == 0:
            resolved_base = ref
            break

    if not resolved_base:
        if base_ref:
            return "FAIL", "explicit --base ref %r could not be resolved" % base_ref
        return "SKIP", "no base ref found (tried origin/main, main)"

    rev_list = subprocess.run(
        ["git", "-C", root, "rev-list", "--no-merges", "%s..HEAD" % resolved_base],
        capture_output=True, text=True,
    )
    if rev_list.returncode != 0:
        return "FAIL", "git rev-list failed: %s" % rev_list.stderr.strip()

    commits = [c.strip() for c in rev_list.stdout.splitlines() if c.strip()]
    if not commits:
        return "PASS", "0 non-merge commits ahead of %s (clean)" % resolved_base

    missing = []
    for sha in commits:
        msg = subprocess.run(
            ["git", "-C", root, "log", "-1", "--format=%B", sha],
            capture_output=True, text=True,
        ).stdout
        if not DCO_RE.search(msg):
            missing.append(sha[:10])
    if missing:
        return "FAIL", "missing 'Signed-off-by:' on commit(s): %s" % ", ".join(missing)
    return "PASS", "%d non-merge commit(s) ahead of %s carry DCO Signed-off-by" % (len(commits), resolved_base)


def _validate_controls_map(where: str, controls, errors: list[str]) -> None:
    if not isinstance(controls, dict):
        errors.append("%s 'controls' must be an object of control ID -> result" % where)
        return
    for cid, result in controls.items():
        norm = result.strip().upper() if isinstance(result, str) else None
        if norm is None or not (norm in CONTROL_RESULTS_OK or norm.startswith("N/A")):
            errors.append(
                "%s control %s result %r is not accepted (allowed: %s; FALSELY-CLEARED refutes the claim)"
                % (where, cid, result, ", ".join(sorted(CONTROL_RESULTS_OK)))
            )


def _validate_receipt_schema2(data: dict, errors: list[str]) -> None:
    """Schema-2 additions: failure-mode lanes, R-0 re-derivation, first unjustified step."""
    fus = data.get("first_unjustified_step")
    if not isinstance(fus, str) or not fus.strip():
        errors.append("schema 2: missing non-empty 'first_unjustified_step'")

    lanes = data.get("lanes")
    if not isinstance(lanes, dict):
        errors.append("schema 2: missing 'lanes' object (R-A..R-F failure-mode lanes + R-0)")
        lanes = {}
    unknown = sorted(k for k in lanes if k not in REVIEW_LANES and k != REDERIVATION_LANE)
    if unknown:
        errors.append("schema 2: unknown lane key(s) %s (allowed: %s, %s)"
                      % (", ".join(unknown), ", ".join(REVIEW_LANES), REDERIVATION_LANE))
    if isinstance(data.get("lanes"), dict):
        if "R-A" not in lanes:
            errors.append("schema 2: lane 'R-A' (spec fidelity) is required and never merged away")
        if REDERIVATION_LANE not in lanes:
            errors.append("schema 2: lane 'R-0' (independent re-derivation) is required")

    for lane in REVIEW_LANES:
        if lane not in lanes:
            continue
        entry = lanes[lane]
        if not isinstance(entry, dict):
            errors.append("schema 2: lane %s must be an object" % lane)
            continue
        verdict = entry.get("verdict")
        if not isinstance(verdict, str) or verdict.strip().upper() != "CLEAR":
            errors.append("schema 2: lane %s verdict must be 'CLEAR' (got %r)" % (lane, verdict))
        for key in ("open_blockers", "open_majors"):
            if key in entry and (type(entry[key]) is not int or entry[key] != 0):
                errors.append("schema 2: lane %s %s must be 0 (got %r)" % (lane, key, entry[key]))
        if "controls" in entry:
            _validate_controls_map("schema 2: lane %s" % lane, entry["controls"], errors)

    if REDERIVATION_LANE in lanes:
        r0 = lanes[REDERIVATION_LANE]
        if not isinstance(r0, dict):
            errors.append("schema 2: lane R-0 must be an object")
        else:
            if r0.get("rederived") is not True:
                errors.append("schema 2: R-0 'rederived' must be true (got %r)" % (r0.get("rederived"),))
            if r0.get("agrees") is not True:
                errors.append("schema 2: R-0 'agrees' must be true; disagreement is a BLOCKER (got %r)"
                              % (r0.get("agrees"),))
            if r0.get("negation_attempted") is not True:
                errors.append("schema 2: R-0 'negation_attempted' must be true (got %r)"
                              % (r0.get("negation_attempted"),))
            if r0.get("counterexample_found") is not False:
                errors.append("schema 2: R-0 'counterexample_found' must be false (got %r)"
                              % (r0.get("counterexample_found"),))
            if "controls" in r0:
                _validate_controls_map("schema 2: lane R-0", r0["controls"], errors)

    if "controls" in data:
        _validate_controls_map("schema 2: top-level", data["controls"], errors)
    rerun = data.get("controls_rerun")
    if rerun is not None and (not isinstance(rerun, list)
                              or not all(isinstance(c, str) and c.strip() for c in rerun)):
        errors.append("schema 2: 'controls_rerun' must be a list of control IDs")

    saturation = data.get("saturation")
    if saturation is not None and (not isinstance(saturation, str)
                                   or saturation.strip().upper() not in SATURATION_STATES):
        errors.append("schema 2: 'saturation' must be one of %s (got %r)"
                      % (", ".join(sorted(SATURATION_STATES)), saturation))
    for key in ("review_passes", "new_findings_last_pass"):
        if key in data and (type(data[key]) is not int or data[key] < 0):
            errors.append("schema 2: %r must be a non-negative integer (got %r)" % (key, data[key]))


def validate_review_receipt(
    path: str,
    root: str | None = None,
    base_ref: str | None = None,
) -> tuple[bool, list[str]]:
    """Validate cross-family adversarial review-receipt JSON."""
    errors: list[str] = []
    if not os.path.isfile(path):
        return False, ["review receipt not found: %s" % path]
    try:
        with open(path, "r", encoding="utf-8") as fh:
            data = json.load(fh)
    except (OSError, json.JSONDecodeError) as exc:
        return False, ["invalid review receipt JSON: %s" % exc]

    if not isinstance(data, dict):
        return False, ["review receipt must be a JSON object"]

    schema = data.get("schema", 1)
    if type(schema) is not int or schema not in SUPPORTED_RECEIPT_SCHEMAS:
        errors.append("unsupported receipt 'schema' %r (supported: %s)"
                      % (schema, ", ".join(str(v) for v in SUPPORTED_RECEIPT_SCHEMAS)))
    elif schema == 2:
        _validate_receipt_schema2(data, errors)

    builder = str(data.get("builder_family", "")).strip()
    reviewer = str(data.get("reviewer_family", "")).strip()
    if not builder:
        errors.append("missing non-empty 'builder_family'")
    if not reviewer:
        errors.append("missing non-empty 'reviewer_family'")
    if builder and reviewer:
        b_fam = canonical_model_family(builder)
        r_fam = canonical_model_family(reviewer)
        if b_fam == r_fam:
            errors.append(
                "cross-family violation: builder_family (%r -> %r) == reviewer_family (%r -> %r)"
                % (builder, b_fam, reviewer, r_fam)
            )

    blockers = data.get("open_blockers")
    majors = data.get("open_majors")
    if type(blockers) is not int or blockers != 0:
        errors.append("open_blockers must be 0 (got %r)" % (blockers,))
    if type(majors) is not int or majors != 0:
        errors.append("open_majors must be 0 (got %r)" % (majors,))

    if "fresh_context" not in data:
        errors.append("missing required 'fresh_context' (must be true)")
    elif data["fresh_context"] is not True:
        errors.append("fresh_context must be true (got %r)" % (data["fresh_context"],))

    raw_verdict = data.get("verdict")
    if not isinstance(raw_verdict, str) or not raw_verdict.strip():
        errors.append(
            "missing required 'verdict' (must be one of %s)" % ", ".join(sorted(ACCEPTED_VERDICTS))
        )
    else:
        verdict_norm = raw_verdict.strip().upper()
        if verdict_norm not in ACCEPTED_VERDICTS:
            errors.append(
                "verdict must be an accepted value (%s), got %r"
                % (", ".join(sorted(ACCEPTED_VERDICTS)), raw_verdict)
            )

    raw_commit = data.get("reviewed_commit")
    if not isinstance(raw_commit, str) or not COMMIT_SHA_RE.fullmatch(raw_commit.strip()):
        errors.append("missing or invalid 'reviewed_commit' (expected 7-40 hex commit SHA)")
    elif root is not None and os.path.exists(os.path.join(root, ".git")):
        rc_lower = raw_commit.strip().lower()
        head_proc = subprocess.run(
            ["git", "-C", root, "rev-parse", "--verify", "--quiet", "HEAD"],
            capture_output=True, text=True,
        )
        if head_proc.returncode != 0 or not head_proc.stdout.strip():
            errors.append("cannot verify reviewed_commit: git HEAD could not be resolved")
        else:
            head_sha = head_proc.stdout.strip().lower()
            if not head_sha.startswith(rc_lower):
                if base_ref:
                    base_proc = subprocess.run(
                        ["git", "-C", root, "rev-parse", "--verify", "--quiet", base_ref],
                        capture_output=True, text=True,
                    )
                    if base_proc.returncode != 0:
                        errors.append(
                            "stale reviewed_commit %r does not match HEAD (%s) and --base %r could not be resolved"
                            % (raw_commit.strip(), head_sha[:12], base_ref)
                        )
                    else:
                        rl = subprocess.run(
                            ["git", "-C", root, "rev-list", "%s..HEAD" % base_ref],
                            capture_output=True, text=True,
                        )
                        pr_shas = [s.strip().lower() for s in rl.stdout.splitlines() if s.strip()]
                        if not any(s.startswith(rc_lower) for s in pr_shas):
                            errors.append(
                                "stale reviewed_commit %r is not HEAD (%s) and not in %s..HEAD"
                                % (raw_commit.strip(), head_sha[:12], base_ref)
                            )
                else:
                    errors.append(
                        "stale reviewed_commit %r does not match HEAD (%s)"
                        % (raw_commit.strip(), head_sha[:12])
                    )

    return (len(errors) == 0), errors


def discover_paper_dirs(root: str) -> list[str]:
    found = []
    for path in sorted(glob.glob(os.path.join(root, "papers", "*", "CLAIM_MAP.md"))):
        found.append(os.path.dirname(path))
    return found


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--root", default=DEFAULT_ROOT, help="repository root")
    parser.add_argument("--base", help="git base ref for DCO check (default: origin/main or main)")
    parser.add_argument("--live-dois", action="store_true",
                        help="run live Crossref/DataCite/arXiv DOI verification instead of --offline")
    parser.add_argument("--paper", action="append", default=[],
                        help="paper directory containing CLAIM_MAP.md & manuscript.md (repeatable)")
    parser.add_argument("--review-receipt", help="path to adversarial review-receipt JSON to validate")
    parser.add_argument("--skip-dco", action="store_true", help="skip git DCO check")
    args = parser.parse_args(argv)

    root = os.path.abspath(args.root)
    failures = 0

    # 1. Leak scan
    hits = leak_scan.scan_repo(root)
    if hits:
        failures += 1
        print("[FAIL] 1. leak_scan: %d hit(s)" % len(hits), file=sys.stderr)
        for rel, lineno, label in hits:
            loc = "%s:%d" % (rel, lineno) if lineno else rel
            print("       LEAK %s [%s]" % (loc, label), file=sys.stderr)
    else:
        print("[PASS] 1. leak_scan: 0 hits")

    # 2. DCO Signed-off-by check
    if args.skip_dco:
        print("[SKIP] 2. dco: skipped by --skip-dco")
    else:
        dco_status, dco_msg = check_dco(root, args.base)
        if dco_status == "PASS":
            print("[PASS] 2. dco: %s" % dco_msg)
        elif dco_status == "SKIP":
            print("[SKIP] 2. dco: %s" % dco_msg)
        else:
            failures += 1
            print("[FAIL] 2. dco: %s" % dco_msg, file=sys.stderr)

    # 3. CLAIM_MAP check
    paper_dirs = [os.path.abspath(p) if os.path.isabs(p) else os.path.join(root, p) for p in args.paper]
    if not paper_dirs:
        paper_dirs = discover_paper_dirs(root)
    if not paper_dirs:
        print("[SKIP] 3. claim_map: no papers/*/CLAIM_MAP.md found")
    else:
        cm_errors = []
        for pdir in paper_dirs:
            cm_path, ms_path = check_claim_map.resolve_paths(pdir)
            cm_errors.extend(check_claim_map.check_claim_map(cm_path, ms_path))
        if cm_errors:
            failures += 1
            print("[FAIL] 3. claim_map: %d error(s)" % len(cm_errors), file=sys.stderr)
            for err in cm_errors:
                print("       %s" % err, file=sys.stderr)
        else:
            print("[PASS] 3. claim_map: verified %d paper(s)" % len(paper_dirs))

    # 4. Citation check
    bib_files = []
    for pdir in paper_dirs:
        for bpath in sorted(glob.glob(os.path.join(pdir, "*.bib"))):
            if os.path.isfile(bpath):
                bib_files.append(os.path.abspath(bpath))
    for bpath in verify_citations.discover_bib_files(root):
        if bpath not in bib_files:
            bib_files.append(bpath)

    if not bib_files:
        print("[SKIP] 4. citations: 0 .bib files found")
    else:
        cache_dir = os.path.join(root, "registry", "citations")
        rows, problems = verify_citations.verify(
            bib_files, cache_dir, root, offline=not args.live_dois,
        )
        mode_label = "live" if args.live_dois else "offline"
        if problems:
            failures += 1
            print("[FAIL] 4. citations (%s): %d problem(s) across %d entries" % (
                mode_label, problems, len(rows)), file=sys.stderr)
            for key, rel, verdict, notes in rows:
                is_retracted = any(
                    n.startswith(("RETRACTION:", "WITHDRAWAL:", "REMOVAL:")) for n in notes
                )
                if verdict not in ("verified", "no-identifier", "offline-ok") or is_retracted:
                    print("       %s %s (%s): %s" % (verdict, key, rel, "; ".join(notes)), file=sys.stderr)
        else:
            no_id = sum(1 for _, _, v, _ in rows if v == "no-identifier")
            suffix = " (%d no-identifier, not fetched live)" % no_id if no_id else ""
            print("[PASS] 4. citations (%s): %d entries clean%s" % (mode_label, len(rows), suffix))

    # 5. Optional review-receipt check
    if not args.review_receipt:
        print("[SKIP] 5. review_receipt: none provided")
    else:
        receipt_path = args.review_receipt
        if not os.path.isabs(receipt_path) and not os.path.isfile(receipt_path):
            receipt_path = os.path.join(root, receipt_path)
        ok, errs = validate_review_receipt(receipt_path, root=root, base_ref=args.base)
        if ok:
            print("[PASS] 5. review_receipt: cross-family ACCEPT (0 blockers, 0 majors)")
        else:
            failures += 1
            print("[FAIL] 5. review_receipt: %d error(s)" % len(errs), file=sys.stderr)
            for err in errs:
                print("       %s" % err, file=sys.stderr)

    # 6. Optional registry check (runs when registry/items and validate_registry.py exist)
    reg_items_dir = os.path.join(root, "registry", "items")
    if not os.path.isdir(reg_items_dir):
        print("[SKIP] 6. registry: no registry/items directory found")
    else:
        try:
            import validate_registry  # noqa: E402
        except ImportError:
            print("[SKIP] 6. registry: validate_registry.py not installed (standalone mode)")
        else:
            reg_out = io.StringIO()
            with redirect_stdout(reg_out):
                reg_rc = validate_registry.main(["--root", root, "--strict-docs", "--quiet"])
            summary_line = reg_out.getvalue().strip().splitlines()
            detail = summary_line[-1] if summary_line else "completed"
            if reg_rc == 0:
                print("[PASS] 6. registry: %s" % detail)
            else:
                failures += 1
                print("[FAIL] 6. registry: %s" % detail, file=sys.stderr)

    print("SUMMARY: %s (%d failed check(s))" % ("FAIL" if failures else "PASS", failures))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
