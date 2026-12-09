#!/usr/bin/env python3
"""Single-command local pre-PR QA/QC runner for FloodLean v2.0.

Usage:
  python scripts/pre_pr_check.py [--root DIR] [--base REF] [--live-dois]
                                 [--paper DIR ...] [--review-receipt JSON] [--skip-dco]

Checks run:
  1. scripts/leak_scan.py (0 hits)
  2. DCO 'Signed-off-by:' trailer check on commits ahead of origin/main (or --base)
  3. scripts/check_claim_map.py (for --paper dirs or discovered papers/*/CLAIM_MAP.md)
  4. scripts/verify_citations.py (--offline by default; --live when --live-dois passed)
  5. Optional adversarial review-receipt JSON validation (builder_family != reviewer_family,
     open_blockers == 0, open_majors == 0)
"""

from __future__ import annotations

import argparse
import glob
import json
import os
import re
import subprocess
import sys

SCRIPTS_DIR = os.path.dirname(os.path.abspath(__file__))
DEFAULT_ROOT = os.path.dirname(SCRIPTS_DIR)
if SCRIPTS_DIR not in sys.path:
    sys.path.insert(0, SCRIPTS_DIR)

import check_claim_map  # noqa: E402
import leak_scan        # noqa: E402
import verify_citations # noqa: E402

DCO_RE = re.compile(r"^Signed-off-by:\s+.+\s+<.+@.+>$", re.M)


def check_dco(root: str, base_ref: str | None = None) -> tuple[bool, str]:
    """Check every commit in <base>..HEAD carries a DCO Signed-off-by trailer."""
    if not os.path.exists(os.path.join(root, ".git")):
        return True, "not a git checkout (skipped)"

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
        return True, "no base ref found (skipped)"

    rev_list = subprocess.run(
        ["git", "-C", root, "rev-list", "%s..HEAD" % resolved_base],
        capture_output=True, text=True,
    )
    if rev_list.returncode != 0:
        return False, "git rev-list failed: %s" % rev_list.stderr.strip()

    commits = [c.strip() for c in rev_list.stdout.splitlines() if c.strip()]
    if not commits:
        return True, "0 commits ahead of %s (clean)" % resolved_base

    missing = []
    for sha in commits:
        msg = subprocess.run(
            ["git", "-C", root, "log", "-1", "--format=%B", sha],
            capture_output=True, text=True,
        ).stdout
        if not DCO_RE.search(msg):
            missing.append(sha[:10])
    if missing:
        return False, "missing 'Signed-off-by:' on commit(s): %s" % ", ".join(missing)
    return True, "%d commit(s) ahead of %s carry DCO Signed-off-by" % (len(commits), resolved_base)


def validate_review_receipt(path: str) -> tuple[bool, list[str]]:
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

    builder = str(data.get("builder_family", "")).strip()
    reviewer = str(data.get("reviewer_family", "")).strip()
    if not builder:
        errors.append("missing non-empty 'builder_family'")
    if not reviewer:
        errors.append("missing non-empty 'reviewer_family'")
    if builder and reviewer and builder.lower() == reviewer.lower():
        errors.append("cross-family violation: builder_family (%r) == reviewer_family (%r)" % (builder, reviewer))

    blockers = data.get("open_blockers")
    majors = data.get("open_majors")
    if type(blockers) is not int or blockers != 0:
        errors.append("open_blockers must be 0 (got %r)" % (blockers,))
    if type(majors) is not int or majors != 0:
        errors.append("open_majors must be 0 (got %r)" % (majors,))

    if "fresh_context" in data and data["fresh_context"] is not True:
        errors.append("fresh_context must be true (got %r)" % (data["fresh_context"],))

    if "verdict" in data and str(data["verdict"]).strip().upper() != "ACCEPT":
        errors.append("verdict must be 'ACCEPT' (got %r)" % (data["verdict"],))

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
        dco_ok, dco_msg = check_dco(root, args.base)
        if dco_ok:
            print("[PASS] 2. dco: %s" % dco_msg)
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
                if verdict not in ("verified", "no-identifier", "offline-ok"):
                    print("       %s %s (%s): %s" % (verdict, key, rel, "; ".join(notes)), file=sys.stderr)
        else:
            print("[PASS] 4. citations (%s): %d entries clean" % (mode_label, len(rows)))

    # 5. Optional review-receipt check
    if not args.review_receipt:
        print("[SKIP] 5. review_receipt: none provided")
    else:
        receipt_path = args.review_receipt
        if not os.path.isabs(receipt_path) and not os.path.isfile(receipt_path):
            receipt_path = os.path.join(root, receipt_path)
        ok, errs = validate_review_receipt(receipt_path)
        if ok:
            print("[PASS] 5. review_receipt: cross-family ACCEPT (0 blockers, 0 majors)")
        else:
            failures += 1
            print("[FAIL] 5. review_receipt: %d error(s)" % len(errs), file=sys.stderr)
            for err in errs:
                print("       %s" % err, file=sys.stderr)

    print("SUMMARY: %s (%d failed check(s))" % ("FAIL" if failures else "PASS", failures))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
