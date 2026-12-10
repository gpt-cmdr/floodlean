#!/usr/bin/env python3
"""Validate registry/ and review ledgers. Standard library only.

  python scripts/validate_registry.py                 full validation, claim lint, drift check
  python scripts/validate_registry.py --strict-docs   lint flags and status drift are errors
  python scripts/validate_registry.py --file EVENT    one event file (fast path)
"""

from __future__ import annotations

import argparse
import os
import sys
import time

# Script-dir bootstrap: sibling imports must work under `python -I -B` (isolated mode
# drops the script directory from sys.path).
_SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if _SCRIPT_DIR not in sys.path:
    sys.path.insert(0, _SCRIPT_DIR)

import lint_docs
import registry_lib as lib

DEFAULT_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def validate_event_file(path, root):
    """Check one event: schema, id and path match, item exists, limits, secrets."""
    issues = lib.Issues()
    full = os.path.abspath(path)
    name = os.path.basename(full)
    item = os.path.basename(os.path.dirname(full))
    events_dir = os.path.dirname(os.path.dirname(full))
    expected = os.path.join(os.path.abspath(root), "registry", "events")
    where = "registry/events/%s/%s" % (item, name)
    if os.path.normcase(events_dir) != os.path.normcase(expected) or not name.endswith(".json"):
        issues.error(path, "an event must be registry/events/<item-id>/<event-id>.json")
        return issues
    try:
        with open(full, "rb") as handle:
            data = handle.read(lib.SIZE_LIMITS["event"] + 1)
    except OSError as exc:
        issues.error(where, "cannot read: %s" % exc)
        return issues
    obj = lib._parse(data, where, "event", issues)
    if obj is None:
        return issues
    lib.validate_event(obj, where, issues, expect_item=item, expect_id=name[:-5])
    if obj.get("type") != "new-item" and lib.ID_RE.fullmatch(item):
        if not os.path.isfile(os.path.join(root, "registry", "items", item + ".json")):
            issues.error(where, "no such item: " + item)
    return issues


def report(issues, quiet=False):
    for line in issues.warnings:
        if not quiet:
            print("WARN  " + line)
    for line in issues.errors:
        print("ERROR " + line, file=sys.stderr)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--root", default=DEFAULT_ROOT, help="repository root")
    parser.add_argument("--file", help="validate a single event file")
    parser.add_argument("--quiet", action="store_true", help="hide warnings")
    parser.add_argument("--strict-docs", action="store_true",
                        help="fail on claim-lint flags and status drift")
    args = parser.parse_args(argv)

    start = time.perf_counter()
    if args.file:
        issues = validate_event_file(args.file, args.root)
        summary = "1 event file"
    else:
        reg = lib.load_registry(args.root)
        issues = reg.issues
        lint_docs.check_claims(args.root, issues, strict=args.strict_docs)
        lint_docs.check_drift(reg, issues, strict=args.strict_docs)
        summary = "%d items, %d events, %d receipts, %d citations, %d runs, %d ledgers, %d campaigns" % (
            len(reg.items), sum(map(len, reg.events.values())), len(reg.certificates),
            len(reg.citations), len(reg.runs),
            sum(1 for r in reg.ledgers.values() for x in r.values() if x is not None), reg.campaigns)
    report(issues, args.quiet)
    print("%s: %s; %d error(s), %d warning(s) in %.0f ms" % (
        "FAIL" if issues.errors else "OK", summary, len(issues.errors), len(issues.warnings),
        (time.perf_counter() - start) * 1000))
    return 1 if issues.errors else 0


if __name__ == "__main__":
    sys.exit(main())
