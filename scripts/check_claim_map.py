#!/usr/bin/env python3
"""Validate CLAIM_MAP.md line references, heading anchors, scope table, and retired-term hygiene.

Usage:
  python scripts/check_claim_map.py papers/<slug>
  python scripts/check_claim_map.py papers/<slug>/CLAIM_MAP.md [--manuscript papers/<slug>/manuscript.md]

Standard library only. Zero internal path dependencies.
"""

from __future__ import annotations

import argparse
import os
import re
import sys

LINE_REF_RE = re.compile(r"\bL(\d+)(?:\s*[-–]\s*L?(\d+))?\b")
ANCHOR_REF_RE = re.compile(r"(?:manuscript\.md)?#([a-z0-9][a-z0-9-]*)")
HEADING_RE = re.compile(r"^\s{0,3}#{1,6}\s+(.+?)\s*#*\s*$")

# Constructed from fragments so this script never embeds retired tokens verbatim.
RETIRED_RULES = (
    ("retired-endorsement-term", re.compile(r"\b" + "cert" + "ified" + r"\b", re.I)),
    ("retired-regulatory-phrase", re.compile(r"\b" + "regulatory" + r"\s+" + "solvers" + r"\b", re.I)),
)


def heading_to_slug(text: str) -> str:
    """GitHub-style Markdown heading slug."""
    cleaned = re.sub(r"`([^`]*)`", r"\1", text)
    cleaned = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", cleaned)
    cleaned = re.sub(r"[^a-zA-Z0-9\s-]", "", cleaned).strip().lower()
    return re.sub(r"[\s]+", "-", cleaned)


def extract_anchors(manuscript_text: str) -> set[str]:
    anchors = set()
    counts: dict[str, int] = {}
    in_fence = False
    for line in manuscript_text.splitlines():
        if line.strip().startswith("```"):
            in_fence = not in_fence
            continue
        if in_fence:
            continue
        match = HEADING_RE.match(line)
        if not match:
            continue
        base = heading_to_slug(match.group(1))
        if not base:
            continue
        idx = counts.get(base, 0)
        counts[base] = idx + 1
        anchors.add(base if idx == 0 else "%s-%d" % (base, idx))
    return anchors


def check_claim_map(claim_map_path: str, manuscript_path: str) -> list[str]:
    """Return list of human-readable error strings (empty list means PASS)."""
    errors: list[str] = []
    if not os.path.isfile(claim_map_path):
        return ["missing CLAIM_MAP file: %s" % claim_map_path]
    if not os.path.isfile(manuscript_path):
        return ["missing manuscript file: %s" % manuscript_path]

    with open(claim_map_path, "r", encoding="utf-8", errors="replace") as fh:
        claim_text = fh.read()
    with open(manuscript_path, "r", encoding="utf-8", errors="replace") as fh:
        manuscript_text = fh.read()

    ms_lines = manuscript_text.splitlines()
    total_lines = len(ms_lines)
    anchors = extract_anchors(manuscript_text)

    if total_lines == 0:
        errors.append("manuscript is empty: %s" % manuscript_path)

    # Check mandatory "What Lean Does NOT Prove" section in manuscript
    if not re.search(r"what\s+lean\s+does\s+not\s+prove", manuscript_text, re.I):
        errors.append("manuscript missing mandatory 'What Lean Does NOT Prove' section: %s" % manuscript_path)

    # Check retired status words in both files
    for label_file, content in ((claim_map_path, claim_text), (manuscript_path, manuscript_text)):
        for lineno, line in enumerate(content.splitlines(), 1):
            for rule_name, rx in RETIRED_RULES:
                if rx.search(line):
                    errors.append("%s:%d: forbidden retired terminology (%s)" % (label_file, lineno, rule_name))

    # Validate every line reference and heading anchor in CLAIM_MAP.md
    refs_checked = 0
    for lineno, line in enumerate(claim_text.splitlines(), 1):
        for match in LINE_REF_RE.finditer(line):
            start = int(match.group(1))
            end = int(match.group(2)) if match.group(2) else start
            refs_checked += 1
            if start < 1 or end < 1:
                errors.append("%s:%d: invalid line reference %s (must be >= 1)" % (
                    claim_map_path, lineno, match.group(0)))
            elif start > end:
                errors.append("%s:%d: reversed line range %s" % (
                    claim_map_path, lineno, match.group(0)))
            elif end > total_lines:
                errors.append("%s:%d: line reference %s exceeds manuscript length (%d lines)" % (
                    claim_map_path, lineno, match.group(0), total_lines))

        # Check explicit Markdown anchors pointing to manuscript sections
        for match in re.finditer(r"(?:\(|`)(?:manuscript\.md)?#([a-z0-9][a-z0-9-]*)(?:\)|`)", line):
            slug = match.group(1)
            refs_checked += 1
            if slug not in anchors:
                errors.append("%s:%d: anchor #%s not found in %s" % (
                    claim_map_path, lineno, slug, os.path.basename(manuscript_path)))

    if refs_checked == 0:
        errors.append("%s: no manuscript line references (e.g. L10-L20) or #anchors found" % claim_map_path)

    return errors


def resolve_paths(target: str, manuscript_override: str | None = None) -> tuple[str, str]:
    if os.path.isdir(target):
        claim_map = os.path.join(target, "CLAIM_MAP.md")
        manuscript = manuscript_override or os.path.join(target, "manuscript.md")
    else:
        claim_map = target
        manuscript = manuscript_override or os.path.join(os.path.dirname(os.path.abspath(target)), "manuscript.md")
    return claim_map, manuscript


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("target", help="paper directory containing CLAIM_MAP.md + manuscript.md, or path to CLAIM_MAP.md")
    parser.add_argument("--manuscript", help="explicit path to manuscript.md")
    args = parser.parse_args(argv)

    claim_map, manuscript = resolve_paths(args.target, args.manuscript)
    errors = check_claim_map(claim_map, manuscript)
    for err in errors:
        print("ERROR %s" % err, file=sys.stderr)
    if errors:
        print("FAIL: claim map check failed with %d error(s)" % len(errors))
        return 1
    print("OK: claim map verified (%s -> %s)" % (claim_map, manuscript))
    return 0


if __name__ == "__main__":
    sys.exit(main())
