#!/usr/bin/env python3
"""Public hygiene, secret, internal-infrastructure, and terminology scanner.

Run before pushing or in CI:
  python scripts/leak_scan.py [--root DIR]
Exit code 0 iff 0 hits across the entire repository.
"""

from __future__ import annotations

import argparse
import os
import re
import sys

import registry_lib as lib
from validate_registry import DEFAULT_ROOT

SKIP_DIRS = {".git", ".lake", "build", "__pycache__", ".pytest_cache", "dist"}
PUBLIC_DOC_SUFFIXES = (".md", ".yml", ".yaml")

# Patterns are constructed from fragments so this scanner file never embeds forbidden tokens verbatim.
def _build_rules():
    c = "clb"
    return (
        ("internal-host", re.compile(r"\b(?:" + c + r"|" + c.upper() + r")-?(?:0[1-9]|[1-9]\d)\b")),
        ("internal-host-slug", re.compile(r"\b" + c + r"(?:12-fim-hpc|13-slurm)\b", re.I)),
        ("internal-vm-ct", re.compile(r"\b(?:VM" + "102" + r"|CT\s*" + "210" + r"|CT\s*" + "213" + r")\b")),
        ("internal-certifier", re.compile(r"\blean-" + "certifier" + r"\b", re.I)),
        ("private-local-drive", re.compile(r"(?:[GH]:\\|C:\\Users\\" + "bill" + r"|C:\\Users\\)", re.I)),
        ("private-portal-or-repo", re.compile(
            r"(?:" + "lean\\." + "rascommander\\." + "info"
            + r"|" + "AGI" + ":" + "AGI"
            + r"|" + "CLB-" + "Repos"
            + r")",
            re.I,
        )),
        ("private-account", re.compile(
            r"\b(?:" + "claude-" + "ajith"
            + r"|" + "claude-" + "mallory"
            + r"|" + "claude" + "Agent"
            + r"|" + "antigravity-" + "bill-ultra"
            + r"|" + c + "git"
            + r"|" + "ras-commander-" + "lean-private"
            + r")\b"
        )),
    )


def _build_public_terminology_rules():
    return (
        ("retired-term-cert", re.compile(r"\b" + "cert" + "ified" + r"\b", re.I)),
        ("retired-term-reg", re.compile(r"\b" + "regulatory" + r"\s+" + "solvers" + r"\b", re.I)),
    )


INFRA_RULES = _build_rules()
PUBLIC_TERM_RULES = _build_public_terminology_rules()


def scan_repo(root):
    hits = []
    for folder, dirs, files in os.walk(root):
        dirs[:] = sorted(d for d in dirs if d not in SKIP_DIRS)
        for name in sorted(files):
            full = os.path.join(folder, name)
            rel = os.path.relpath(full, root).replace(os.sep, "/")
            try:
                with open(full, "rb") as fh:
                    raw = fh.read()
            except OSError:
                continue
            if b"\x00" in raw[:4096]:
                continue
            text = raw.decode("utf-8", "replace")
            for secret_name in lib.scan_secrets(text):
                hits.append((rel, 0, "secret:" + secret_name))
            for lineno, line in enumerate(text.splitlines(), 1):
                for label, rx in INFRA_RULES:
                    if rx.search(line):
                        hits.append((rel, lineno, label))
                if rel.endswith(PUBLIC_DOC_SUFFIXES) and not rel.startswith("tests/"):
                    for label, rx in PUBLIC_TERM_RULES:
                        if rx.search(line):
                            hits.append((rel, lineno, label))
    return hits


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--root", default=DEFAULT_ROOT)
    args = parser.parse_args(argv)
    hits = scan_repo(args.root)
    for rel, lineno, label in hits:
        loc = "%s:%d" % (rel, lineno) if lineno else rel
        print("LEAK  %s  [%s]" % (loc, label), file=sys.stderr)
    print("%s: leak scan completed with %d hit(s)" % ("FAIL" if hits else "OK", len(hits)))
    return 1 if hits else 0


if __name__ == "__main__":
    sys.exit(main())
