#!/usr/bin/env python3
"""Claim lint, public terminology guard, and status-drift check for hand-written pages.

Standard library only. Run through validate_registry.py (and the portal build).
"""

from __future__ import annotations

import html
import os
import re
import sys

# Script-dir bootstrap: sibling imports must work under `python -I -B` (isolated mode
# drops the script directory from sys.path).
_SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if _SCRIPT_DIR not in sys.path:
    sys.path.insert(0, _SCRIPT_DIR)

import registry_lib as lib

CLAIM_FILES = ("README.md", "CONTRIBUTING.md")
CLAIM_DIRS = (("docs", ".md"), ("domains", ".md"), ("portal/src", ".html"))
FORBIDDEN_ONLY = ("TASKS.md",)
# Status-drift pages: an optional TASKS.md tracker plus the real public root and domain READMEs
# (DF-M6: the check used to read only TASKS.md, which this repository does not have).
DRIFT_FILES = ("TASKS.md", "README.md")


def drift_files(root):
    """Repo-relative pages the status-drift check reads (existing files only)."""
    found = [rel for rel in DRIFT_FILES if os.path.isfile(os.path.join(root, rel))]
    domains_dir = os.path.join(root, "domains")
    if os.path.isdir(domains_dir):
        for name in sorted(os.listdir(domains_dir)):
            rel = "domains/%s/README.md" % name
            if os.path.isfile(os.path.join(root, rel)):
                found.append(rel)
    return found


def _gap(n):
    return r"(?:(?![.!?] )[^|]){0,%d}?" % n


def _rx(pattern):
    return re.compile(pattern, re.IGNORECASE)


_AMG = r"\b(?:AMG|algebraic multigrid|multigrid|two-grid)\b"
_FORMAL = r"\b(?:Lean|formali[sz]\w*|machine[- ]check\w*)"
_PTX_CHECK = r"\b(?:verif\w*|proof\w*|prov\w*|semantics)"

# Public terminology tokens assembled without repeating retired phrases verbatim.
_RETIRED_CERT_WORD = "cert" + "ified"
_RETIRED_REG_PHRASE = "regulatory" + r"\s+" + "solvers"
_RETIRED_ALLOWLIST = (
    _rx(r"\b" + "Cert" + "ified" + r"\s+Programs\s+and\s+Proofs\b"),
)

FORBIDDEN = (
    ("first AMG formalization in Lean (prior art exists)", (
        _rx(r"\bfirst\b" + _gap(80) + _AMG + _gap(80) + _FORMAL),
        _rx(r"\bfirst\b" + _gap(80) + _FORMAL + _gap(80) + _AMG),
    )),
    ("PTX verification priority claim (prior art exists)", (
        _rx(r"\b(?:first|novel|new)\b" + _gap(60) + r"\bPTX\b" + _gap(40) + _PTX_CHECK),
        _rx(r"\b(?:first|novel)\b" + _gap(60) + _PTX_CHECK + _gap(40) + r"\bPTX\b"),
        _rx(r"\bPTX\b" + _gap(20) + _PTX_CHECK + _gap(30) + r"\b(?:is|are) (?:novel|new)\b"),
    )),
    ("retired public overclaim: use 'KERNEL-VERIFIED (EXACT ARITHMETIC)' instead", (
        _rx(r"\b" + _RETIRED_CERT_WORD + r"\b"),
        _rx(r"\b" + _RETIRED_REG_PHRASE + r"\b"),
    )),
)

_CLAIM_NOUN = (r"\b(?:foundation|formali[sz]ation|formally|proof|theorem|result|solver|engine|"
               r"framework|library|implementation|verification|method|algorithm|open[- ]source|"
               r"machine[- ]checked)\b")

FLAGS = (
    ("first", _rx(r"\bfor the (?:very )?first time\b|\bfirst[- ]ever\b"), True),
    ("first", _rx(r"(?:\b(?:the|a|an|our|its)\s+|^\W*)first\b(?=" + _gap(90) + _CLAIM_NOUN + ")"), True),
    ("novel", _rx(r"(?<![\w-])novel(?![\w-])"), True),
    ("no prior work", _rx(r"\bno prior (?:work|art)\b(?![- ]search)"), False),
    ("state of the art", _rx(r"\bstate[- ]of[- ]the[- ]art\b"), True),
    ("breakthrough", _rx(r"\bbreakthroughs?\b"), True),
    ("provably", _rx(r"\bprovably\b"), True),
)

_NEGATED = _rx(r"\b(?:not|no|nothing|never|neither|without)\b[^.]{0,30}$")
_FORBIDDING = _rx(r"\b(?:never|not|no|do ?n[o']t)\b[^.]{0,20}\bclaim(?:ed|s|ing)?\b[^.]{0,30}$")
_NOVELTY_LINK = re.compile(r"registry/novelty/[a-z0-9-]+\.json")


def _read(path):
    try:
        with open(path, "rb") as handle:
            return handle.read().decode("utf-8", "replace").replace("\r\n", "\n")
    except OSError:
        return None


def _documents(root):
    """(repo-relative path, True if hype flags apply)."""
    found = [(name, True) for name in CLAIM_FILES]
    for folder, suffix in CLAIM_DIRS:
        base_dir = os.path.join(root, folder)
        if not os.path.isdir(base_dir):
            continue
        for base, dirs, names in os.walk(base_dir):
            dirs[:] = sorted(d for d in dirs if d not in (".lake", "build", "__pycache__"))
            found += [(os.path.relpath(os.path.join(base, n), root).replace(os.sep, "/"), True)
                      for n in names if n.endswith(suffix)]
    found += [(name, False) for name in FORBIDDEN_ONLY]
    return sorted(set(found))


def _plain(line, is_html):
    if is_html:
        line = html.unescape(re.sub(r"<[^>]*>", "", line))
    return line.replace("*", "").replace("`", "").replace("\u00a0", " ")


def scan_line(line, is_html=False):
    """(forbidden claim labels, flag labels) for one line of text."""
    text = _plain(line, is_html)
    scrubbed = text
    for allow_rx in _RETIRED_ALLOWLIST:
        scrubbed = allow_rx.sub("", scrubbed)
    forbidden = [label for label, patterns in FORBIDDEN
                 if any(not _FORBIDDING.search(scrubbed[:m.start()])
                        for p in patterns for m in p.finditer(scrubbed))]
    flags = []
    for label, pattern, negatable in FLAGS:
        if label not in flags and any(not (negatable and _NEGATED.search(text[:m.start()]))
                                      for m in pattern.finditer(text)):
            flags.append(label)
    return forbidden, flags


def check_claims(root, issues, strict=False):
    for rel, wants_flags in _documents(root):
        text = _read(os.path.join(root, rel))
        if text is None:
            continue
        for number, line in enumerate(text.split("\n"), 1):
            forbidden, flags = scan_line(line, rel.endswith(".html"))
            where = "%s:%d" % (rel, number)
            for label in forbidden:
                issues.error(where, "forbidden claim: " + label)
            if not (wants_flags and flags):
                continue
            if any(os.path.isfile(os.path.join(root, p)) for p in _NOVELTY_LINK.findall(line)):
                continue
            report = issues.error if strict else issues.warn
            report(where, "claim wording (%s) with no linked novelty record" % ", ".join(flags))


_ROW = re.compile(r"^\|\s*\*\*([A-Za-z0-9_-]+)\*\*[^|]*\|.*\|\s*$")
_REGISTRY_SAYS = _rx(r"\bregistry\b[^.|]{0,20}?\b(?:records|shows|derives)\b[^.|a-z]{0,6}"
                     r"(gate-passed-unsandboxed|kernel-verified|stale|leaf-proved)")
_GATE_STATES = {"gate-passed-unsandboxed", "kernel-verified", "stale"}


def _claimed(cell):
    low = cell.lower().replace("*", "").replace("`", "")
    out = set()
    if "gate-passed" in low:
        out.add("gate-passed-unsandboxed")
    if re.search(r"(?<!not )(?<!not yet )\bkernel-verified\b", low):
        out.add("kernel-verified")
    if re.search(r"\bleaf-proved\b", low):
        out.add("leaf-proved")
    if re.search(r"\bstale\b", low):
        out.add("stale")
    return out


def _agrees(claims, derived):
    if "stale" in claims:
        return derived == "stale"
    if claims & _GATE_STATES or derived in _GATE_STATES:
        return derived in claims
    return True


def check_drift(reg, issues, strict=False):
    pages = [(rel, _read(os.path.join(reg.root, rel))) for rel in drift_files(reg.root)]
    pages = [(rel, text) for rel, text in pages if text is not None]
    if not pages:
        return
    trees = lib.domain_tree_hashes(reg.root)
    lean = {item_id: lib.derive_item(reg, item_id, "9999-12-31T00:00:00Z", trees)["lean_status"]
            for item_id, item in reg.items.items() if item["kind"] == "thm"}
    report = issues.error if strict else issues.warn
    for rel, text in pages:
        for number, line in enumerate(text.split("\n"), 1):
            where = "%s:%d" % (rel, number)
            row = _ROW.match(line)
            if row:
                token = row.group(1).lower()
                matches = [i for i in lean if token in i]
                claims = _claimed(line.rstrip().rstrip("|").rsplit("|", 1)[-1])
                if len(matches) == 1 and not _agrees(claims, lean[matches[0]]):
                    report(where, "status drift: the cell says %s but the registry derives %r for %s"
                           % (", ".join(sorted(claims)) or "no gate status", lean[matches[0]],
                              matches[0]))
            for said in _REGISTRY_SAYS.findall(line.replace("*", "").replace("`", "")):
                if said.lower() not in lean.values():
                    report(where, "status drift: no theorem item currently derives %r" % said.lower())
