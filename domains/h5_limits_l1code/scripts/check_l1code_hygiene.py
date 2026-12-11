#!/usr/bin/env python3
"""`L1-code` hygiene checks for `domains/h5_limits_l1code` (stdlib only; run with `python -I -B`).

Checks (each failure is reported; exit 1 if any):
  (i)    no `F32` / `F64` / `Float` token in the machine-extracted files, the core model file or
         the Aeneas template, and no `f32` / `f64` type in `rust_src/src/limits.rs`
         (comments are stripped first);
  (ii)   no `sorry` / `admit` / `native_decide` / `axiom` in `Proof/`, `Witness/`, `Spec/` or
         `Extracted/` (comments stripped), and no `axiom` in `FunsExternal.lean`;
  (iii)  `FunsExternal.lean` defines, as `def`, exactly the names the machine-generated
         `spec/generated/FunsExternal_Template.lean` declares as `axiom`, with identical
         `@[rust_fun "..."]` patterns;
  (iv)   with `--axioms-from FILE` (or `--run-lake`): the `#print axioms` output of
         `spec/PrintAxioms.lean` lists EVERY `comparator.json` theorem, each depending on a
         subset of `[propext, Classical.choice, Quot.sound]`, and never on `sorryAx`, a
         template/Aeneas-emitted name or any other axiom; `spec/PrintAxioms.lean` names exactly
         the `comparator.json` theorems;
  (v)    `spec/SHA256SUMS.txt` is LF-only, every listed file matches, no listed file contains a
         CR byte, and the list covers the mandatory frozen set (toolchain pins, Rust source,
         extract lock, extracted Lean, template, Spec/, Challenge, comparator, headline list);
  (vi)   `spec/extract.lock` pins the same SHA-256 for the Rust sources and the extracted
         files as are on disk.
"""
from __future__ import annotations

import argparse
import glob
import hashlib
import json
import os
import re
import subprocess
import sys

PACK = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIB = "FloodLeanH5Limits"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MANDATORY_FROZEN = [
    "lean-toolchain",
    "lake-manifest.json",
    "lakefile.toml",
    "rust_src/src/limits.rs",
    "rust_src/src/lib.rs",
    "rust_src/Cargo.toml",
    "rust_src/Cargo.lock",
    "spec/extract.lock",
    "spec/generated/FunsExternal_Template.lean",
    "spec/PrintAxioms.lean",
    "spec/headline.txt",
    "comparator.json",
    "Challenge.lean",
    LIB + "/Extracted/Types.lean",
    LIB + "/Extracted/Funs.lean",
    LIB + "/Extracted/FunsExternal.lean",
]
FROZEN_GLOBS = [LIB + "/Spec/*.lean", "Challenge/*.lean"]


def rel(path: str) -> str:
    return os.path.relpath(path, PACK).replace(os.sep, "/")


def read(path: str) -> str:
    with open(path, "rb") as fh:
        return fh.read().decode("utf-8")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def strip_lean_comments(text: str) -> str:
    """Remove `--` line comments and nested `/- ... -/` block comments (keeps newlines) and
    string literals' contents are kept (attribute patterns live there)."""
    out, i, n, depth, in_str = [], 0, len(text), 0, False
    while i < n:
        c, c2 = text[i], text[i:i + 2]
        if in_str:
            out.append(c)
            if c == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
                continue
            if c == '"':
                in_str = False
            i += 1
        elif depth == 0 and c2 == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif c2 == "/-":
            depth += 1
            i += 2
        elif depth > 0 and c2 == "-/":
            depth -= 1
            i += 2
        elif depth > 0:
            if c == "\n":
                out.append("\n")
            i += 1
        else:
            if c == '"':
                in_str = True
            out.append(c)
            i += 1
    return "".join(out)


def strip_rust_comments(text: str) -> str:
    text = re.sub(r"/\*.*?\*/", "", text, flags=re.S)
    return "\n".join(line.split("//", 1)[0] for line in text.splitlines())


def lean_files(sub: str) -> list[str]:
    return sorted(glob.glob(os.path.join(PACK, *sub.split("/"), "**", "*.lean"), recursive=True))


def check_floats(errors: list[str]) -> None:
    targets = lean_files(LIB + "/Extracted") + [os.path.join(PACK, "spec", "generated",
                                                             "FunsExternal_Template.lean")]
    tok = re.compile(r"\b(F32|F64|Float|Float32|Float64)\b")
    for path in targets:
        for n, line in enumerate(strip_lean_comments(read(path)).splitlines(), 1):
            if tok.search(line):
                errors.append("(i) float token in %s:%d: %s" % (rel(path), n, line.strip()))
    rs = os.path.join(PACK, "rust_src", "src", "limits.rs")
    for n, line in enumerate(strip_rust_comments(read(rs)).splitlines(), 1):
        if re.search(r"\bf(32|64)\b", line):
            errors.append("(i) float type in %s:%d: %s" % (rel(rs), n, line.strip()))


def strip_lean_strings(line: str) -> str:
    return re.sub(r'"(?:\\.|[^"\\])*"', '""', line)


def check_banned(errors: list[str]) -> None:
    banned = re.compile(r"(^|[^A-Za-z0-9_.'])(sorry|admit|native_decide|bv_decide)([^A-Za-z0-9_']|$)")
    axiom_re = re.compile(
        r"(?:^|\s)(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe)\s+)*axiom\b"
    )
    for sub in ("Proof", "Witness", "Spec", "Extracted"):
        files = lean_files(LIB + "/" + sub)
        if sub in ("Proof", "Witness", "Spec", "Extracted") and not files:
            errors.append("(ii) no .lean files under %s/%s" % (LIB, sub))
        for path in files:
            for n, line in enumerate(strip_lean_comments(read(path)).splitlines(), 1):
                code_line = strip_lean_strings(line)
                if banned.search(code_line):
                    errors.append("(ii) banned token in %s:%d: %s" % (rel(path), n, line.strip()))
                if axiom_re.search(code_line):
                    errors.append("(ii) axiom declaration in %s:%d: %s" % (rel(path), n, line.strip()))
    sol = os.path.join(PACK, "Solution.lean")
    if os.path.exists(sol):
        for n, line in enumerate(strip_lean_comments(read(sol)).splitlines(), 1):
            code_line = strip_lean_strings(line)
            if banned.search(code_line) or axiom_re.search(code_line):
                errors.append("(ii) banned construct in Solution.lean:%d" % n)


DECL_RE = re.compile(r'@\[rust_fun\s+"([^"]+)"\]\s*(axiom|def)\s+([A-Za-z_][A-Za-z0-9_.\']*)', re.S)


def template_names() -> dict[str, str]:
    text = strip_lean_comments(read(os.path.join(PACK, "spec", "generated", "FunsExternal_Template.lean")))
    return {name: pat for pat, kind, name in DECL_RE.findall(text) if kind == "axiom"}


def check_funs_external(errors: list[str]) -> None:
    tmpl = template_names()
    text = strip_lean_comments(read(os.path.join(PACK, LIB, "Extracted", "FunsExternal.lean")))
    defs = {}
    for pat, kind, name in DECL_RE.findall(text):
        if kind != "def":
            errors.append("(iii) FunsExternal.lean declares %s as %s, not def" % (name, kind))
        defs[name] = pat
    if not tmpl:
        errors.append("(iii) template declares no axioms (unexpected; re-check the extraction)")
    for name, pat in sorted(tmpl.items()):
        if name not in defs:
            errors.append("(iii) template axiom %s has no definition in FunsExternal.lean" % name)
        elif defs[name] != pat:
            errors.append("(iii) rust_fun pattern of %s differs from the template" % name)
    for name in sorted(set(defs) - set(tmpl)):
        errors.append("(iii) FunsExternal.lean defines %s, which the template does not declare" % name)


AX_LINE = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")
AX_NONE = re.compile(r"'([^']+)' does not depend on any axioms")


def comparator_names() -> list[str]:
    with open(os.path.join(PACK, "comparator.json"), "rb") as fh:
        data = json.loads(fh.read().decode("utf-8"))
    return list(data["theorem_names"])


def check_print_axioms_file(errors: list[str]) -> None:
    text = strip_lean_comments(read(os.path.join(PACK, "spec", "PrintAxioms.lean")))
    listed = re.findall(r"^\s*#print\s+axioms\s+(\S+)", text, flags=re.M)
    want = comparator_names()
    if sorted(listed) != sorted(want) or len(set(listed)) != len(listed):
        errors.append("(iv) spec/PrintAxioms.lean must name exactly the comparator.json theorems "
                      "(missing %r, extra %r)" % (sorted(set(want) - set(listed)), sorted(set(listed) - set(want))))


def check_axiom_log(errors: list[str], log: str) -> list[str]:
    seen: dict[str, list[str]] = {}
    for m in AX_LINE.finditer(log):
        seen[m.group(1)] = [a.strip() for a in m.group(2).split(",") if a.strip()]
    for m in AX_NONE.finditer(log):
        seen[m.group(1)] = []
    forbidden = set(template_names()) | {"sorryAx"}
    report = []
    for name in comparator_names():
        if name not in seen:
            errors.append("(iv) #print axioms output has no line for %s" % name)
            continue
        axs = seen[name]
        bad = [a for a in axs if a not in ALLOWED_AXIOMS]
        hit = [a for a in axs if a in forbidden or a.split(".")[-1] in {f.split(".")[-1] for f in forbidden}]
        if bad or hit:
            errors.append("(iv) %s depends on non-allowlisted axioms %r" % (name, sorted(set(bad + hit))))
        report.append("%s: [%s]" % (name, ", ".join(axs)))
    if re.search(r"(^|\n)[^\n]*:\d+:\d+:\s*error:", log) or ("error" in log.lower() and not seen):
        errors.append("(iv) axiom log contains Lean error diagnostics")
    return report


def check_sha256sums(errors: list[str]) -> None:
    path = os.path.join(PACK, "spec", "SHA256SUMS.txt")
    with open(path, "rb") as fh:
        raw = fh.read()
    if b"\r" in raw:
        errors.append("(v) spec/SHA256SUMS.txt contains CR bytes (must be LF-only)")
    listed = {}
    for n, line in enumerate(raw.decode("utf-8").splitlines(), 1):
        if not line.strip():
            continue
        m = re.fullmatch(r"([0-9a-f]{64}) [ *](\S+)", line)
        if not m:
            errors.append("(v) malformed SHA256SUMS.txt line %d: %r" % (n, line))
            continue
        listed[m.group(2)] = m.group(1)
    for name, want in sorted(listed.items()):
        fpath = os.path.join(PACK, *name.split("/"))
        if not os.path.isfile(fpath):
            errors.append("(v) %s listed in SHA256SUMS.txt is missing" % name)
            continue
        with open(fpath, "rb") as fh:
            data = fh.read()
        if b"\r" in data:
            errors.append("(v) %s contains CR bytes (check .gitattributes / core.autocrlf)" % name)
        if sha256_bytes(data) != want:
            errors.append("(v) %s does not match spec/SHA256SUMS.txt" % name)
    required = list(MANDATORY_FROZEN)
    for g in FROZEN_GLOBS:
        required += [rel(p) for p in sorted(glob.glob(os.path.join(PACK, *g.split("/"))))]
    for name in required:
        if name not in listed:
            errors.append("(v) mandatory frozen file %s is not in spec/SHA256SUMS.txt" % name)


def check_extract_lock(errors: list[str]) -> None:
    with open(os.path.join(PACK, "spec", "extract.lock"), "rb") as fh:
        lock = json.loads(fh.read().decode("utf-8"))
    for name, want in lock["source"]["files"].items():
        with open(os.path.join(PACK, *name.split("/")), "rb") as fh:
            if sha256_bytes(fh.read()) != want:
                errors.append("(vi) %s does not match spec/extract.lock" % name)
    for _gen, spec in lock["outputs"]["lean"].items():
        with open(os.path.join(PACK, *spec["committed"].split("/")), "rb") as fh:
            if sha256_bytes(fh.read()) != spec["sha256"]:
                errors.append("(vi) %s does not match spec/extract.lock" % spec["committed"])


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="L1-code hygiene checks for domains/h5_limits_l1code")
    ap.add_argument("--axioms-from", help="file holding the output of `lake env lean spec/PrintAxioms.lean`")
    ap.add_argument("--run-lake", action="store_true",
                    help="run `lake env lean spec/PrintAxioms.lean` in the pack (needs a built pack)")
    args = ap.parse_args(argv)

    errors: list[str] = []
    check_floats(errors)
    check_banned(errors)
    check_funs_external(errors)
    check_print_axioms_file(errors)
    check_sha256sums(errors)
    check_extract_lock(errors)

    report: list[str] = []
    log = None
    if args.axioms_from:
        with open(args.axioms_from, "rb") as fh:
            log = fh.read().decode("utf-8", "replace")
    elif args.run_lake:
        r = subprocess.run(["lake", "env", "lean", "spec/PrintAxioms.lean"], cwd=PACK,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = r.stdout.decode("utf-8", "replace")
        if r.returncode != 0:
            errors.append("(iv) `lake env lean spec/PrintAxioms.lean` exited %d:\n%s" % (r.returncode, log))
    if log is not None:
        report = check_axiom_log(errors, log)

    for line in report:
        print("axioms  " + line)
    checks = "i-vi" if log is not None else "i-iii, v, vi (pass --axioms-from or --run-lake for iv)"
    if errors:
        for e in errors:
            print("FAIL " + e, file=sys.stderr)
        print("check_l1code_hygiene: %d failure(s)" % len(errors), file=sys.stderr)
        return 1
    print("check_l1code_hygiene: PASS (%s)" % checks)
    return 0


if __name__ == "__main__":
    sys.exit(main())
