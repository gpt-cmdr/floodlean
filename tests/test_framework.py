"""Fast pure-Python unit tests for the FloodLean v2.0 portable framework.

Run with:
  python -m unittest discover -s tests -p "test_framework.py" -v
  python -m unittest discover -s tests -v
"""

from __future__ import annotations

import glob
import io
import json
import os
import re
import shutil
import sys
import tempfile
import textwrap
import unittest
from contextlib import redirect_stderr, redirect_stdout

sys.dont_write_bytecode = True
REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCRIPTS = os.path.join(REPO, "scripts")
if SCRIPTS not in sys.path:
    sys.path.insert(0, SCRIPTS)

import check_claim_map   # noqa: E402
import leak_scan         # noqa: E402
import pre_pr_check      # noqa: E402
import verify_citations  # noqa: E402

EXPECTED_SKILLS = (
    "stage0-triage",
    "lean-formalize-and-gate",
    "empirical-diff-probe",
    "adversarial-referee",
    "paper-claim-map-and-pdf",
    "upstream-pr-etiquette",
)


def _write(path: str, text: str) -> None:
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)


def _parse_frontmatter(path: str) -> dict[str, str]:
    with open(path, "r", encoding="utf-8") as fh:
        text = fh.read()
    match = re.match(r"^---\r?\n(.*?)\r?\n---\r?\n", text, re.S)
    if not match:
        return {}
    out: dict[str, str] = {}
    for line in match.group(1).splitlines():
        if ":" in line:
            k, v = line.split(":", 1)
            out[k.strip()] = v.strip().strip("\"'")
    return out


class FrameworkStructureTests(unittest.TestCase):
    def test_agent_discovery_files_and_pointers(self):
        agents_path = os.path.join(REPO, "AGENTS.md")
        self.assertTrue(os.path.isfile(agents_path), "AGENTS.md missing")
        with open(agents_path, encoding="utf-8") as fh:
            agents_text = fh.read()
        for token in (
            "Track 1", "Track 2", "Track 3",
            "L1", "L2", "L3", "L4",
            "KERNEL-VERIFIED (EXACT ARITHMETIC)",
            "Neon", "Fable", "Signed-off-by:",
            "scripts/pre_pr_check.py",
            "bash gate/gate.sh --domain domains/swmm",
        ):
            self.assertIn(token, agents_text)

        for stub in ("CLAUDE.md", "GEMINI.md"):
            stub_path = os.path.join(REPO, stub)
            self.assertTrue(os.path.isfile(stub_path), f"{stub} missing")
            with open(stub_path, encoding="utf-8") as fh:
                stub_text = fh.read()
            self.assertIn("AGENTS.md", stub_text)
            self.assertIn(".agents/skills/", stub_text)
            self.assertLessEqual(len(stub_text.splitlines()), 20, f"{stub} should remain a thin pointer stub")

        for doc in (
            "QUICKSTART_FOR_AGENTS.md",
            "METHODOLOGY.md",
            os.path.join(".agents", "skills", "lean-formalize-and-gate", "SKILL.md"),
        ):
            with open(os.path.join(REPO, doc), encoding="utf-8") as fh:
                self.assertIn("bash gate/gate.sh --domain domains/swmm", fh.read(), f"Missing exact gate CLI in {doc}")

    def test_six_canonical_skills_exist_with_valid_frontmatter(self):
        skills_root = os.path.join(REPO, ".agents", "skills")
        for skill in EXPECTED_SKILLS:
            skill_file = os.path.join(skills_root, skill, "SKILL.md")
            self.assertTrue(os.path.isfile(skill_file), f"Missing skill: {skill}")
            fm = _parse_frontmatter(skill_file)
            self.assertEqual(fm.get("name"), skill, f"Frontmatter name mismatch in {skill}")
            self.assertTrue(len(fm.get("description", "")) >= 20, f"Frontmatter description too short in {skill}")

    def test_core_docs_and_dual_license_exist(self):
        for name in ("QUICKSTART_FOR_AGENTS.md", "ATTRIBUTION.md", "METHODOLOGY.md", "LICENSE", "LICENSE-DOCS"):
            self.assertTrue(os.path.isfile(os.path.join(REPO, name)), f"Missing {name}")


class LeakScanTests(unittest.TestCase):
    def test_live_repo_has_zero_leaks(self):
        self.assertEqual(leak_scan.scan_repo(REPO), [])

    def test_detects_internal_infra_and_retired_terms(self):
        tmp = tempfile.mkdtemp(prefix="floodlean-leak-")
        self.addCleanup(shutil.rmtree, tmp, True)
        _write(os.path.join(tmp, "ok.md"), "# Clean\n\nKERNEL-VERIFIED (EXACT ARITHMETIC).\n")
        self.assertEqual(leak_scan.scan_repo(tmp), [])

        # Construct forbidden tokens from fragments so this test file stays clean.
        bad_hosts = ("CLB" + "12", "CLB" + "15", "CLB" + "-08")
        bad_drive = "G" + ":\\scratch"
        bad_portal = "lean." + "rascommander." + "info"
        bad_cred = "AGI" + ":" + "AGI"
        bad_term = "cert" + "ified"
        bad_reg = "Regulatory " + "Solvers"
        _write(
            os.path.join(tmp, "bad.md"),
            f"Ran on {' '.join(bad_hosts)} at {bad_drive} via {bad_portal} ({bad_cred}) "
            f"and {bad_term} {bad_reg}.\n",
        )
        hits = leak_scan.scan_repo(tmp)
        labels = {label for _, _, label in hits}
        self.assertIn("internal-host", labels)
        self.assertIn("private-local-drive", labels)
        self.assertIn("private-portal-or-repo", labels)
        self.assertIn("retired-term-cert", labels)
        self.assertIn("retired-term-reg", labels)
        # Ensure all 3 internal host variants triggered internal-host
        host_hits = [h for h in hits if h[2] == "internal-host"]
        self.assertGreaterEqual(len(host_hits), 1)
        for host in bad_hosts:
            host_tmp = tempfile.mkdtemp(prefix="floodlean-host-")
            self.addCleanup(shutil.rmtree, host_tmp, True)
            _write(os.path.join(host_tmp, "h.md"), f"Host: {host}\n")
            self.assertTrue(
                any(lbl == "internal-host" for _, _, lbl in leak_scan.scan_repo(host_tmp)),
                f"Failed to detect internal host variant: {host}",
            )


class WorkflowSyntaxTests(unittest.TestCase):
    def test_github_workflows_parse_and_embedded_python_compiles(self):
        wf_dir = os.path.join(REPO, ".github", "workflows")
        wf_files = sorted(glob.glob(os.path.join(wf_dir, "*.yml")) + glob.glob(os.path.join(wf_dir, "*.yaml")))
        self.assertTrue(wf_files, "No GitHub Actions workflow files found")

        try:
            import yaml  # type: ignore
        except ImportError:
            yaml = None

        heredoc_re = re.compile(
            r"python3?\b[^\n]*<<['\"]?([A-Za-z_][A-Za-z0-9_]*)['\"]?\r?\n(.*?)\r?\n[ \t]*\1(?:\r?\n|$)",
            re.S,
        )

        for wf_path in wf_files:
            rel = os.path.relpath(wf_path, REPO).replace(os.sep, "/")
            with open(wf_path, "r", encoding="utf-8") as fh:
                content = fh.read()

            # 1. Catch zero-indented stray closing quotes that break YAML block scalars
            for lineno, line in enumerate(content.splitlines(), 1):
                self.assertFalse(
                    re.match(r'^["\']\)', line),
                    f"{rel}:{lineno}: broken unescaped multiline string at column 0: {line!r}",
                )

            # 2. Full YAML parse when PyYAML is available
            if yaml is not None:
                parsed = yaml.safe_load(content)
                self.assertIsInstance(parsed, dict, f"{rel}: workflow root must be a YAML mapping")
                self.assertIn("jobs", parsed, f"{rel}: workflow missing 'jobs'")

            # 3. Compile every embedded Python heredoc block
            for idx, match in enumerate(heredoc_re.finditer(content), 1):
                py_code = textwrap.dedent(match.group(2))
                try:
                    compile(py_code, f"{rel}#python-block-{idx}", "exec")
                except SyntaxError as exc:
                    self.fail(f"{rel} embedded Python block #{idx} failed to compile: {exc}")


class VerifyCitationsTests(unittest.TestCase):
    def test_offline_syntax_duplicate_and_malformed_doi(self):
        tmp = tempfile.mkdtemp(prefix="floodlean-bib-")
        self.addCleanup(shutil.rmtree, tmp, True)

        good_bib = os.path.join(tmp, "good.bib")
        _write(
            good_bib,
            "@article{roache2002,\n"
            "  author={Roache, P. J.},\n"
            "  title={Code Verification by the Method of Manufactured Solutions},\n"
            "  year={2002},\n"
            "  doi={10.1115/1.1436090}\n"
            "}\n"
            "@misc{floatlib2026,\n"
            "  author={Author, A.},\n"
            "  title={FloatLib},\n"
            "  year={2026},\n"
            "  eprint={2609.19352}\n"
            "}\n",
        )
        rows, problems = verify_citations.verify([good_bib], None, tmp, offline=True)
        self.assertEqual(problems, 0)
        self.assertEqual(len(rows), 2)

        dup_bib = os.path.join(tmp, "dup.bib")
        _write(
            dup_bib,
            "@article{same2025, author={A}, title={One}, year={2025}, doi={10.1234/abc}}\n"
            "@article{same2025, author={A}, title={One}, year={2025}, doi={10.1234/abc}}\n",
        )
        rows_dup, problems_dup = verify_citations.verify([dup_bib], None, tmp, offline=True)
        self.assertGreater(problems_dup, 0)
        self.assertTrue(any(v == "duplicate" for _, _, v, _ in rows_dup))

        bad_doi_bib = os.path.join(tmp, "bad_doi.bib")
        _write(
            bad_doi_bib,
            "@article{bad2025, author={B}, title={Broken}, year={2025}, doi={not-a-doi}}\n",
        )
        rows_bad, problems_bad = verify_citations.verify([bad_doi_bib], None, tmp, offline=True)
        self.assertEqual(problems_bad, 1)
        self.assertEqual(rows_bad[0][2], "syntax-error")

    def test_mocked_live_crossref_and_arxiv(self):
        tmp = tempfile.mkdtemp(prefix="floodlean-bib-live-")
        self.addCleanup(shutil.rmtree, tmp, True)
        bib = os.path.join(tmp, "refs.bib")
        _write(
            bib,
            "@article{gooddoi, author={Roache, P.}, title={Exact Code Verification}, year={2002}, doi={10.1115/1.1436090}}\n"
            "@misc{goodarxiv, author={Doe, Jane}, title={FloatLib Proof Kit}, year={2026}, eprint={2609.19352}}\n"
            "@article{baddoi, author={Nobody, N.}, title={Missing Work}, year={2025}, doi={10.9999/does-not-exist}}\n",
        )

        def fake_fetch(url: str):
            if "api.crossref.org/works/10.1115/1.1436090" in url:
                return 200, json.dumps({"message": {
                    "title": ["Exact Code Verification"],
                    "author": [{"family": "Roache", "sequence": "first"}],
                    "issued": {"date-parts": [[2002]]},
                }}).encode("utf-8")
            if "export.arxiv.org" in url:
                xml = (
                    '<?xml version="1.0" encoding="UTF-8"?>'
                    '<feed xmlns="http://www.w3.org/2005/Atom">'
                    '<entry>'
                    '<id>http://arxiv.org/abs/2609.19352v1</id>'
                    '<title>FloatLib Proof Kit</title>'
                    '<published>2026-09-20T00:00:00Z</published>'
                    '<updated>2026-09-20T00:00:00Z</updated>'
                    '<author><name>Jane Doe</name></author>'
                    '</entry></feed>'
                ).encode("utf-8")
                return 200, xml
            return 404, b""

        rows, problems = verify_citations.verify(
            [bib], os.path.join(tmp, "cache"), tmp, offline=False, fetch=fake_fetch, delay=0.0,
        )
        verdicts = {k: v for k, _, v, _ in rows}
        self.assertEqual(verdicts["gooddoi"], "verified")
        self.assertEqual(verdicts["goodarxiv"], "verified")
        self.assertEqual(verdicts["baddoi"], "unresolved")
        self.assertEqual(problems, 1)


class CheckClaimMapTests(unittest.TestCase):
    def test_valid_and_invalid_claim_maps(self):
        tmp = tempfile.mkdtemp(prefix="floodlean-cm-")
        self.addCleanup(shutil.rmtree, tmp, True)
        ms = os.path.join(tmp, "manuscript.md")
        cm = os.path.join(tmp, "CLAIM_MAP.md")

        _write(
            ms,
            "# Title\n\n"
            "## Methods\n\n"
            "Side-orifice blend is continuous on [0, D].\n\n"
            "## What Lean Does NOT Prove\n\n"
            "Floating-point rounding is tested empirically at L2.\n",
        )
        _write(
            cm,
            "# Claim Map\n\n"
            "| ID | Lines | Anchor |\n"
            "| --- | --- | --- |\n"
            "| C1 | L5 | [Methods](#methods) |\n"
            "| C2 | L7-L9 | `manuscript.md#what-lean-does-not-prove` |\n",
        )
        self.assertEqual(check_claim_map.check_claim_map(cm, ms), [])

        # Out-of-range line and bad anchor
        _write(cm, "| C1 | L1-L999 | [Bad](#missing-section) |\n")
        errs = check_claim_map.check_claim_map(cm, ms)
        self.assertTrue(any("exceeds manuscript length" in e for e in errs))
        self.assertTrue(any("#missing-section" in e for e in errs))

        # Missing "What Lean Does NOT Prove" section + retired word
        bad_word = "cert" + "ified"
        _write(ms, f"# Title\n\nThis solver is {bad_word}.\n")
        _write(cm, "| C1 | L3 |\n")
        errs2 = check_claim_map.check_claim_map(cm, ms)
        self.assertTrue(any("What Lean Does NOT Prove" in e for e in errs2))
        self.assertTrue(any("retired-endorsement-term" in e for e in errs2))


class PrePrCheckTests(unittest.TestCase):
    def test_review_receipt_validation_and_runner(self):
        tmp = tempfile.mkdtemp(prefix="floodlean-prepr-")
        self.addCleanup(shutil.rmtree, tmp, True)
        _write(os.path.join(tmp, "README.md"), "# Clean Demo\n")

        good_receipt = os.path.join(tmp, "good_receipt.json")
        _write(good_receipt, json.dumps({
            "schema": 1,
            "builder_family": "google-gemini",
            "reviewer_family": "anthropic-claude",
            "fresh_context": True,
            "verdict": "ACCEPT",
            "open_blockers": 0,
            "open_majors": 0,
        }))
        ok, errs = pre_pr_check.validate_review_receipt(good_receipt)
        self.assertTrue(ok, errs)

        same_family = os.path.join(tmp, "same_family.json")
        _write(same_family, json.dumps({
            "builder_family": "google-gemini",
            "reviewer_family": "Google-Gemini",
            "verdict": "ACCEPT",
            "open_blockers": 0,
            "open_majors": 0,
        }))
        ok2, errs2 = pre_pr_check.validate_review_receipt(same_family)
        self.assertFalse(ok2)
        self.assertTrue(any("cross-family violation" in e for e in errs2))

        open_major = os.path.join(tmp, "open_major.json")
        _write(open_major, json.dumps({
            "builder_family": "google-gemini",
            "reviewer_family": "anthropic-claude",
            "verdict": "ACCEPT",
            "open_blockers": 0,
            "open_majors": 1,
        }))
        ok3, errs3 = pre_pr_check.validate_review_receipt(open_major)
        self.assertFalse(ok3)
        self.assertTrue(any("open_majors" in e for e in errs3))

        buf_out, buf_err = io.StringIO(), io.StringIO()
        with redirect_stdout(buf_out), redirect_stderr(buf_err):
            rc = pre_pr_check.main(["--root", tmp, "--skip-dco", "--review-receipt", good_receipt])
        self.assertEqual(rc, 0, buf_out.getvalue() + buf_err.getvalue())


if __name__ == "__main__":
    unittest.main()
