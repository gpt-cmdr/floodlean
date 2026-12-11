"""Comprehensive tests for Wave 18 wide-funnel Skills 8-10, idea_backlog.py CLI, and idea_intake.yml.

Run with:
  PYTHONDONTWRITEBYTECODE=1 python -I -B -m pytest -p no:cacheprovider tests/test_funnel_skills.py -v
  PYTHONDONTWRITEBYTECODE=1 python -I -B -m unittest discover -s tests -p "test_funnel_skills.py" -v
"""

from __future__ import annotations

import copy
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout

sys.dont_write_bytecode = True
REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCRIPTS = os.path.join(REPO, "scripts")
TESTS = os.path.join(REPO, "tests")
for _p in (SCRIPTS, TESTS):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import idea_backlog    # noqa: E402
import test_framework  # noqa: E402

try:
    import yaml  # type: ignore
except ImportError:
    yaml = None

FUNNEL_SKILLS = (
    "idea-intake",
    "funnel-harvester",
    "wave-director",
)


def _write(path: str, text: str) -> None:
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)


def _extract_frontmatter_yaml(path: str) -> str:
    with open(path, "r", encoding="utf-8") as fh:
        text = fh.read()
    match = re.match(r"^---\r?\n(.*?)\r?\n---\r?\n", text, re.S)
    if not match:
        raise AssertionError(f"Missing --- YAML frontmatter block in {path}")
    return match.group(1)


class FunnelSkillsAndIssueTemplateTests(unittest.TestCase):
    def test_all_ten_canonical_skills_parse_under_strict_yaml_safe_load(self):
        self.assertEqual(len(test_framework.EXPECTED_SKILLS), 10)
        for sk in FUNNEL_SKILLS:
            self.assertIn(sk, test_framework.EXPECTED_SKILLS)

        skills_root = os.path.join(REPO, ".agents", "skills")
        for skill in test_framework.EXPECTED_SKILLS:
            skill_path = os.path.join(skills_root, skill, "SKILL.md")
            self.assertTrue(os.path.isfile(skill_path), f"Missing SKILL.md for {skill}")
            raw_fm = _extract_frontmatter_yaml(skill_path)
            if yaml is not None:
                parsed = yaml.safe_load(raw_fm)
                self.assertIsInstance(parsed, dict, f"{skill}: frontmatter must parse as a YAML mapping")
                self.assertEqual(parsed.get("name"), skill, f"{skill}: frontmatter name mismatch")
                desc = parsed.get("description")
                self.assertIsInstance(desc, str, f"{skill}: description must parse as a YAML string")
                self.assertGreaterEqual(len(desc.strip()), 30, f"{skill}: description too short")

    def test_skills_8_to_10_contract_tokens_and_hygiene(self):
        shared_tokens = (
            "C1-C8",
            "cross-family referee",
            "DROP denominators",
            "scripts/idea_backlog.py",
            "Real practical progress is the goal; a paper is an optional byproduct.",
        )
        per_skill_tokens = {
            "idea-intake": (
                "scripts/idea_backlog.py add",
                "idea_intake.yml",
                "IDEA-NNNN",
                "target_repo",
                "hypothesis",
                "rough_falsifier",
                "estimated_track",
                "track1_fix",
                "track2_benchmark",
                "track3_lean_paper",
                "roi_score",
                "falsifiability_score",
                "effort_score",
                "mission_lane",
                "created_at",
            ),
            "funnel-harvester": (
                "[mission]",
                ".floodlean.site.toml",
                "wanted.json",
                "registry/campaign_ledger.json",
                "priority_score = (roi_score * falsifiability_score) / effort_score",
                "ceiling",
                "[F]",
                "[S]",
                "[U]",
            ),
            "wave-director": (
                "scripts/idea_backlog.py rank",
                "scripts/idea_backlog.py drop",
                "stage0-triage",
                "adversarial-referee",
                "Referee Family B != Builder Family A",
                "<= 3",
                "Human Handover Memo",
                "floodproofs-preprints",
                "CLA",
            ),
        }

        private_nick_re = re.compile(r"\b(?:Ne" + r"on|Fa" + r"ble)\b", re.I)
        retired_cert_re = re.compile(r"\b" + "cert" + "ified" + r"\b", re.I)

        for skill in FUNNEL_SKILLS:
            skill_path = os.path.join(REPO, ".agents", "skills", skill, "SKILL.md")
            with open(skill_path, "r", encoding="utf-8") as fh:
                content = fh.read()
            for tok in shared_tokens + per_skill_tokens[skill]:
                self.assertIn(tok, content, f"Missing required contract token {tok!r} in {skill}/SKILL.md")
            self.assertIsNone(private_nick_re.search(content), f"Private nickname found in {skill}/SKILL.md")
            self.assertIsNone(retired_cert_re.search(content), f"Retired term found in {skill}/SKILL.md")

    def test_idea_intake_github_issue_template_valid_yaml(self):
        tpl_path = os.path.join(REPO, ".github", "ISSUE_TEMPLATE", "idea_intake.yml")
        self.assertTrue(os.path.isfile(tpl_path), "Missing .github/ISSUE_TEMPLATE/idea_intake.yml")
        with open(tpl_path, "r", encoding="utf-8") as fh:
            raw = fh.read()

        if yaml is not None:
            data = yaml.safe_load(raw)
            self.assertIsInstance(data, dict)
            self.assertEqual(data.get("name"), "Propose a Research / Verification Idea")
            self.assertEqual(data.get("labels"), ["idea-intake"])
            self.assertTrue(str(data.get("description", "")).strip())
            self.assertIn("[idea-intake]", str(data.get("title", "")))
            body = data.get("body")
            self.assertIsInstance(body, list)
            self.assertGreaterEqual(len(body), 6)

            seen_ids: set[str] = set()
            for item in body:
                self.assertIsInstance(item, dict)
                self.assertIn(item.get("type"), {"markdown", "input", "textarea", "dropdown", "checkboxes"})
                if item.get("type") != "markdown":
                    field_id = item.get("id")
                    self.assertIsInstance(field_id, str)
                    self.assertNotIn(field_id, seen_ids, f"Duplicate issue form field id: {field_id}")
                    seen_ids.add(field_id)

            for required_id in ("target_repo", "hypothesis", "rough_falsifier", "estimated_track"):
                self.assertIn(required_id, seen_ids)
        else:
            self.assertIn('name: "Propose a Research / Verification Idea"', raw)
            self.assertIn('labels: ["idea-intake"]', raw)


class IdeaBacklogCliTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.mkdtemp(prefix="floodproofs-ideas-")
        self.addCleanup(shutil.rmtree, self.tmp, True)
        self.backlog = os.path.join(self.tmp, "backlog.jsonl")

    def run_cli_inproc(self, *args: str) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            try:
                rc = idea_backlog.main(list(args))
            except SystemExit as exc:
                rc = int(exc.code) if isinstance(exc.code, int) else 1
        return rc, out.getvalue(), err.getvalue()

    def run_cli_subproc(self, *args: str, script_path: str | None = None) -> subprocess.CompletedProcess[str]:
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
        target_script = script_path or os.path.join(SCRIPTS, "idea_backlog.py")
        return subprocess.run(
            [sys.executable, "-I", "-B", target_script, *args],
            cwd=self.tmp,
            env=env,
            capture_output=True,
            text=True,
            timeout=60,
        )

    def test_example_backlog_and_docs_validate_cleanly(self):
        readme_path = os.path.join(REPO, "ideas", "README.md")
        example_path = os.path.join(REPO, "ideas", "backlog.example.jsonl")
        self.assertTrue(os.path.isfile(readme_path), "ideas/README.md missing")
        self.assertTrue(os.path.isfile(example_path), "ideas/backlog.example.jsonl missing")

        with open(readme_path, "r", encoding="utf-8") as fh:
            readme_text = fh.read()
        self.assertIn(".floodproofs.ideas.jsonl", readme_text)
        self.assertIn("backlog.example.jsonl", readme_text)

        proc = self.run_cli_subproc("validate", "--check-leaks", example_path)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("OK: validated 4 record(s)", proc.stdout)

        records, errors = idea_backlog.load_backlog(example_path)
        self.assertEqual(errors, [])
        self.assertEqual(len(records), 4)
        tracks = {r["estimated_track"] for r in records}
        self.assertEqual(tracks, {"track1_fix", "track2_benchmark", "track3_lean_paper"})
        dropped = [r for r in records if r["status"] == "dropped"]
        self.assertEqual(len(dropped), 1)
        self.assertTrue(dropped[0].get("drop_reason"))

    def test_end_to_end_add_list_rank_transition_drop_and_stats(self):
        # 1. Add 4 ideas with varying ROI / falsifiability / effort scores
        rc1, out1, err1 = self.run_cli_inproc(
            "add", "--file", self.backlog,
            "--title", "Orifice crown jump",
            "--target-repo", "HydroCouple/openswmm.engine",
            "--hypothesis", "Crown transition jumps at h = D.",
            "--rough-falsifier", "Sweep [D-1e-6, D+1e-6] against C4, C8.",
            "--track", "track1_fix",
            "--roi", "5", "--falsifiability", "5", "--effort", "2",
            "--mission-lane", "open-hydraulics-solver",
            "--controls", "C4,C8",
            "--public",
        )
        self.assertEqual(rc1, 0, err1)
        self.assertIn("IDEA-0001", out1)

        rc2, out2, err2 = self.run_cli_inproc(
            "add", "--file", self.backlog,
            "--title", "Private conveyance theorem pack",
            "--target-repo", "gpt-cmdr/floodproofs",
            "--hypothesis", "Piecewise conveyance inverse is unique on positive widths.",
            "--rough-falsifier", "Exact-rational bench check against C2, C3.",
            "--track", "track3_lean_paper",
            "--roi", "5", "--falsifiability", "4", "--effort", "4",
            "--private", "--json",
        )
        self.assertEqual(rc2, 0, err2)
        rec2 = json.loads(out2)
        self.assertEqual(rec2["id"], "IDEA-0002")
        self.assertFalse(rec2["public"])
        self.assertAlmostEqual(rec2["priority_score"], 5.0)

        rc3, _, err3 = self.run_cli_inproc(
            "add", "--file", self.backlog,
            "--title", "Subgrid scanline reuse",
            "--target-repo", "open-hydraulics/terrain-subgrid",
            "--hypothesis", "Single scanline buffer cuts RSS >= 20%.",
            "--rough-falsifier", "250k cell replay + SHA-256 parity (C6, C7).",
            "--track", "track2_benchmark",
            "--roi", "4", "--falsifiability", "5", "--effort", "2",
            "--public",
        )
        self.assertEqual(rc3, 0, err3)

        rc4, _, err4 = self.run_cli_inproc(
            "add", "--file", self.backlog,
            "--title", "Branchless dry-floor microkernel",
            "--target-repo", "open-hydraulics/swe2d-bench",
            "--hypothesis", "Branchless clamp accelerates dry cells.",
            "--rough-falsifier", "Dry cell control C2 + e2e timing.",
            "--track", "track1_fix",
            "--roi", "2", "--falsifiability", "4", "--effort", "2",
            "--public",
        )
        self.assertEqual(rc4, 0, err4)

        # 2. Rank top 2 ready ideas: IDEA-0001 (12.5) > IDEA-0003 (10.0) > IDEA-0002 (5.0) > IDEA-0004 (4.0)
        rc_rank, out_rank, err_rank = self.run_cli_inproc(
            "rank", "--file", self.backlog, "--limit", "2", "--json"
        )
        self.assertEqual(rc_rank, 0, err_rank)
        ranked = json.loads(out_rank)
        self.assertEqual([r["id"] for r in ranked], ["IDEA-0001", "IDEA-0003"])
        self.assertAlmostEqual(ranked[0]["priority_score"], 12.5)
        self.assertAlmostEqual(ranked[1]["priority_score"], 10.0)

        # 3. List filtering by --track and --repo
        rc_list, out_list, _ = self.run_cli_inproc(
            "list", "--file", self.backlog, "--track", "track1_fix", "--repo", "HydroCouple/openswmm.engine", "--json"
        )
        self.assertEqual(rc_list, 0)
        listed = json.loads(out_list)
        self.assertEqual([r["id"] for r in listed], ["IDEA-0001"])

        # 4. Transition lifecycle & mandatory drop reason
        # Skipping straight from intake -> shipped MUST fail
        rc_skip, _, err_skip = self.run_cli_inproc(
            "transition", "IDEA-0001", "--to", "shipped", "--file", self.backlog
        )
        self.assertNotEqual(rc_skip, 0)
        self.assertIn("invalid status transition", err_skip)

        # Transitioning to dropped WITHOUT --reason MUST fail
        rc_noreason, _, err_noreason = self.run_cli_inproc(
            "transition", "IDEA-0004", "--to", "dropped", "--file", self.backlog
        )
        self.assertNotEqual(rc_noreason, 0)
        self.assertIn("--reason", err_noreason)

        # Transitioning to dropped with whitespace-only --reason MUST fail
        rc_blank, _, err_blank = self.run_cli_inproc(
            "drop", "IDEA-0004", "--reason", "   ", "--file", self.backlog
        )
        self.assertNotEqual(rc_blank, 0)
        self.assertIn("--reason", err_blank)

        # Valid fast-kill drop via `drop` subcommand
        rc_drop, out_drop, err_drop = self.run_cli_inproc(
            "drop", "IDEA-0004",
            "--file", self.backlog,
            "--control", "C2 -> FALSELY-CLEARED",
            "--reason", "Refuted by C2 dry-cell volume drift (1 dropped of 4).",
        )
        self.assertEqual(rc_drop, 0, err_drop)
        self.assertIn("dropped=1/4", out_drop)

        # Resurrecting a dropped item without --force MUST fail
        rc_revive, _, err_revive = self.run_cli_inproc(
            "transition", "IDEA-0004", "--to", "active", "--file", self.backlog
        )
        self.assertNotEqual(rc_revive, 0)
        self.assertIn("invalid status transition", err_revive)

        # Clean promotion IDEA-0001: intake -> triaging -> active -> shipped
        for next_st in ("triaging", "active", "shipped"):
            rc_t, _, err_t = self.run_cli_inproc(
                "transition", "IDEA-0001", next_st, "--file", self.backlog,
                *(("--outcome-ref", "PR#999") if next_st == "shipped" else ()),
            )
            self.assertEqual(rc_t, 0, err_t)

        # Move IDEA-0003 to triaging so stats cover multiple buckets
        rc_t3, _, err_t3 = self.run_cli_inproc(
            "transition", "IDEA-0003", "--to", "triaging", "--file", self.backlog
        )
        self.assertEqual(rc_t3, 0, err_t3)

        # Rank now excludes shipped IDEA-0001 and dropped IDEA-0004, leaving IDEA-0003 then IDEA-0002
        rc_rank2, out_rank2, _ = self.run_cli_inproc("rank", "--file", self.backlog, "--json")
        self.assertEqual(rc_rank2, 0)
        self.assertEqual([r["id"] for r in json.loads(out_rank2)], ["IDEA-0003", "IDEA-0002"])

        # 5. Stats conversion and DROP denominators (subprocess verification)
        proc_stats = self.run_cli_subproc("stats", self.backlog, "--json")
        self.assertEqual(proc_stats.returncode, 0, proc_stats.stderr)
        st = json.loads(proc_stats.stdout)
        self.assertEqual(st["total"], 4)
        self.assertEqual(
            st["counts"],
            {"intake": 1, "triaging": 1, "active": 0, "shipped": 1, "dropped": 1},
        )
        self.assertEqual(st["decided"], 2)
        self.assertEqual(st["denominators"]["dropped_of_total"], "1/4")
        self.assertEqual(st["denominators"]["dropped_of_decided"], "1/2")
        self.assertEqual(st["denominators"]["shipped_of_decided"], "1/2")
        self.assertEqual(st["denominators"]["surviving_of_total"], "3/4")
        self.assertAlmostEqual(st["drop_rate_total"], 0.25)
        self.assertAlmostEqual(st["drop_rate_decided"], 0.5)
        self.assertAlmostEqual(st["survival_rate_total"], 0.75)
        self.assertAlmostEqual(st["survival_rate_decided"], 0.5)

        # Text stats output also reports denominators clearly
        rc_st_txt, out_st_txt, _ = self.run_cli_inproc("stats", self.backlog)
        self.assertEqual(rc_st_txt, 0)
        for token in ("intake=1", "triaging=1", "shipped=1", "dropped=1", "1/4", "1/2", "survival rate"):
            self.assertIn(token, out_st_txt)

    def test_export_wanted_excludes_private_ideas_and_refuses_leaks(self):
        # Populate 1 clean public open idea, 1 private idea (with internal notes), and 1 dropped public idea
        private_drive = "G" + ":\\private_workspace\\notes.txt"
        self.run_cli_inproc(
            "add", "--file", self.backlog,
            "--title", "Public wanted problem",
            "--target-repo", "HydroCouple/openswmm.engine",
            "--hypothesis", "Conjecture: culvert inlet transition is non-monotone near crown.",
            "--rough-falsifier", "Exact-rational sweep across crown against C4, C5.",
            "--track", "track2_benchmark",
            "--roi", "5", "--falsifiability", "5", "--effort", "2",
            "--public",
        )
        self.run_cli_inproc(
            "add", "--file", self.backlog,
            "--title", "Strictly private internal hunch",
            "--target-repo", "local/internal-prototype",
            "--hypothesis", f"Private scratch note referencing {private_drive}.",
            "--rough-falsifier", "Local replay only.",
            "--track", "track1_fix",
            "--roi", "5", "--falsifiability", "5", "--effort", "1",
            "--private",
        )
        self.run_cli_inproc(
            "add", "--file", self.backlog,
            "--title", "Dropped public hunch",
            "--target-repo", "HydroCouple/openswmm.engine",
            "--hypothesis", "Already resolved upstream.",
            "--rough-falsifier", "Check upstream commit history.",
            "--status", "dropped",
            "--drop-reason", "Already fixed upstream (1 dropped of 3).",
            "--public",
        )

        wanted_out = os.path.join(self.tmp, "wanted.json")
        proc_ok = self.run_cli_subproc("export-wanted", self.backlog, "--output", wanted_out)
        self.assertEqual(proc_ok.returncode, 0, proc_ok.stderr)
        self.assertTrue(os.path.isfile(wanted_out))
        with open(wanted_out, "r", encoding="utf-8") as fh:
            raw_export = fh.read()
        exported = json.loads(raw_export)
        self.assertEqual(exported["schema"], "floodlean-wanted/1")
        self.assertIn("note", exported)
        self.assertIn("wanted", exported)
        self.assertNotIn("items", exported)
        self.assertNotIn("private_excluded", raw_export)
        self.assertNotIn("backlog_total", raw_export)
        self.assertEqual(exported["count"], 1)
        self.assertEqual(len(exported["wanted"]), 1)
        w0 = exported["wanted"][0]
        # Exact floodlean-wanted/1 contract keys matching publishing/wanted.json
        for req_key in ("id", "title", "type", "lean", "why", "answer"):
            self.assertIn(req_key, w0)
        self.assertRegex(w0["id"], r"^W\d{2,}$")
        self.assertEqual(w0["id"], "W01")
        self.assertEqual(w0["source_idea_id"], "IDEA-0001")
        self.assertIn(w0["type"], ("evidence", "lean-proof"))
        self.assertEqual(w0["type"], "evidence")
        self.assertEqual(w0["lean"], "either")
        self.assertIn("culvert inlet", w0["why"])
        self.assertIn("Exact-rational sweep", w0["answer"])
        self.assertEqual(exported["public_denominators"]["public_dropped"], 1)
        self.assertEqual(exported["public_denominators"]["public_exported"], 1)
        self.assertNotIn("Strictly private", raw_export)
        self.assertNotIn("private_workspace", raw_export)

        # Now test leak refusal when a public=true record contains any forbidden token/path/term!
        leak_payloads = (
            ("github-token", "Token leak " + "ghp_" + "A" * 36),
            ("internal-ip", "Host IP " + "192.168." + "1.42"),
            ("local-drive", "Path leak " + "G" + ":/scratch/model.inp"),
            ("unc-backslash", "UNC leak " + "\\\\fileserver\\share\\decks"),
            ("unc-slash", "UNC slash " + "//fileserver/share/decks"),
            ("internal-hostname-local", "Check box.corp.local for deck"),
            ("internal-hostname-tsnet", "Check node.tailnet.ts.net for deck"),
            ("internal-hostname-localhost", "Proxy at localhost:8080"),
            ("internal-host-nas", "Mounted from clb-nas01"),
            ("unquoted-secret", "Used password: hunter2hunter2"),
            ("unquoted-apikey", "Used api_key=abcd1234abcd1234"),
            ("private-email", "Contact engineer@acme-hydrology.org"),
            ("encoded-path", "Encoded C%3A%5CUsers%5Cdev%5Cdeck.inp"),
            ("env-path", "Path %USERPROFILE%\\Documents\\deck.inp"),
            ("tilde-path", "Look in ~/secrets/creds.txt"),
            ("file-uri", "URI leak " + "file" + ":///tmp/deck.inp"),
            ("internal-host", "Cluster node " + "CLB" + "12"),
            ("private-nick", "Tested with " + "Ne" + "on model"),
            ("retired-term", "Produces a " + "cert" + "ified solver"),
        )
        for label, bad_text in leak_payloads:
            bad_backlog = os.path.join(self.tmp, f"bad_{label}.jsonl")
            bad_out = os.path.join(self.tmp, f"wanted_{label}.json")
            shutil.copy2(self.backlog, bad_backlog)
            self.run_cli_inproc(
                "add", "--file", bad_backlog,
                "--title", f"Leaky public card ({label})",
                "--target-repo", "gpt-cmdr/floodproofs",
                "--hypothesis", bad_text,
                "--rough-falsifier", "Run C1.",
                "--public",
            )
            # validate scans public records by default (MINOR-6)
            rc_val_bad, _, err_val_bad = self.run_cli_inproc("validate", bad_backlog)
            self.assertEqual(rc_val_bad, 1, f"Expected default validate refusal for {label}")
            self.assertIn("public hygiene rule", err_val_bad, label)
            # export-wanted refuses and writes nothing
            rc_bad, _, err_bad = self.run_cli_inproc(
                "export-wanted", bad_backlog, "--output", bad_out
            )
            self.assertEqual(rc_bad, 1, f"Expected export-wanted refusal for {label}")
            self.assertIn("LEAK REFUSED", err_bad, label)
            self.assertFalse(os.path.exists(bad_out), f"Leaky output file must not be written for {label}")

        # Verify optional --denylist blocks client names
        deny_file = os.path.join(self.tmp, "denylist.txt")
        _write(deny_file, "# Private client names\nAcmeWatershedDistrict\n")
        deny_backlog = os.path.join(self.tmp, "deny_client.jsonl")
        deny_out = os.path.join(self.tmp, "deny_wanted.json")
        shutil.copy2(self.backlog, deny_backlog)
        self.run_cli_inproc(
            "add", "--file", deny_backlog,
            "--title", "Client deck check",
            "--target-repo", "gpt-cmdr/floodproofs",
            "--hypothesis", "Deck from AcmeWatershedDistrict triggers solver stall.",
            "--rough-falsifier", "Run C1.",
            "--public",
        )
        rc_deny, _, err_deny = self.run_cli_inproc(
            "export-wanted", deny_backlog, "--output", deny_out, "--denylist", deny_file
        )
        self.assertEqual(rc_deny, 1)
        self.assertIn("denylist-term", err_deny)
        self.assertFalse(os.path.exists(deny_out))

        # Verify standalone fallback (idea_backlog.py copied without leak_scan.py) STILL refuses leaks!
        standalone_dir = os.path.join(self.tmp, "standalone")
        os.makedirs(standalone_dir, exist_ok=True)
        standalone_script = os.path.join(standalone_dir, "idea_backlog.py")
        shutil.copy2(os.path.join(SCRIPTS, "idea_backlog.py"), standalone_script)
        bad_standalone_out = os.path.join(standalone_dir, "wanted.json")
        proc_standalone = self.run_cli_subproc(
            "export-wanted", os.path.join(self.tmp, "bad_unc-backslash.jsonl"), "--output", bad_standalone_out,
            script_path=standalone_script,
        )
        self.assertEqual(proc_standalone.returncode, 1)
        self.assertIn("LEAK REFUSED", proc_standalone.stderr)
        self.assertFalse(os.path.exists(bad_standalone_out))

    def test_audit54_hardening_concurrency_bom_numeric_tiebreak_and_force_cleanup(self):
        # 1. UTF-8 BOM file loads cleanly (MINOR-4)
        bom_path = os.path.join(self.tmp, "bom.jsonl")
        rec_a = {
            "id": "IDEA-9999",
            "title": "Tiebreak 9999 ≈ check",
            "target_repo": "gpt-cmdr/floodproofs",
            "hypothesis": "Conjecture A ≈ 1.",
            "rough_falsifier": "Check C1.",
            "estimated_track": "track3_lean_paper",
            "roi_score": 4,
            "falsifiability_score": 4,
            "effort_score": 2,
            "status": "intake",
            "source": "unit-test",
            "created_at": "2026-12-11T00:00:00Z",
            "mission_lane": "core",
            "public": True,
        }
        rec_b = dict(rec_a, id="IDEA-10000", title="Tiebreak 10000 ≈ check")
        with open(bom_path, "wb") as fh:
            fh.write(b"\xef\xbb\xbf" + (json.dumps(rec_b) + "\n" + json.dumps(rec_a) + "\n").encode("utf-8"))

        rc_bom, out_bom, err_bom = self.run_cli_inproc("validate", bom_path)
        self.assertEqual(rc_bom, 0, err_bom)
        self.assertIn("OK: validated 2 record(s)", out_bom)

        # 2. Numeric ID tie-break: IDEA-9999 sorts BEFORE IDEA-10000 (MINOR-3)
        rc_rk, out_rk, err_rk = self.run_cli_inproc("rank", "--file", bom_path, "--json")
        self.assertEqual(rc_rk, 0, err_rk)
        self.assertEqual([r["id"] for r in json.loads(out_rk)], ["IDEA-9999", "IDEA-10000"])

        # 3. Non-ASCII stdout export succeeds cleanly even on Windows cp1252 consoles (MINOR-2)
        proc_uni = self.run_cli_subproc("export-wanted", bom_path)
        self.assertEqual(proc_uni.returncode, 0, proc_uni.stderr)
        exported_uni = json.loads(proc_uni.stdout)
        self.assertEqual([w["id"] for w in exported_uni["wanted"]], ["W01", "W02"])
        self.assertEqual(exported_uni["wanted"][0]["type"], "lean-proof")
        self.assertEqual(exported_uni["wanted"][0]["lean"], "yes")

        # 4. transition --force clears BOTH drop_reason and drop_control, records force_note,
        #    and refuses overwriting an existing drop_reason via re-drop (MINOR-1)
        rc_d, _, err_d = self.run_cli_inproc(
            "drop", "IDEA-9999", "--file", bom_path, "--reason", "Refuted by C2.", "--control", "C2"
        )
        self.assertEqual(rc_d, 0, err_d)
        rc_redrop, _, err_redrop = self.run_cli_inproc(
            "drop", "IDEA-9999", "--file", bom_path, "--reason", "Overwrite attempt", "--force"
        )
        self.assertEqual(rc_redrop, 1)
        self.assertIn("immutable", err_redrop)

        rc_rev, _, err_rev = self.run_cli_inproc(
            "transition", "IDEA-9999", "--to", "intake", "--force", "--file", bom_path
        )
        self.assertEqual(rc_rev, 0, err_rev)
        reloaded, errs = idea_backlog.load_backlog(bom_path)
        self.assertEqual(errs, [])
        rev_rec = next(r for r in reloaded if r["id"] == "IDEA-9999")
        self.assertEqual(rev_rec["status"], "intake")
        self.assertNotIn("drop_reason", rev_rec)
        self.assertNotIn("drop_control", rev_rec)
        self.assertIn("forced dropped->intake", rev_rec.get("force_note", ""))

        # 5. Concurrent 8-process add race safety: all 8 succeed, 8 unique IDs persisted (MAJOR-3)
        race_path = os.path.join(self.tmp, "race.jsonl")
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
        script = os.path.join(SCRIPTS, "idea_backlog.py")
        procs = [
            subprocess.Popen(
                [
                    sys.executable, "-I", "-B", script, "add",
                    "--file", race_path,
                    "--title", f"Concurrent idea {i}",
                    "--target-repo", "gpt-cmdr/floodproofs",
                    "--hypothesis", f"Concurrent hypothesis {i}.",
                    "--rough-falsifier", "Run C1.",
                ],
                cwd=self.tmp,
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            for i in range(8)
        ]
        results = [p.communicate(timeout=60) + (p.returncode,) for p in procs]
        for idx, (sout, serr, rc_p) in enumerate(results):
            self.assertEqual(rc_p, 0, f"Worker {idx} failed: stdout={sout!r} stderr={serr!r}")
        race_records, race_errors = idea_backlog.load_backlog(race_path)
        self.assertEqual(race_errors, [])
        self.assertEqual(len(race_records), 8)
        self.assertEqual(len({r["id"] for r in race_records}), 8)

    def test_validate_rejects_malformed_records(self):
        valid_base = {
            "id": "IDEA-0001",
            "title": "Valid baseline idea",
            "target_repo": "gpt-cmdr/floodproofs",
            "hypothesis": "Conjecture: baseline test record.",
            "rough_falsifier": "Check against C1.",
            "estimated_track": "track1_fix",
            "roi_score": 4,
            "falsifiability_score": 4,
            "effort_score": 2,
            "status": "intake",
            "source": "unit-test",
            "created_at": "2026-12-11T00:00:00Z",
            "mission_lane": "core",
            "public": False,
        }

        # 1. Broken JSON syntax
        broken_json = os.path.join(self.tmp, "broken.jsonl")
        _write(broken_json, '{"id": "IDEA-0001", broken}\n')
        rc, _, err = self.run_cli_inproc("validate", broken_json)
        self.assertEqual(rc, 1)
        self.assertIn("invalid JSON", err)

        # 2. Duplicate IDs
        dup_path = os.path.join(self.tmp, "dup.jsonl")
        _write(dup_path, json.dumps(valid_base) + "\n" + json.dumps(valid_base) + "\n")
        rc_dup, _, err_dup = self.run_cli_inproc("validate", dup_path)
        self.assertEqual(rc_dup, 1)
        self.assertIn("duplicate id", err_dup)

        # 3. Field-level schema violations
        mutations = (
            ("bad-id", lambda d: d.update(id="BUG-1")),
            ("missing-hypothesis", lambda d: d.pop("hypothesis")),
            ("empty-title", lambda d: d.update(title="   ")),
            ("bad-track", lambda d: d.update(estimated_track="track9_magic")),
            ("bad-status", lambda d: d.update(status="archived")),
            ("score-zero", lambda d: d.update(roi_score=0)),
            ("score-six", lambda d: d.update(effort_score=6)),
            ("score-bool", lambda d: d.update(falsifiability_score=True)),
            ("dropped-no-reason", lambda d: d.update(status="dropped")),
            ("bad-timestamp", lambda d: d.update(created_at="not-a-date")),
            ("bad-public-type", lambda d: d.update(public="yes")),
            ("unknown-extra-key", lambda d: d.update(unexpected_field=123)),
        )
        for label, mutate in mutations:
            rec = copy.deepcopy(valid_base)
            mutate(rec)
            bad_file = os.path.join(self.tmp, f"invalid_{label}.jsonl")
            _write(bad_file, json.dumps(rec) + "\n")
            rc_m, _, err_m = self.run_cli_inproc("validate", bad_file)
            self.assertEqual(rc_m, 1, f"Expected validation failure for {label}, but passed")
            self.assertIn("FAIL:", err_m, label)


if __name__ == "__main__":
    unittest.main()
