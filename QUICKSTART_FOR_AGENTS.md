# Quickstart for Agents & Researchers (3-Minute Day-1 Onboarding)

Adopt the **FloodLean v2.0** portable verification kit in under three minutes — whether you are contributing to FloodLean itself or bringing its skills and QA/QC checks into your own hydraulic, hydrologic, geospatial, or scientific-computing repository.

---

## Step 1 — Clone & Verify Locally (60 seconds)

```bash
git clone https://github.com/gpt-cmdr/floodlean.git
cd floodlean
python scripts/pre_pr_check.py
python -m unittest discover -s tests -v
```

You should see `0` leak-scan hits, clean DCO and registry checks (`pre_pr_check.py` automatically runs `validate_registry.py --strict-docs` whenever `registry/items/` and `validate_registry.py` are present, plus claim-map and citation checks when `papers/` or `.bib` files exist), and all unit tests passing.

---

## Step 2 — Replay an Existing Domain Pack (Optional, Tier A or Local)

FloodLean ships isolated Lean `v4.36.0` domain packs under `domains/` (for example `domains/swmm` and `domains/benchmark1d2d`):

- **Public Tier A (GitHub Actions + `bubblewrap --paranoid` + SLSA):** Trigger `.github/workflows/verify-domain.yml` via `workflow_dispatch` on your fork or branch.
- **Docker (Linux / macOS / Windows WSL2):**
  ```bash
  bash gate/runners/docker.sh --domain domains/swmm
  ```
- **Direct 7-Step Gate CLI (Linux with Lean `v4.36.0` + `bubblewrap`; set `GATE_PARANOID=1` for paranoid 5-kernel replay and always pass `domains/<name>`, not bare `<name>`):**
  ```bash
  GATE_PARANOID=1 bash gate/gate.sh --domain domains/swmm
  ```
- **Local Native Linux `bubblewrap` Runner:**
  ```bash
  bash gate/runners/local_bwrap.sh --domain domains/swmm
  ```

---

## Step 3 — Copy the Portable Kit into Your Own Repo (60 seconds)

Copy these files verbatim into any downstream repository (MIT for code/skills, CC-BY-4.0 for methodology/docs):

```bash
cp -r floodlean/.agents/skills/  your-repo/.agents/skills/
cp floodlean/AGENTS.md floodlean/CLAUDE.md floodlean/GEMINI.md your-repo/
cp floodlean/scripts/{pre_pr_check,leak_scan,verify_citations,check_claim_map}.py your-repo/scripts/
# Optional (only if adopting FloodLean's registry/ tracker):
# cp floodlean/scripts/{registry_lib,validate_registry,lint_docs}.py your-repo/scripts/
```

All four core scripts are standalone Python 3 standard-library files with zero extra dependencies. Customize `.floodlean.site.toml` (gitignored; start from [`.floodlean.site.toml.example`](.floodlean.site.toml.example)) if you want to override the default cross-family model pairing (**Google Gemini** for building/proving + **Anthropic Claude** for adversarial refereeing and triage) with your preferred providers — keeping **`Builder Family A != Referee Family B != Deterministic Kernel`**.

---

## Step 4 — Run the Pre-PR Check & Pick Your Track

Always run Stage 0 routing (`.agents/skills/stage0-triage/SKILL.md`) before coding or proving:

| If your task is... | Pick | Minimum Required Gate |
| :--- | :--- | :--- |
| A routine bug fix, refactor, or performance optimization | **Track 1 — Engineering PR** | Failing-first / differential parity tests (`L2`) + upstream CI + `python scripts/pre_pr_check.py` (no Lean or paper gate). |
| A numerical invariant or solver bug fix backed by proof | **Track 2 — Verified Bug Fix** | `L2` real-engine probe + `L1` Lean 4 `Spec/`/`Challenge/`/`Witness/`/`Proof/` + Tier A `bubblewrap --paranoid` + SLSA + cross-family audit (`0` Blockers/Majors). |
| A technical note or journal/conference paper | **Track 3 — Academic Paper** | **Stage 0 live Crossref/arXiv prior-art check FIRST** + Track 2 (if proving) + `CLAIM_MAP.md` + live DOIs + SHA-256 log manifests + `"What Lean Does NOT Prove"` + `AI_DISCLOSURE.md` + cross-family `ACCEPT` + explicit co-author consent. |

Run before every commit/PR (always commit with `git commit -s` for DCO sign-off):

```bash
python scripts/pre_pr_check.py
```

Read [`AGENTS.md`](AGENTS.md) for the complete rules, [`METHODOLOGY.md`](METHODOLOGY.md) for architecture and lessons learned, and [`ATTRIBUTION.md`](ATTRIBUTION.md) for standards and open-source acknowledgments.
