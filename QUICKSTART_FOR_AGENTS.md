# Quickstart for Agents & Researchers (3-Minute Day-1 Onboarding)

Adopt the **FloodProofs v2.2** (formerly **FloodLean**; portal at [floodlean.com](https://floodlean.com), transitioning to `floodproofs.com` upon Cloudflare DNS cutover) portable verification kit in under three minutes — whether you are contributing to FloodProofs itself or bringing its skills and QA/QC checks into your own hydraulic, hydrologic, geospatial, or scientific-computing repository.

---

## Step 1 — Clone & Verify Locally (60 seconds)

```bash
git clone https://github.com/gpt-cmdr/floodproofs.git
cd floodproofs
python scripts/pre_pr_check.py
python -m unittest discover -s tests -v
```

You should see `0` leak-scan hits, clean DCO and registry checks (`pre_pr_check.py` automatically runs `validate_registry.py --strict-docs` whenever `registry/items/` and `validate_registry.py` are present, plus claim-map and citation checks when `papers/` or `.bib` files exist), and all unit tests passing.

---

## Step 2 — Replay an Existing Domain Pack (Optional, Tier A or Local)

FloodProofs ships isolated Lean `v4.36.0` domain packs under `domains/` (for example `domains/swmm` and `domains/benchmark1d2d`):

- **Public Tier A (GitHub Actions + `bubblewrap --paranoid` + SLSA):** Trigger `.github/workflows/verify-domain.yml` via `workflow_dispatch` on your fork or branch.
- **Docker (Linux / macOS / Windows WSL2):**
  ```bash
  bash gate/runners/docker.sh --domain domains/swmm
  ```
- **Direct 7-Step Gate CLI (Linux with Lean `v4.36.0` + `bubblewrap`; set `GATE_PARANOID=1` for paranoid multi-checker replay (official kernel + 5 external checkers) and always pass `domains/<name>`, not bare `<name>`):**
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
cp -r floodproofs/.agents/skills/  your-repo/.agents/skills/
cp floodproofs/AGENTS.md floodproofs/CLAUDE.md floodproofs/GEMINI.md your-repo/
cp floodproofs/scripts/{pre_pr_check,leak_scan,verify_citations,check_claim_map}.py your-repo/scripts/
# Optional (only if adopting FloodProofs's registry/ tracker):
# cp floodproofs/scripts/{registry_lib,validate_registry,lint_docs}.py your-repo/scripts/
```

All four core scripts are standalone Python 3 standard-library files with zero extra dependencies. Customize `.floodlean.site.toml` (gitignored; start from [`.floodlean.site.toml.example`](.floodlean.site.toml.example)) to configure your `[mission]` lanes (`core_lane`, `adjacent_lanes`, `out_of_lane_policy`, `min_e2e_perf_gain_pct`) and override the default cross-family model pairing (**Google Gemini** for discovery/building/proving + **Anthropic Claude** for fresh-context triage and adversarial refereeing) with your preferred providers — keeping **`Builder Family A != Referee Family B != Deterministic Kernel`**.

---

## Step 4 — Run Stage 0 Discovery & Two-Filter Screening

**Real practical progress is the goal; a paper is an optional byproduct.** Start with `.agents/skills/stage0-discovery/SKILL.md` (when mining a codebase inside your `[mission]` lanes) and screen every candidate with `.agents/skills/stage0-triage/SKILL.md` (Filter 1 practical value, mission fit, ROI, and reality check; Filter 2 strictly additive Lean `L1` / human-gated Track 3 promotion). Under the v2.2 Epistemic Contract, *"nothing survived"* is a valid Stage 0 result, the candidate count is a ceiling rather than a quota, every candidate faces at least one shared control object (`C1–C8`) and names its `first_unjustified_step`, and every `DROP` is logged in the Campaign Ledger:

| If your task is... | Pick | Minimum Required Gate |
| :--- | :--- | :--- |
| A routine bug fix, refactor, or `>= 15–20%` end-to-end performance optimization | **Track 1 — Engineering PR** | Failing-first / differential parity tests (`L2`) + upstream CI + `python scripts/pre_pr_check.py` (zero Lean or paper gate; Filter 2 never blocks Track 1). |
| A silent mathematical defect, core solver kernel/limiter, or cross-solver invariant | **Track 2 — Verified Bug Fix** | `L2` real-engine probe + `L1` Lean 4 `Spec/`/`Challenge/`/`Witness/`/`Proof/` (default `L1 + L2`) + Tier A `bubblewrap --paranoid` + SLSA + cross-family audit (`0` Blockers/Majors). |
| A technical note, software paper, or journal/conference paper **(Human-Gated)** | **Track 3 — Academic Paper** | **Parity-First Maturity Gate** + live `[F]`/`[S]`/`[U]` prior-art check + 10-point rubric (`>= 7/10`, zero hard-kills) + **human-approved 1-page Track 3 Promotion Memo BEFORE drafting** + Track 2 (if proving) + `CLAIM_MAP.md` + live DOIs + SHA-256 logs + `"What Lean Does NOT Prove"` + `AI_DISCLOSURE.md` + PDF raw-byte/URI check + cross-family `ACCEPT` + co-author consent. |

Run before every commit/PR (always commit with `git commit -s` for DCO sign-off):

```bash
python scripts/pre_pr_check.py
```

---

## Machine-Validated Mathematical Exploration (5-Step Adopter Checklist)

For hydraulic engineers turning AI agents loose on a solver or a benchmark suite: machine-validated mathematical exploration in pursuit of better flood science means deterministic kernels — exact arithmetic, compiled-engine parity tests, and Lean — govern every claim. Never accept "the agent says it works."

1. **Freeze reference inputs and the `C1–C8` controls first.** Commit and SHA-256-hash the benchmark decks, tolerances, and control set (including `C8`, startup / `t = 0` and step growth) *before* any agent edits code.
2. **Require a failing-first reproducer before any edit.** The defect must reproduce on the unmodified upstream binary, with the raw log saved, before a patch is considered.
3. **Enforce exact parity (`L2`) or a Lean theorem (`L1`) on every change.** No change merges on prose alone; pair every sign or monotonicity argument with a step-magnitude probe, and give every abstract placeholder its own boundary probe.
4. **Split Builder from Fresh-Context Referee across model families.** The family that wrote the change never approves it (`Builder Family A != Referee Family B != Deterministic Kernel`).
5. **Require `first_unjustified_step` and a Dead-End Log.** Every candidate names the earliest step it has not justified, and every dead line is logged — so an agent cannot hand-wave a failure away.

---

Read [`AGENTS.md`](AGENTS.md) for the complete rules, [`METHODOLOGY.md`](METHODOLOGY.md) for architecture and lessons learned, and [`ATTRIBUTION.md`](ATTRIBUTION.md) for standards and open-source acknowledgments.
