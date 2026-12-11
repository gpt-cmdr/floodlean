---
name: funnel-harvester
description: "Scheduled or on-demand idea mining and backlog replenisher skill (Skill 9): scans configured [mission] repos in .floodlean.site.toml, upstream issues/PRs, benchmark/CI regressions, arXiv/WRR/EMS/JHE literature, and public wanted.json boards to propose up to 3-5 deduplicated, falsifiable IDEA-NNNN cards ranked by priority_score = (roi_score * falsifiability_score) / effort_score."
---

# Funnel Harvester — Scheduled & On-Demand Backlog Replenisher (Skill 9 · FloodProofs v2.2)

Run this skill on a recurring schedule or whenever the ready queue in `scripts/idea_backlog.py rank` runs low. `funnel-harvester` mines high-signal empirical, numerical, and formalization candidates across the adopter's configured mission perimeter and deposits deduplicated, scored `IDEA-NNNN` cards for [`wave-director`](../wave-director/SKILL.md).

> **Practical-Progress-First Principle:** **Real practical progress is the goal; a paper is an optional byproduct.** Harvest concrete correctness fixes, conservation/stability edge cases, and `>= 15–20%` end-to-end performance improvements (`track1_fix` and `track2_benchmark`) ahead of speculative publication ideas.

> **Ceiling, Never Quota ([`AGENTS.md`](../../../AGENTS.md) §1.7):** Propose **at most 3–5** concrete, falsifiable `IDEA-NNNN` cards per harvest run (a strict ceiling, never a quota). **Zero cards is a valid, successful harvest** when existing backlog items and prior `DROP` logs already cover the scanned surface. Never pad the backlog with vague wishlists or recycled dead ends.

---

## 1. Five Harvest Sources (Scoped by `.floodlean.site.toml` `[mission]`)

Read the adopter's `[mission]` table in `.floodlean.site.toml` (template: [`.floodlean.site.toml.example`](../../../.floodlean.site.toml.example)) first. Restrict mining to `core_lane` (full budget) and high-leverage `adjacent_lanes` (transferable math/kernel/test pattern or active collaborator impact); apply `out_of_lane_policy = "note-and-stop"` everywhere else:

1. **Mission-lane target repositories:** Scan solver source files, recent commits, and `TODO`/`FIXME`/guard comments using the **7 Mathematical Forensics Patterns** and **5 Practical Performance & Workflow Patterns** in [`stage0-discovery`](../stage0-discovery/SKILL.md) §§2–3 (including Sibling-Operator Sweeps when a branch-boundary pattern appears).
2. **Open upstream issues & pull requests:** Check active upstream trackers for reproducible numerical anomalies, conservation drift, crash/NaN edge cases, or performance bottlenecks. Lock canonical repository names from `CITATION.cff` verbatim ([`upstream-pr-etiquette`](../upstream-pr-etiquette/SKILL.md) §1.4) and tag any maintainer-originated review diagnostics as `MAINTAINER-ATTRIBUTION-HOLD`.
3. **Recent benchmark & CI regressions:** Inspect benchmark logs, solver iteration counts, peak memory, wall-time trends, and cross-platform/CPU-vs-GPU parity runs for regressions exceeding noise floors.
4. **Recent scientific & formal-methods literature (`arXiv`, *WRR*, *EMS*, *JHE*):** Survey newly posted preprints and journal articles on shallow-water/pipe-network numerics, analytical benchmark cases, and machine-checked PDE/float verification. Tag every literature lead honestly as **`[F]` (Fetched)**, **`[S]` (Search snippet)**, or **`[U]` (Unverified)** ([`stage0-triage`](../stage0-triage/SKILL.md) §2.2) — never turn an unread `[S]`/`[U]` title into a verified claim.
5. **Public `wanted.json` boards (`floodlean-wanted/1`):** Ingest open community challenges from `floodproofs-preprints/publishing/wanted.json` (or partner `floodlean-wanted/1` feeds exported via `scripts/idea_backlog.py export-wanted`) that match the adopter's `[mission]` lanes.

---

## 2. Mandatory Two-Store Deduplication (Never Re-Harvest Dead Ends)

Before adding **any** candidate card, deduplicate against both active work and historical negative results:

1. **Local Idea Backlog (`scripts/idea_backlog.py list`):**
   ```bash
   PYTHONDONTWRITEBYTECODE=1 python -I -B scripts/idea_backlog.py list --file ideas/backlog.jsonl --json
   ```
   Check every status — `intake`, `triaging`, `active`, `shipped`, **and `dropped`**. Do not re-add an idea that already exists under another wording or was previously `dropped`, unless a specific mathematical or architectural route-around explicitly bypasses the recorded `drop_reason`.
2. **Public Campaign Ledger (`registry/campaign_ledger.json`) & Stage 0 Dead-End Logs:**
   Inspect `registry/campaign_ledger.json` (and any local `stage0_ledger.jsonl`) for `REFUTED`, `FAIL`, `CORRECTED`, and Filter-1 `DROP` outcomes alongside their **DROP denominators**. Respect prior negative results (for example, heuristics that already failed kill gates or fixes already merged upstream) so parallel waves never burn compute re-discovering documented dead ends.

---

## 3. Card Quality Bar, Controls (`C1-C8`) & Priority Formula

Every proposed card MUST be **falsifiable in minutes to hours**, never an open-ended research theme:

- **Source-anchored `hypothesis`:** Name the exact repository, subsystem/file, or equation and state a 1-sentence conjecture (`HYPOTHESIS`).
- **Decisive `rough_falsifier` + `C1-C8` control mapping:** Pair each card with an exact-rational probe or unmodified compiled-binary check and at least one adversarial control object from `C1-C8` (mandatory `C8` startup `t = 0` & step-growth control for any transient initialization or timestep-limiter candidate).
- **Explicit `first_unjustified_step`:** Name the earliest unchecked assumption in the reasoning chain so the downstream **cross-family referee** (`Builder Family A != Referee Family B`) can target it immediately during [`stage0-triage`](../stage0-triage/SKILL.md).
- **Deterministic ranking score:**
  ```text
  priority_score = (roi_score * falsifiability_score) / effort_score
  ```
  where `roi_score`, `falsifiability_score`, and `effort_score` are integers in `1..5` (`effort_score`: `1` = easiest, `5` = heaviest). High-payoff, fast-to-falsify, low-effort candidates automatically bubble to the top.

---

## 4. Harvest Execution & Reporting Protocol

1. **Validate existing backlog first:**
   ```bash
   PYTHONDONTWRITEBYTECODE=1 python -I -B scripts/idea_backlog.py validate ideas/backlog.jsonl
   ```
2. **Append up to 3–5 surviving cards (`--source funnel-harvester`):**
   ```bash
   PYTHONDONTWRITEBYTECODE=1 python -I -B scripts/idea_backlog.py add \
     --file ideas/backlog.jsonl \
     --title "<concise falsifiable title>" \
     --target-repo "<owner/repo>" \
     --hypothesis "<1-sentence source-anchored conjecture>" \
     --rough-falsifier "<exact-rational / compiled-binary check + C1-C8 controls>" \
     --track <track1_fix|track2_benchmark|track3_lean_paper> \
     --roi <1-5> --falsifiability <1-5> --effort <1-5> \
     --source funnel-harvester \
     --mission-lane <lane> \
     --controls <C1..C8> \
     --first-unjustified-step "<earliest unverified assumption>"
   ```
   *(Keep `--private` by default; pass `--public` only for sanitized items cleared for `scripts/idea_backlog.py export-wanted`.)*
3. **Emit the Harvest Summary & Updated Funnel Denominators:**
   Run `rank` and `stats` and report:
   - Sources scanned (`repos`, `issues/PRs`, `benchmarks`, `literature [F]/[S]/[U]`, `wanted.json`),
   - Harvest denominator: `candidates_inspected`, `deduplicated_against_backlog_or_ledger` (citing matched `IDEA-NNNN` or `registry/campaign_ledger.json` IDs), and `added_count` (`0..5`),
   - Top ranked queue (`scripts/idea_backlog.py rank --limit 5`) and cumulative **DROP denominators** (`scripts/idea_backlog.py stats`) ready for [`wave-director`](../wave-director/SKILL.md) and fresh-context **cross-family referee** triage.
