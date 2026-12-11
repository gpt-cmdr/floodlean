---
name: idea-intake
description: "30-second zero-friction wide-funnel capture skill (Skill 8): turns 1-sentence observations, bug hunches, screenshots, benchmark anomalies, or paper links into schema-validated IDEA-NNNN records via scripts/idea_backlog.py add (or .github/ISSUE_TEMPLATE/idea_intake.yml) with zero blocking ceremony."
---

# Idea Intake — 30-Second Zero-Friction Wide-Funnel Capture (Skill 8 · FloodProofs v2.2)

Use this skill the moment a solver bug hunch, numerical edge case, benchmark anomaly, screenshot artifact, or literature clue surfaces during active work. Capture it into a structured `IDEA-NNNN` backlog record in **under 30 seconds**, then return immediately to your current task without derailing engineering focus.

> **Practical-Progress-First Principle:** **Real practical progress is the goal; a paper is an optional byproduct.** Capture narrow practical fixes (`track1_fix`), benchmark bottlenecks (`track2_benchmark`), and formalization candidates (`track3_lean_paper`) with equal ease — never filter out a high-value practical fix at intake just because it is not a paper!

> **Epistemic Guardrail:** Intake is **zero-ceremony capture, never verification**. Every captured item enters at `status = "intake"` (`HYPOTHESIS`). Before shipping or claiming any result, it must still face adversarial controls `C1-C8` ([`stage0-discovery`](../stage0-discovery/SKILL.md) §4a), a fresh-context **cross-family referee** ([`stage0-triage`](../stage0-triage/SKILL.md) and [`adversarial-referee`](../adversarial-referee/SKILL.md)), and honest **DROP denominators** (`scripts/idea_backlog.py drop` and `scripts/idea_backlog.py stats`).

---

## 1. Accepted Raw Triggers (One Sentence Is Enough)

Do not wait until you have a finished proof or full benchmark suite to record a lead. Trigger `idea-intake` from any of:

1. **Code-reading or solver hunch:** A suspicious branch threshold, missing denominator guard, or clamp asymmetry noticed at `file:line`.
2. **Benchmark or CI anomaly:** Unexpected wall-time stall, memory spike, excessive solver iterations, or batch-scaling drop on a real deck.
3. **Screenshot, hydrograph plot, or log snippet:** First-step (`t = 0`) surcharge spike, dry-cell volume drift, or wet/dry oscillation visible in output diagnostics.
4. **Paper, preprint, or reference manual link:** An arXiv, *WRR*, *EMS*, or *JHE* equation, counterexample, or numerical scheme worth testing on a mission-lane engine.
5. **Public community submission:** An external contributor or collaborating agent filing an issue via [`.github/ISSUE_TEMPLATE/idea_intake.yml`](../../../.github/ISSUE_TEMPLATE/idea_intake.yml) (`idea-intake` label).

---

## 2. 30-Second Capture Workflow (`scripts/idea_backlog.py add`)

Run **three fast checks** in your head (no rabbit-hole coding!), then invoke `scripts/idea_backlog.py add`:

1. **Tag `[mission]` lane fit (`.floodlean.site.toml`):**
   - `core` (or configured `core_lane`, e.g. `open-hydraulics-solver`) -> full downstream probe budget.
   - `adjacent` (or configured `adjacent_lanes`, e.g. `terrain-preprocessing`) -> conditional transfer/collaborator budget.
   - `out-of-lane` -> respect `out_of_lane_policy = "note-and-stop"`: capture a 5-line note or immediately `drop` with `--reason "Out of configured [mission] lane"` and **STOP**.
2. **Name a concrete `rough_falsifier` + candidate control (`C1-C8`):**
   - State the fastest test that could *disprove* the hunch in minutes (exact-rational boundary sweep, unmodified compiled-binary reproducer, or profiling counter) and nominate at least one shared control from `C1-C8` (`C1` high-mu slot, `C2` dry high-ground cell, `C3` zero/NaN pivot, `C4` non-monotone structure rating, `C5` reversing flow, `C6` precision cliff, `C7` restart round-trip, `C8` startup `t = 0` & step-growth jump).
3. **Assign rough 1–5 integer triage scores & initial track:**
   - `roi_score` (`1–5`, higher = bigger practical correctness, conservation, or end-to-end speedup payoff)
   - `falsifiability_score` (`1–5`, higher = faster, sharper minutes-scale falsifier)
   - `effort_score` (`1–5`, **lower = easier**: `1` = `< 0.5d`, `2` = `< 1d`, `3` = `1–5d`, `4` = `1–2w`, `5` = `2–4w+`)
   - `estimated_track`: `track1_fix` | `track2_benchmark` | `track3_lean_paper`

### Exact CLI Command (Zero Bytecode, Stdlib Only)

```bash
PYTHONDONTWRITEBYTECODE=1 python -I -B scripts/idea_backlog.py add \
  --file ideas/backlog.jsonl \
  --title "Short 1-line summary of the hunch or anomaly" \
  --target-repo "HydroCouple/openswmm.engine" \
  --hypothesis "Conjecture: 1-sentence testable observation or failure mechanism." \
  --rough-falsifier "Exact-rational sweep + unmodified binary repro against controls C4, C8." \
  --track track1_fix \
  --roi 5 \
  --falsifiability 5 \
  --effort 2 \
  --source manual-observation \
  --mission-lane open-hydraulics-solver \
  --controls C4,C8 \
  --first-unjustified-step "Unread downstream submergence clamp in link routing source."
```

*(Adopters keeping a private local backlog outside git commits can set `FLOODPROOFS_IDEAS_FILE=.floodproofs.ideas.jsonl` or pass `--file .floodproofs.ideas.jsonl`; see [`ideas/README.md`](../../../ideas/README.md).)*

---

## 3. Canonical `IDEA-NNNN` Field Contract

`scripts/idea_backlog.py add` automatically validates and writes all 13 required schema fields (plus `public: false` by default so unvetted hunches never leak into public exports):

| Field | Constraint | Description |
| :--- | :--- | :--- |
| `id` | `IDEA-NNNN` | Auto-incremented unique identifier (`IDEA-0001`, `IDEA-0002`, ...). |
| `title` | Non-empty string | Concise 1-line summary of the candidate idea. |
| `target_repo` | Non-empty string | Target `owner/repo` solver, benchmark, or domain repository. |
| `hypothesis` | Non-empty string | Concrete 1-sentence observation or falsifiable conjecture. |
| `rough_falsifier` | Non-empty string | Fastest failing-first check + candidate `C1-C8` controls. |
| `estimated_track` | `track1_fix` \| `track2_benchmark` \| `track3_lean_paper` | Initial routing estimate (practical PR vs. benchmark/Lean pack vs. human-gated paper). |
| `roi_score` | Integer `1..5` | Estimated practical engineering or scientific payoff (`5` = highest). |
| `falsifiability_score` | Integer `1..5` | Ease and speed of decisive falsification (`5` = minutes-scale check). |
| `effort_score` | Integer `1..5` | Estimated engineering/proof effort (**lower = easier**, `1` = `< 0.5d`). |
| `status` | `intake` → `triaging` → `active` → `shipped` \| `dropped` | Lifecycle state (`add` defaults to `intake`). |
| `source` | Non-empty string | Trigger origin (`manual-observation`, `benchmark-anomaly`, `paper-link`, `github-issue`, `funnel-harvester`). |
| `created_at` | ISO-8601 UTC | Automatic timestamp (`YYYY-MM-DDTHH:MM:SSZ`). |
| `mission_lane` | Non-empty string | Lane tag matched against `[mission]` in `.floodlean.site.toml`. |

---

## 4. Non-Negotiable Hygiene & Denominator Rules

1. **Zero secrets or private paths:** Never paste API tokens, internal hostnames, private repo URLs, local drive paths, client names, or unreleased upstream review data (`MAINTAINER-ATTRIBUTION-HOLD`) into public issues or `--public` backlog records. `scripts/idea_backlog.py validate` and `export-wanted` run a best-effort automated secret, path, hostname, email, and optional `--denylist` (`$FLOODPROOFS_LEAK_DENYLIST`) scan before emitting `floodlean-wanted/1` JSON; human review is still required before publishing.
2. **Never delete refuted ideas — always record `DROP` denominators:** If an `intake` idea turns out to be already fixed upstream or refuted by a 2-minute probe, transition it cleanly via `scripts/idea_backlog.py drop IDEA-NNNN --reason "..."` rather than deleting the JSONL line, preserving honest conversion and **DROP denominators** in `scripts/idea_backlog.py stats`.
3. **Immediate handoff:** Let [`wave-director`](../wave-director/SKILL.md) pull ranked `intake` items (`scripts/idea_backlog.py rank`) in batches for parallel falsification and **cross-family referee** screening.
