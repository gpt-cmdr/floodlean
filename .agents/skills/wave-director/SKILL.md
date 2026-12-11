---
name: wave-director
description: "Optimistic parallel churn and fast-kill orchestrator skill (Skill 10): pulls top N ready IDEA-NNNN items via scripts/idea_backlog.py rank, launches parallel Stage 0/1 falsifier probes against C1-C8 controls, routes survivors to fresh-context cross-family Referees, logs every DROP with denominators, and promotes winners along Track 1, Track 2, or human-gated Track 3 under a hard <= 3 round cap."
---

# Wave Director — Optimistic Parallel Churn & Fast-Kill Orchestrator (Skill 10 · FloodProofs v2.2)

Use this skill to turn a stocked `IDEA-NNNN` backlog into continuous, high-rigor engineering and verification output. `wave-director` combines **wide optimistic parallel exploration** at Stage 0/1 with **ruthless fast-kill falsification**, **fresh-context cross-family refereeing**, and **strict denominator accounting**.

> **Practical-Progress-First Principle:** **Real practical progress is the goal; a paper is an optional byproduct.** Ship verified practical fixes fast on Track 1, add `L2` benchmarks or `L1` Lean packs on Track 2 only where they earn their keep, and hold Track 3 manuscripts behind an explicit human gate.

> **Core Loop Invariant:**
> ```text
> Optimistic Parallel Probes (Builder Family A)
>   --> Fast-Kill against Controls C1-C8 + Live Binary Reality Check
>   --> Fresh-Context Cross-Family Referee (Referee Family B != Builder Family A)
>   --> Mandatory DROP Denominators (scripts/idea_backlog.py drop / stats + Campaign Ledger)
>   --> Clean Track 1 / Track 2 / Human-Gated Track 3 Promotion (<= 3 rounds max)
> ```

---

## 1. Phase 1 — Pull Top `N` Ready Ideas & Freeze Evaluators

1. **Rank ready candidates deterministically (`priority_score = (roi_score * falsifiability_score) / effort_score`):**
   ```bash
   PYTHONDONTWRITEBYTECODE=1 python -I -B scripts/idea_backlog.py rank --file ideas/backlog.jsonl --limit 4
   ```
2. **Transition selected batch (`N` items, typically `2–5`) to `triaging`:**
   ```bash
   PYTHONDONTWRITEBYTECODE=1 python -I -B scripts/idea_backlog.py transition IDEA-NNNN --to triaging --file ideas/backlog.jsonl
   ```
3. **Freeze evaluators and shared controls first ([`stage0-triage`](../stage0-triage/SKILL.md) §1.5):** Before launching parallel workers, commit and SHA-256-hash any benchmark harness, tolerance configuration, hold-out deck list, and the shared adversarial control catalog `C1-C8`. Never edit an evaluator mid-wave.

---

## 2. Phase 2 — Optimistic Parallel Stage 0/1 Falsifier Probes (Fast-Kill)

Dispatch isolated parallel probe workers (Builder Family A, separate worktrees or scratch directories, zero mutation of frozen `domains/` packs) — one worker per `IDEA-NNNN` — each executing a **time-boxed failing-first falsification protocol**:

1. **Upstream reality check:** Confirm on the target repository's active branch and issue/PR tracker that the defect or optimization is not already fixed, reverted, or superseded.
2. **Exact-rational / Python falsifier:** Probe boundary regimes (dry bed, zero/NaN denominator, crown surcharge threshold, reversing sign flip, extreme aspect ratio) before writing solver patches.
3. **Unmodified compiled-binary reproducer:** Reproduce the failure or profile end-to-end runtime/memory on the **real compiled upstream engine** (never a toy hand-written microloop). Pure performance ideas failing `min_e2e_perf_gain_pct` (`>= 15–20%` end-to-end in `.floodlean.site.toml`) die immediately.
4. **Adversarial controls `C1-C8` + Sibling-Operator Sweep:**
   - Run named controls from `C1-C8` (both sensitivity `FLAGGED` and proves-too-much `NOT-CLEARED`; mandatory `C8` startup `t = 0` & step-growth check for transient solvers).
   - If a branch-boundary or regime-switch discontinuity is confirmed in one hydraulic operator, automatically run the **Sibling-Operator Sweep** ([`stage0-discovery`](../stage0-discovery/SKILL.md) §2a) across sibling structures and queue confirmed siblings via [`idea-intake`](../idea-intake/SKILL.md) as independent PR items.
5. **Fast-Kill on Refutation:** Any candidate hitting `FALSELY-CLEARED`, failing live binary reproduction, or landing in a Low-ROI Trap is terminated on the spot — zero sunk-cost rationalization — and logged with its failure reason (`scripts/idea_backlog.py` serializes concurrent writes via an advisory `.lock` file and unique atomic temp files, or workers may report verdicts back to the orchestrator to record):
   ```bash
   PYTHONDONTWRITEBYTECODE=1 python -I -B scripts/idea_backlog.py drop IDEA-NNNN \
     --file ideas/backlog.jsonl \
     --control "C2 -> FALSELY-CLEARED" \
     --reason "Refuted on dry high-ground control C2 during Wave probe (dropped k of N probed)."
   ```

---

## 3. Phase 3 — Fresh-Context Cross-Family Referee Gate

Survivors of Phase 2 **never self-promote**. Route every surviving candidate immediately to a **fresh-context cross-family referee** (`Builder Family A != Referee Family B`, mapped via `[review.roles]` in `.floodlean.site.toml`):

1. **Stage 0 Triage Referee ([`stage0-triage`](../stage0-triage/SKILL.md)):**
   - Supply **only** the immutable commit/diff, raw probe logs, frozen control outputs, and `first_unjustified_step` — zero persuasive builder chat history.
   - Referee independently re-runs at least one `C1-C8` control, locates `first_unjustified_step` blind before comparing, checks Evaluator-Gaming Guardrails (every-step conservation, tolerance parity, hold-out deck reproduction), and assigns Filter 1 (`SHIP (Track 1)`, `SHIP + PROVE (Track 2)`, `PARK (Out of Lane)`, or `DROP`) plus optional additive Filter 2.
2. **Pre-Merge / Pre-Release Adversarial Referee ([`adversarial-referee`](../adversarial-referee/SKILL.md)):**
   - Required before merging any Track 2 pack or releasing any Track 3 draft: dispatch blind failure-mode lanes `R-A`..`R-F` (`R-A` never merged; audits the `Spec/` Abstraction & Placeholder Ledger line by line) plus `R-0` statement-alone re-derivation and negation attempt.
   - Validate the emitted review receipt mechanically with `scripts/pre_pr_check.py --review-receipt <receipt.json>` (adding `--min-receipt-schema 2` for Track 2/3 and `--require-c8` when `R-E` / transient stepping is touched).
   - Any referee `DROP` or `REJECT` transitions immediately via `scripts/idea_backlog.py drop` with its exact lane/control reason.

---

## 4. Phase 4 — Track Routing, Execution & DROP Denominators

Transition referee-cleared survivors to `active` (`scripts/idea_backlog.py transition IDEA-NNNN --to active`) and execute along the smallest fitting track:

| Track | Backlog Enum | Execution & Gate Path | Completion Transition |
| :--- | :--- | :--- | :--- |
| **Track 1** | `track1_fix` | Failing-first `L2` regression/parity test + minimal `< 250`-line diff ([`upstream-pr-etiquette`](../upstream-pr-etiquette/SKILL.md)) + `scripts/pre_pr_check.py` (0 leaks, DCO `Signed-off-by:`). **Zero Lean or paper delay.** | `transition IDEA-NNNN --to shipped --outcome-ref <pr-or-sha>` |
| **Track 2** | `track2_benchmark` | Paired real-engine `L2` probe/benchmark ([`empirical-diff-probe`](../empirical-diff-probe/SKILL.md), Single-Variable Residual Isolation) + isolated `domains/<name>/` Lean 4 `v4.36.0` pack ([`lean-formalize-and-gate`](../lean-formalize-and-gate/SKILL.md), Abstraction & Placeholder Ledger, non-vacuity `Witness/`, `GATE_PARANOID=1 bash gate/gate.sh --domain domains/<name>`, Tier A SLSA CI, `"What Lean Does NOT Prove"` table, schema-2 cross-family receipt). | `transition IDEA-NNNN --to shipped --outcome-ref <pr-or-cert>` |
| **Track 3** | `track3_lean_paper` | All Track 2 gates **plus** Filter 2 Parity-First Maturity, live `[F]`/`[S]`/`[U]` prior-art check, `>= 7/10` 10-Point Positive Rubric (`0` hard-kills), **1-page Track 3 Promotion Memo + explicit human approval**, `CLAIM_MAP.md`, `verify_citations.py --live`, and [`paper-claim-map-and-pdf`](../paper-claim-map-and-pdf/SKILL.md) raw-byte hygiene in `floodproofs-preprints`. | `transition IDEA-NNNN --to shipped --outcome-ref <preprint-id>` |

### Mandatory Wave Denominator & Campaign Ledger Discipline

At the end of every wave — **including waves with zero survivors** — print and record full **DROP denominators**:

```bash
PYTHONDONTWRITEBYTECODE=1 python -I -B scripts/idea_backlog.py stats ideas/backlog.jsonl
```

Mirror every candidate outcome (`SHIP`, `DROP`, `PARK`, `REFUTED`, `HANDED-OVER (HUMAN EXPERT)`) together with `k` surviving of `n` probed and `selected_from` best-of-N disclosure into the domain Campaign Ledger (`registry/stage0_ledger.jsonl` or `registry/campaign_ledger.json` for public FloodProofs campaigns). Never report a wave's wins without its denominator.

---

## 5. Hard Round Caps & Human Escalation Rules

1. **Hard `<= 3` round cap:** Enforce **at most 3 prover rounds** (or `<= 15 min` gate wall-time, [`lean-formalize-and-gate`](../lean-formalize-and-gate/SKILL.md) §1 rule 4) and **at most 3 builder-referee review rounds** (`AGENT_COLLAB.md` `max_rounds: 3`). Never weaken a frozen `Spec/` or loop endlessly to manufacture agreement. When a candidate hits round 3/3 or two quiet passes with unresolved irreducible uncertainty, declare `SATURATED`, stop iterating, and emit a 1-page **Human Handover Memo** (`HANDED-OVER (HUMAN EXPERT)`).
2. **Escalate to the accountable human ONLY for:**
   - **Strategic pivots:** Changing `[mission]` lanes, altering frozen specifications, or committing multi-week Deep Investment budgets.
   - **CLAs & maintainer attribution consent:** Signing any Contributor License Agreement (CLA) or releasing `MAINTAINER-ATTRIBUTION-HOLD` diagnostics for external manuscripts ([`upstream-pr-etiquette`](../upstream-pr-etiquette/SKILL.md) §§1a–2).
   - **Track 3 Promotion & final public release:** Approving a 1-page Track 3 Promotion Memo, posting external upstream PRs/issues, merging to `main`, or publishing preprints and `wanted.json` releases.
