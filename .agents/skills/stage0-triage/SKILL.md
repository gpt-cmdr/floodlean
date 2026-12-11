---
name: stage0-triage
description: "Convergent Two-Filter Screening skill (default fresh-context Referee family): Filter 1 screens practical value, mission-lane fit, ROI, and reality checks (Track 1/2); Filter 2 additively evaluates optional Lean L1 promotion and human-gated Track 3 publication via Parity-First Maturity, live prior-art [F]/[S]/[U] checks, a 10-point rubric, and a 1-page Promotion Memo. v2.2 adds referee-side control re-runs (C1-C8), evaluator-gaming guardrails, and a mandatory Campaign Ledger that logs every DROP with denominators."
---

# Stage 0 Triage — Convergent Two-Filter Screening & Track Router (FloodProofs v2.2)

> **Core Principle:** **Real practical progress is the goal; a paper is an optional byproduct.** Never treat *"too narrow for a paper"* as a rejection — narrow, clean practical fixes and engineering wins are first-class victories!

Run this skill **before** writing Lean proofs, drafting manuscripts, or opening large refactors. **Default role:** fresh-context Referee family (independent from the Builder that ran [`stage0-discovery`](../stage0-discovery/SKILL.md)) to kill mirages early without stalling practical engineering work.

---

## Filter 1 — Practical Value & Mission Fit (*"Should We Build / Fix This?"*)

Filter 1 decides whether a candidate deserves engineering effort at all. Evaluate all five criteria in order (§1.5 applies whenever automated scoring — performance, parity, or benchmark harnesses — is involved).

> **Epistemic Contract ([`AGENTS.md`](../../../AGENTS.md) §1.7):** An empty `SHIP` list is a valid triage result. Never promote a candidate to fill a quota, and never let a builder's confidence statement substitute for a control result, falsifier output, or recomputed number.

### 1.1 Mission-Lane Fit (`.floodlean.site.toml` `[mission]`)
- **Core lane:** Full build and proof budget.
- **High-leverage adjacent:** Budget **only** if the finding transfers directly to the core lane (reusable math/kernel/test pattern) **OR** fixes a high-impact defect with an active collaborator.
- **Out-of-lane:** Write a 5-line note and **STOP** (`PARK (Out of Lane)`). Never drift off-mission.

### 1.2 Concrete Practical Impact
- **Correctness, conservation, stability, crash, or determinism defects:** Always qualify if real and reproducible.
- **Pure performance / workflow optimizations:** Must demonstrate **`>= 15–20%` end-to-end wall-time or memory gain** on a real representative workload (or **`>= 2x` on a scaling hotspot**; respect `min_e2e_perf_gain_pct` in `.floodlean.site.toml`). **Reject microkernel-only speedups** that fail to move end-to-end metrics.

### 1.3 Effort-to-Value (ROI) Quadrant

| Quadrant | Rough Effort | Policy |
| :--- | :--- | :--- |
| **Quick Win** | `< 1 day` | Ship promptly on Track 1 (or Track 2 if a silent mathematical defect warrants a concise proof). |
| **High-Leverage** | `1–5 days` | Proceed once Reality Check passes; confirm scope before coding. |
| **Deep Investment** | `1–4 weeks` | Confirm end-to-end practical payoff and upstream maintainer appetite *before* committing full effort. |
| **Low-ROI Trap** | High effort + `< 1%` practical impact + zero safety/generality | **DROP immediately.** |

### 1.4 Reality Check (Anti-Mirage Gate)
1. **Upstream git/issue check:** Verify the issue is not already fixed, reverted, or superseded on the upstream repository's active branch or issue/PR tracker.
2. **Exact-rational / Python falsifier:** Test the conjectured defect or invariant across boundary cases (zero depth, crown transition, dry beds, extreme aspect ratios, negative/zero denominators). If the falsifier refutes the conjecture, stop immediately.
3. **Live compiled-binary check:** Reproduce the defect or profile the hotspot on the **unmodified compiled upstream binary** (never a toy re-implementation!) on at least one realistic input case.
4. **Control re-run (referee-side):** Independently re-run at least one of the candidate's named adversarial control objects (`C1`–`C8`, [`stage0-discovery`](../stage0-discovery/SKILL.md) §4a) from the frozen control set — both the sensitivity and the proves-too-much check where applicable. Any `FALSELY-CLEARED` result, or a named control the builder skipped without an `N/A + reason`, is an automatic `DROP (Refuted)`.
5. **Startup & step-growth check (`C8`):** For any candidate touching initialization, first-step logic, `MinRouteStep` / fixed-step behaviour, or timestep growth, re-run `C8` ([`stage0-discovery`](../stage0-discovery/SKILL.md) §4a). Any `L1` sign or monotonicity claim must arrive with a paired step-magnitude or extreme-parameter `L2` probe; a sign proof alone does not bound jump magnitude.
6. **First unjustified step (referee-side):** Locate the earliest unjustified step yourself before reading the builder's `first_unjustified_step`, then compare. If the builder's named step is *later* than yours, record it in the triage record; the claim cannot leave `HYPOTHESIS` until that step is backed by a source line, falsifier output, or kernel-checked lemma.

### 1.5 Evaluator-Gaming Guardrails (Performance, Parity & Any Automated Scoring)

Optimizers and agents exploit their evaluators. Georgiev, Gómez-Serrano, Tao & Wagner (arXiv:2511.02864) document a "cheating phenomenon" that includes a "leaky verifier when approximating global constraints such as positivity by discrete versions of them" and candidates that "exploited the numerical integration methods in our scoring function". In solver work, **the evaluator is the benchmark harness**: a "speed-up" can be bought by loosening tolerances, checking mass balance only at report steps, or masking dry cells.

1. **Freeze the evaluator first.** Benchmark decks, metrics, tolerances, and the control set are committed and SHA-256-hashed **before** the optimization or agent search begins; the hash goes in the triage record. Editing the evaluator mid-campaign restarts the campaign.
2. **Tolerance parity.** Baseline and candidate run with identical convergence tolerances, iteration caps, timestep bounds, output intervals, and build flags. A speed-up that changes any of these is a *configuration* change, not an algorithmic win.
3. **Conservation checked every step.** Mass/volume balance and positivity are checked at **every computational step** (or with a rigorous bound between steps) — never only at report intervals or sampled cells, the hydraulic analogue of a leaky discrete positivity check.
4. **Cascade + hold-out decks.** Evaluate cheap cases first (toy deck → controls `C1`–`C8` → regression decks) and keep a **hold-out deck set** the optimizer or agent never sees; a win must reproduce on it.
5. **Restrict the search space.** Constrain tunables to physically admissible ranges and fixed discretizations; irregular parameter choices that only win at a tolerance edge are suspect.
6. **"Impossibly good" tripwire.** Any result `> 2x` end-to-end, any residual that drops by orders of magnitude, or any solution sitting exactly at a tolerance boundary triggers mandatory `R-D` (float & tolerance) and `R-F` (evidence & numbers) review ([`adversarial-referee`](../adversarial-referee/SKILL.md) §1a) before it may be reported.
7. **No trivial attractors.** Reject candidates that win by doing less (skipping output, collapsing to a dry or steady state, disabling a structure): check output completeness and wetted-extent parity.
8. **Exact re-check.** Any invariant claimed behind a performance change is re-checked with the exact-rational falsifier, not only with the floating-point benchmark.

### 1.6 Single-Variable Residual Isolation (Mandatory After Any Fix That Leaves a Residual)

Whenever an empirical residual remains after a fix, vary **exactly one** diagnostic knob at a time — `MINIMUM_STEP`, a fixed small step all the way through the run, or the initial state — to separate **startup artifacts** from **mid-run physics** *before* changing or replacing the primary fix. Record each one-knob run (knob, value, residual) in the triage record. Never change the primary fix and a diagnostic knob in the same run. Full procedure: [`empirical-diff-probe`](../empirical-diff-probe/SKILL.md) §6.

### Filter 1 Outcomes (Pick Exactly One)

| Outcome | Meaning & Next Action |
| :--- | :--- |
| **`SHIP (Track 1)`** | Real practical win; no formal proof needed. Ship via `L2` failing-first / differential parity tests, upstream CI, `scripts/leak_scan.py`, and DCO `Signed-off-by:`. **Skip Lean and paper gates entirely.** |
| **`SHIP + PROVE (Track 2)`** | Real numerical defect or core invariant meeting the Filter 2 Track 2 cutoff. Run `L2` real-engine probe + `L1` Lean 4 `Spec/`/`Challenge/`/`Witness/`/`Proof/` + Tier A `bubblewrap --paranoid` + SLSA CI + cross-family audit (`0` Blockers/Majors). |
| **`PARK (Out of Lane)`** | Valid observation outside configured `[mission]` lanes. Record a 5-line note and stop. |
| **`DROP (Mirage / Refuted / Low-ROI)`** | Already fixed upstream, refuted by falsifier or control (`FALSELY-CLEARED`), evaluator-gaming guardrail failure, microkernel-only with `< 15–20%` end-to-end gain, or Low-ROI Trap (`< 1%` impact + zero safety/generality). Stop immediately — and log it in the Campaign Ledger. |

---

## Filter 2 — Optional Promotion to Lean (`L1`) or Publication (`Track 3`)

> **Strictly Additive Rule:** Filter 2 **NEVER** blocks or delays shipping a clean Track 1 PR! Only evaluate Filter 2 after Filter 1 passes (`SHIP` / `SHIP + PROVE`).

### 2.1 Track 2 (`+ Lean L1`) Cutoff
Reserve Lean `L1` formal proofs strictly for high-signal targets:
- **(a) Silent mathematical defects:** Non-monotonicity, conservation loss, stability threshold bypasses, or tabulated/inverse lookup incoherence.
- **(b) Core solver kernels, limiters, or preconditioners:** Load-bearing numerical equations reused across runs and networks.
- **(c) Cross-solver invariants:** Abstract theorems (`RatingCertificate`, `GraphEnergy`, `CrossTableCoherence`) reusable across multiple engines.

Keep routine refactors, I/O codecs, build/CI fixes, and classical speedups on fast **Track 1 (`L2` parity tests only)**. When proving on Track 2, **default to `L1 + L2`** unless `L4` IEEE-754 rounding error itself is the scientific point.

### 2.2 Track 3 (`+ Paper / Technical Note / Software Paper`) Promotion — **HUMAN-GATED!**

Never begin drafting a Track 3 manuscript or PDF unless ALL five sub-gates below pass and a human explicitly approves:

#### (1) Maturity / Parity-First Gate
- A **real implementation** exists in the target solver or library (not a toy hand-fused microbenchmark loop).
- **Wide representative parity / qualification** passes across realistic decks or workloads (not a single cherry-picked synthetic deck).
- The upstream design/API is **stable** (no active churn invalidating measurements).
- Any claimed Lean theorems are **already frozen** (`Spec/` + `Witness/` + `Proof/` green on Tier A or reproducible Tier B).

#### (2) Live Prior-Art Check (`[F]`/`[S]`/`[U]` + DOI Quarantine)
Query primary APIs directly (Crossref, DataCite, arXiv, and upstream issue/PR trackers) and tag every source honestly:
- **`[F]` (Fetched):** Primary page, API record, or PDF fetched and verified directly.
- **`[S]` (Search snippet):** Seen in search results only (e.g., publisher returned HTTP 403). Must be human-confirmed in a browser before citing.
- **`[U]` (Unverified):** Not reached. Quarantine it — **never** cite a `[U]` item as a confirmed finding or reference.
- **DOI Quarantine:** Any DOI returning 404, title similarity `< 0.90`, first-author mismatch, or year discrepancy `> 1` goes into a quarantine note and is removed from `references.bib` until verified.
- **Upstream & Sibling Formalizations:** Verify whether an upstream issue/PR, published solver manual, or sibling formalization (e.g., `swmm5-xsect-lean`) already resolves or documents the exact phenomenon.

#### (3) 10-Point Positive Rubric (0–2 Each; Require `>= 7/10` + Zero Hard-Kills)

Score each dimension `0` (absent), `1` (partial), or `2` (strong):

1. **Maintainer Surprise / Non-Obviousness (`0–2`):** Would experienced solver maintainers be genuinely surprised by the mechanism or counterexample?
2. **Cross-Solver Generality (`0–2`):** Does the defect pattern, invariant, or mitigation transfer across multiple engines or numerical schemes?
3. **Empirical Consequence or Sharp Counterexample (`0–2`):** Is there a crisp, reproducible real-engine failure, stability cliff, or substantial end-to-end workload win?
4. **Non-Triviality of Formal Spec/Proof (`0–2`):** Does the formalization capture a non-trivial numerical/logical subtlety (not textbook algebra)? *(Score `0–2` on engineering/software contribution depth for pure software papers.)*
5. **Public End-to-End Reproducibility (`0–2`):** Are open-licensed data and a public reproducer harness planned from Stage 0, along with an explicit external attribution and co-author consent plan?

**Automatic Hard-Kills (override score → stay Track 1/2 or DROP):**
- Comparing a naive hand-written loop against an unoptimized baseline or misconfigured build flags instead of the real upstream compiler/engine (`-O3`, matched tolerances, identical hardware).
- Re-proving a classical textbook algorithm with no real solver defect, no non-trivial edge case, and no formal-methods contribution.
- Live upstream reproduction shows `< 1%` practical impact **and** zero safety, conservation, or theoretical generality.
- Refuted conjecture or already fixed/superseded upstream.

#### (4) Venue-Fit Router
Route qualifying candidates honestly to the smallest fitting format:
- **Full Journal Article** (*WRR*, *EMS*, *JHE*, *ACM TOMS*) — major multi-engine or deep scientific/numerical contribution.
- **Technical Note** (*EMS*, *JHE*) — sharp, self-contained solver defect, counterexample, or verified fix.
- **Software Paper** (*JOSS*, *SoftwareX*) — mature, tested, open-source engineering/tooling release.
- **Formal-Methods Venue** (*CPP*, *ITP*) — genuine theorem-proving methodology, reusable formalization framework, or subtle float/kernel proof.
- **Stay Track 1/2 proudly with zero paper** — default whenever rubric `< 7/10` or publication adds no value beyond a clean upstream PR.

#### (5) Mandatory Human Gate — 1-Page Track 3 Promotion Memo
If a candidate passes sub-gates (1)–(4), emit a concise **1-page Track 3 Promotion Memo** summarizing the Parity-First evidence, `[F]`/`[S]`/`[U]` prior-art check, 10-point score breakdown, target venue, reproducibility/attribution plan, and open risks.

> **STOP RULE:** **NEVER start drafting a Track 3 manuscript or rendering a PDF until a human explicitly approves Track 3!**

---

## Required Stage 0 Output Record

Record this concise triage decision before proceeding to implementation, proving, or human escalation:

```markdown
### Filter 1 — Practical Value & Mission Fit
- **Filter 1 Verdict:** SHIP (Track 1) | SHIP + PROVE (Track 2) | PARK (Out of Lane) | DROP (Mirage / Refuted / Low-ROI)
- **Track:** Track 1 | Track 2 | Track 3 (Human-Gated)
- **Target Repo / Engine / Commit:** <owner/repo@sha>
- **Lane Fit:** Core | High-Leverage Adjacent (transfer / collaborator) | Out-of-Lane
- **Practical Impact & ROI Quadrant:** <defect or >=15-20% e2e gain> | Quick Win (<1d) | High-Leverage (1-5d) | Deep Investment (1-4w) | Low-ROI Trap
- **Reality Check:** Upstream git/issue=<clean|fixed>; Falsifier=<PASS|FAIL|N/A>; Live compiled binary=<REPRODUCED|CLEAN|N/A>
- **Controls Re-Run (`ID → result`):** <e.g. C2 → NOT-CLEARED; C4 → FLAGGED | N/A + reason>
- **`first_unjustified_step`:** builder=<text>; referee=<text>; agree=<yes|no — referee's is earlier>
- **Claim Status:** HYPOTHESIS | REFUTED | SURVIVED-CONTROLS | REVIEWED | KERNEL-VERIFIED (EXACT ARITHMETIC) | HANDED-OVER (HUMAN EXPERT)
- **Evaluator Hash & Guardrails (§1.5, if scored):** evaluator_sha256=<hex|N/A>; tolerance parity=<yes|no>; conservation=<every step|sampled → DROP>; hold-out=<reproduced|not run>

### Filter 2 — Optional Promotion (Only if Applicable; Never Gates Track 1)
- **Lean `L1` Cutoff Justification:** <(a) silent math defect / (b) core kernel / (c) cross-solver invariant / N/A>
- **Parity-First Maturity Gate:** PASS | NOT_READY | N/A
- **Prior-Art Summary (`[F]`/`[S]`/`[U]`):** <verified citations + quarantined DOIs>
- **10-Point Rubric Score & Hard-Kills:** <0-10>/10; Hard-Kills=<0|list>
- **Venue-Fit Recommendation:** Full Journal | Technical Note | Software Paper | Formal-Methods | Stay Track 1/2
- **Track 3 Promotion Memo / Human Gate:** NOT_APPLICABLE | MEMO_EMITTED_AWAITING_HUMAN_APPROVAL | HUMAN_APPROVED
```

---

## Campaign Ledger (Mandatory; Negatives Logged With the Same Rigor as Hits)

Every Stage 0 campaign appends **one record per candidate** — including `DROP`, `PARK`, `REFUTED`, `FALSELY-CLEARED`, abandoned lines from the Dead-End Log, and campaigns where **nothing survived** — to a domain ledger (e.g. `registry/stage0_ledger.jsonl` or the adopter's equivalent). A campaign with zero survivors still appends a campaign-summary record with its denominators.

```json
{"campaign": "<id>", "candidate": "D-07", "pattern": "Math #4", "controls": {"C2": "FALSELY-CLEARED"},
 "first_unjustified_step": "<text>", "status": "REFUTED", "outcome": "DROP (Mirage / Refuted / Low-ROI)",
 "reason": "<one line>", "evaluator_sha256": "<hex or null>", "attempts": 3, "selected_from": 1,
 "autonomy": "AI-proposed / human-triaged", "accountable_human": "<name or handle>", "date": "<YYYY-MM-DD>"}
```

**Anti-reporting-bias rules.**
1. **Denominators always.** Any public statement of a win cites the campaign denominator (`k` surviving of `n` candidates, plus attempts per candidate).
2. **Disclose best-of-N.** If a reported result was selected from multiple runs, seeds, or agent attempts, state `N` (`selected_from`).
3. **Dead ends are results.** A line that dies at a known wall is logged with *where* it died ("clean negative result"), never silently dropped.
4. **Autonomy & credit labels** on every surviving item: `AI-proposed`, `AI-proved (kernel)`, `human-AI`, or `human` — plus the human accountable for the claim.
5. **No announcement before gates.** No public post, issue comment, or preprint claiming a defect, fix, or theorem until the claim-map and cross-family referee gates for its track have passed.

*(Motivated by the selection-bias disclaimer on the community Erdős-problems AI-contributions wiki, the "share the results on all problems we tried" commitment in arXiv:2511.02864, and the failure census and best-of-N disclosure in arXiv:2602.10177 / arXiv:2602.21201.)*
