---
name: stage0-triage
description: Convergent Two-Filter Screening skill (default fresh-context Referee family): Filter 1 screens practical value, mission-lane fit, ROI, and reality checks (Track 1/2); Filter 2 additively evaluates optional Lean L1 promotion and human-gated Track 3 publication via Parity-First Maturity, live prior-art [F]/[S]/[U] checks, a 10-point rubric, and a 1-page Promotion Memo.
---

# Stage 0 Triage — Convergent Two-Filter Screening & Track Router

> **Core Principle:** **Real practical progress is the goal; a paper is an optional byproduct.** Never treat *"too narrow for a paper"* as a rejection — narrow, clean practical fixes and engineering wins are first-class victories!

Run this skill **before** writing Lean proofs, drafting manuscripts, or opening large refactors. **Default role:** fresh-context Referee family (independent from the Builder that ran [`stage0-discovery`](../stage0-discovery/SKILL.md)) to kill mirages early without stalling practical engineering work.

---

## Filter 1 — Practical Value & Mission Fit (*"Should We Build / Fix This?"*)

Filter 1 decides whether a candidate deserves engineering effort at all. Evaluate all four criteria in order:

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

### Filter 1 Outcomes (Pick Exactly One)

| Outcome | Meaning & Next Action |
| :--- | :--- |
| **`SHIP (Track 1)`** | Real practical win; no formal proof needed. Ship via `L2` failing-first / differential parity tests, upstream CI, `scripts/leak_scan.py`, and DCO `Signed-off-by:`. **Skip Lean and paper gates entirely.** |
| **`SHIP + PROVE (Track 2)`** | Real numerical defect or core invariant meeting the Filter 2 Track 2 cutoff. Run `L2` real-engine probe + `L1` Lean 4 `Spec/`/`Challenge/`/`Witness/`/`Proof/` + Tier A `bubblewrap --paranoid` + SLSA CI + cross-family audit (`0` Blockers/Majors). |
| **`PARK (Out of Lane)`** | Valid observation outside configured `[mission]` lanes. Record a 5-line note and stop. |
| **`DROP (Mirage / Refuted / Low-ROI)`** | Already fixed upstream, refuted by falsifier, microkernel-only with `< 15–20%` end-to-end gain, or Low-ROI Trap (`< 1%` impact + zero safety/generality). Stop immediately. |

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

### Filter 2 — Optional Promotion (Only if Applicable; Never Gates Track 1)
- **Lean `L1` Cutoff Justification:** <(a) silent math defect / (b) core kernel / (c) cross-solver invariant / N/A>
- **Parity-First Maturity Gate:** PASS | NOT_READY | N/A
- **Prior-Art Summary (`[F]`/`[S]`/`[U]`):** <verified citations + quarantined DOIs>
- **10-Point Rubric Score & Hard-Kills:** <0-10>/10; Hard-Kills=<0|list>
- **Venue-Fit Recommendation:** Full Journal | Technical Note | Software Paper | Formal-Methods | Stay Track 1/2
- **Track 3 Promotion Memo / Human Gate:** NOT_APPLICABLE | MEMO_EMITTED_AWAITING_HUMAN_APPROVAL | HUMAN_APPROVED
```
