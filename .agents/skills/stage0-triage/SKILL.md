---
name: stage0-triage
description: Route any task into Track 1 (Engineering PR), Track 2 (Verified Bug Fix), or Track 3 (Academic Paper); run live Crossref/arXiv prior-art checks with [F]/[S]/[U] evidence tags, hunt falsifiers, and kill non-papers early.
---

# Stage 0 Triage — 3-Track Router, Prior-Art Check & Early Kill Gate

Run this skill **before** writing Lean proofs, drafting manuscripts, or opening large refactors. Its job is to prevent proof theater, prevent stalling routine engineering PRs, and kill non-papers before spending hours polishing a dead hypothesis.

## 1. Classify Into Exactly One Track

| Track | Scope | Mandatory Gates | What to Skip |
| :--- | :--- | :--- | :--- |
| **Track 1 — Engineering PR** | Performance work, API cleanups, build/CI fixes, pure-Rust/Python/C++ refactors, or routine bugs without formal-proof claims. | Failing-first / differential parity tests (`L2`), upstream CI, `scripts/leak_scan.py`, DCO `Signed-off-by:`. | **Skip Lean and paper gates entirely.** Never block a clean engineering PR on formal-methods ceremony. |
| **Track 2 — Verified Bug Fix / Numerical Invariant** | Numerical defect, conservation/monotonicity/continuity invariant, or rating-curve / timestep-limiter specification with a machine-checked theorem. | `L2` failing-first real-engine probe + `L1` Lean 4 spec/witness/proof + Tier A `bubblewrap --paranoid` + SLSA CI + cross-family adversarial audit (`0` Blockers/Majors). | Skip journal formatting / preprint submission unless explicitly promoted to Track 3. |
| **Track 3 — Academic Paper / Technical Note** | Publishable paper, technical note, or preprint making scientific, benchmark, or formal-verification claims. | **Live Stage 0 prior-art check FIRST**, then Track 2 (if proving), `CLAIM_MAP.md`, live DOI verification, SHA-256 raw logs, `"What Lean Does NOT Prove"`, `AI_DISCLOSURE.md`, cross-family `ACCEPT`, explicit co-author consent. | Nothing — full pipeline required. |

## 2. Live Prior-Art & Novelty Check (Mandatory First Step for Track 3; Recommended for Track 2)

Before claiming anything is new, query primary APIs directly (Crossref, DataCite, arXiv, and upstream issue/PR trackers):

1. **Tag every source honestly:**
   - **`[F]` (Fetched):** Primary page, API record, or PDF fetched and verified directly.
   - **`[S]` (Search snippet):** Seen in search results only (e.g., publisher returned HTTP 403). Must be human-confirmed in a browser before citing.
   - **`[U]` (Unverified):** Not reached. Quarantine it — **never** cite a `[U]` item as a confirmed finding or reference.
2. **Quarantine failed DOIs immediately:** Any DOI returning 404, title similarity `< 0.90`, first-author mismatch, or year discrepancy `> 1` goes into a quarantine note and is removed from `references.bib` until verified.
3. **Check upstream and community repositories:** Verify whether an upstream issue, PR, or sibling formalization (e.g., `swmm5-xsect-lean`, upstream git history, or published solver manuals) already solves or documents the exact phenomenon.

## 3. Falsifier Hunt (Stage 1 Anti-Proof-Theater Gate)

Before formalizing anything in Lean:

1. Write a **small exact-rational or Python falsifier** testing the conjectured invariant across boundary cases (zero depth, crown transition, dry beds, extreme aspect ratios, negative/zero denominators).
2. Run a **live reproduction on the unmodified compiled upstream binary** (not a toy re-implementation!).
3. Quantify real-engine impact on at least one realistic input case.

## 4. Brutal "Kill Non-Papers Early" Decision Rules

**HARD KILL (downgrade to Track 1 or drop) if ANY of the following hold:**

- **Hand-written microbenchmark vs. real compiler/engine:** Comparing a naive hand-written loop against an unoptimized baseline or misconfigured build flags rather than the real upstream compiler/engine (`-O3`, matched tolerances, identical hardware).
- **Classical textbook algorithm without a genuine formal invariant or empirical defect:** Re-proving standard textbook algebra (e.g., basic quadratic formula or elementary sorting) with no real solver defect, no nontrivial edge case, and no formal-methods contribution.
- **Negligible impact with zero generality:** Live upstream reproduction shows `< 1%` practical impact **and** zero safety, conservation, or theoretical generality.
- **Refuted conjecture:** The exact-rational falsifier breaks the claimed property — stop and fix the math before opening any Lean file.
- **Already fixed or superseded upstream:** An existing PR, commit, or published paper already resolves the claim.

## 5. Required Stage 0 Output Record

Record a concise triage decision before proceeding:

```markdown
- **Track:** Track 1 | Track 2 | Track 3
- **Target Repo / Engine / Commit:** <owner/repo@sha>
- **Falsifier & Live Repro Status:** PASS / FAIL / N/A (Track 1)
- **Prior-Art Summary (`[F]`/`[S]`/`[U]`):** <verified citations + quarantined DOIs>
- **Kill-Gate Verdict:** PROCEED | DOWNGRADE_TO_TRACK_1 | KILL
```
