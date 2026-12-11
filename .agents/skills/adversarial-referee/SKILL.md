---
name: adversarial-referee
description: Run a fresh-context, cross-family adversarial review (Builder Family A != Referee Family B) routed around the claimant, with blind failure-mode lanes R-A to R-F, R-0 statement-alone re-derivation and negation attempt, first_unjustified_step location, independent recomputation, zero-overclaim checks, BLOCKER/MAJOR/MINOR severity ledger, ACCEPT/REVISE/REJECT verdict, loop-saturation Human Handover Memo, and structured review-receipt JSON (schema 1 or 2).
---

# Adversarial Referee — Fresh-Context Cross-Family Audit (FloodProofs v2.2)

Use this skill before merging any **Track 2** PR or submitting any **Track 3** manuscript. The referee acts as an uncompromising hostile reviewer whose goal is to find real mathematical, empirical, code-fidelity, or citation flaws **before** external maintainers or journal referees see them.

## 1. Non-Negotiable Independence Rules

1. **Cross-family separation:** The referee MUST belong to a different model family from the builder/prover/author:
   ```text
   Builder Family A  !=  Referee Family B  !=  Deterministic Kernel
   ```
   - *Default reference pairing:* **Anthropic Claude** auditing work built by **Google Gemini** (or reversed / substituted with any independent model family in `.floodlean.site.toml`).
2. **Fresh context, routed around the claimant:** Launch every referee with **zero shared chain-of-thought or persuasive builder chat history**. Supply only the repository diff, frozen Lean specs, raw logs, control results, manuscript, and review rubric — never the builder's rationale or confidence statements. Referees are **blind to each other** until all have filed.
3. **Audit EVERY touched file:** Never skip ported files, C++/Python bindings, test harnesses, or generated tables. Any untouched-in-review modified file is an automatic `BLOCKER`.

## 1a. Failure-Mode Lanes (Replace the Single Generic "Check This")

For every **Track 2** merge and every candidate flagged *extraordinary* under the Epistemic Contract ([`AGENTS.md`](../../../AGENTS.md) §1.7), dispatch **separate** referee instances, each assigned exactly one lane and blind to the others and to the builder. Never ask a referee to "check the PR". *(Adapted from the blind, failure-mode-specific reviewers reported in Alpöge & Furman, arXiv:2608.13637, App. B.3 and B.6; the lane partition below is a FloodProofs engineering adaptation.)*

| Lane | Single failure mode it owns | Must produce |
| :-- | :--- | :--- |
| `R-A` Spec fidelity | `Spec/` + `Challenge/` ≠ solver source (hidden strengthening, missing guard branch, wrong units/types, vacuous hypotheses, Lean total-function conventions such as `x / 0 = 0`, **abstract placeholders and skipped branches hiding unmodeled behaviour**) | Blind back-translation diff; `pp.all` statement read-through; verdict on vacuity; **line-by-line audit of the `Spec/` Abstraction & Placeholder Ledger** ([`lean-formalize-and-gate`](../lean-formalize-and-gate/SKILL.md) §1 rule 8) |
| `R-B` Wet/dry & positivity | Clamps, floors, dry-cell masking, artificial volume | Result on `C2`, `C3`; every-step mass-balance audit |
| `R-C` Regime & structure branches | Branch-boundary discontinuity, non-monotone ratings, reversing flow | Result on `C4`, `C5`; left/right-limit table at each threshold |
| `R-D` Float & tolerance | Float vs. exact gap, tolerance gaming, FMA/subnormal | Result on `C6`; tolerance-parity check (`stage0-triage` §1.5) |
| `R-E` Stability & timestep | Limiter bypass, μ/CFL hypotheses, restart drift | Result on `C1`, `C7`, `C8`; explicit hypothesis list for any stability claim |
| `R-F` Evidence & numbers | Unlogged/mismatched numbers, selection of favourable decks, undisclosed best-of-N | `>= 3` recomputations from raw logs; deck-selection audit against the Campaign Ledger |

Small PRs may merge lanes, but **`R-A` is never merged with another lane**.

**`R-A` ledger audit (placeholder blindness).** Lean finds defects only in what is modeled, never in what is left as an abstract parameter or skipped branch. `R-A` MUST (1) confirm each `Spec/` header carries an Abstraction & Placeholder Ledger, (2) independently `grep` the solver source for abstract inputs, `continue` guards, and startup/boundary overrides the ledger omits, and (3) raise a `MAJOR` for any abstract placeholder lacking a paired `L2` boundary probe. A missing ledger is a `BLOCKER`. `R-E` additionally checks that each `L1` sign or monotonicity theorem has its paired step-magnitude `L2` probe and a `C8` result.

## 1b. Independent Re-Derivation (`R-0`) & Negation Attempt

After the lanes clear, dispatch one more **fresh** instance given **only** the frozen statement (theorem signature + `Spec/` definitions, or the plain-language invariant + control set) and **none** of the builder's files. It must:

1. **Re-derive** the key invariant, or reproduce the key number, by its own route (statement-alone reproof for critical claims). Disagreement with the builder → `BLOCKER` until resolved by computation or a human expert.
2. **Attempt the negation** within a bounded budget: try to prove the negated statement, or construct a concrete counterexample instance (an adversarial deck, an exact-rational input, or a Lean term). A counterexample found → `BLOCKER` and the claim returns to `REFUTED`. *(Inspired by the negation transitions Aristotle adds to every search goal so it can disprove as well as prove, Harmonic, arXiv:2510.01346.)*

`R-0` is required for every schema-2 receipt.

## 2. Mandatory Audit Checklist

0. **Locate the first unjustified step yourself** before reading the builder's `first_unjustified_step`, then compare. If the builder's named step is *later* than yours, record a `MAJOR` ("weakest joint mis-located"). Record your located step in the receipt's `first_unjustified_step` field.
1. **Blind Back-Translation (Track 2/3 Lean specs):** Read `Spec/*.lean` and `Challenge/*.lean` first, translate back to plain mathematical equations, and diff line-by-line against the real solver source code. Flag any hidden hypothesis strengthening, missing guard branch, or missing `Witness/` non-vacuity proof as `BLOCKER`.
2. **Independent Recomputation:** Independently recompute at least 3 key numerical figures (speedups, error deltas, mass-balance residuals, theorem counts, percentages) directly from raw logs (`SHA256SUMS.txt`). Any unlogged or mismatched number is a `BLOCKER`.
3. **Zero-Overclaim & Scope Audit:**
   - Confirm **`KERNEL-VERIFIED (EXACT ARITHMETIC)`** and explicit **`L1–L4`** badges on every theorem/table.
   - Confirm explicit **"What Lean Does NOT Prove"** table is present and accurate.
   - Flag any retired blanket-endorsement wording, FEMA/regulatory/PE approval overclaim, or unsubstantiated priority/novelty claim as `BLOCKER`.
4. **Negative-Result, Control & Parity Audit:** Re-run at least one named control (`C1–C8`) and confirm no `FALSELY-CLEARED` result. Check the Campaign Ledger denominators and best-of-N disclosure, whether unfavorable cases were omitted, whether legacy/v6 or CPU/GPU paths stay in parity, and whether edge cases (zero, NaN, overflow, dry bed) are covered.
5. **Citation & Hygiene Audit:** Confirm `scripts/leak_scan.py` = `0` hits, DCO `Signed-off-by:` present, and (for Track 3) `scripts/verify_citations.py --live` = `0` unresolved/mismatched DOIs and `scripts/check_claim_map.py` = `0` errors.

## 3. Severity Ledger & Verdict Rules

Classify every finding strictly:

- **`BLOCKER`:** Soundness flaw, vacuous/unfaithful spec, failing test, unlogged/wrong number, broken DOI, leaked internal info, unreviewed modified file, or missing `"What Lean Does NOT Prove"` table.
- **`MAJOR`:** Significant ambiguity, incomplete edge-case test, missing caveat disclosure, or unclear methodology step.
- **`MINOR`:** Editorial polish, naming clarity, or non-blocking formatting improvement.

**Verdict Gate:**
- **`ACCEPT`:** Allowed **only** when `open_blockers == 0` AND `open_majors == 0`.
- **`REVISE`:** Any open `BLOCKER` or `MAJOR` requiring targeted remediation and a fresh re-audit.
- **`REJECT`:** Fundamental mathematical flaw, refuted hypothesis, or non-paper failing Stage 0/1 kill criteria.

## 3a. Loop Saturation & Outward Handover

Internal review is a loop with diminishing returns; the responsible end-state is handing the result outward. *(Adapted from the "stop when the loop saturates" practice reported in Alpöge & Furman, arXiv:2608.13637, App. B.6; the thresholds below are FloodProofs choices.)* Declare **`SATURATED`** when any of the following holds:

- **Two quiet passes:** two consecutive fresh, lane-assigned review passes add **zero** new `BLOCKER`/`MAJOR` findings and do not change the claim, **and** `R-0` agrees; or
- **Irreducible disagreement:** two lanes or reviewers disagree on a point that no further in-house computation can settle (e.g. whether a gap is "minor"); or
- **Budget cap:** the existing hard cap (`> 3` prover rounds or `> 15 min` gate wall-time, [`lean-formalize-and-gate`](../lean-formalize-and-gate/SKILL.md) §1 rule 4) or the campaign's review budget is reached.

On `SATURATED`, **stop iterating** and emit a **Human Handover Memo** (≤ 1 page) to a named domain expert or upstream maintainer:

```markdown
### Human Handover Memo — <candidate ID>
- **Claim (exact statement + status word):**
- **What survived:** controls (ID → result), lanes cleared, R-0 route + negation attempt, kernel receipt (if any)
- **First unjustified step (current):**
- **Open disagreements / residual uncertainty:**
- **What we did NOT check / What Lean Does NOT Prove:**
- **Ledger denominators:** candidates tried / dropped / surviving in this campaign; best-of-N
- **Specific question for the expert:**
```

Never continue internal passes after saturation to "build confidence": repeated passes by similar models do not add independent evidence. A saturated claim's status becomes `HANDED-OVER (HUMAN EXPERT)` — it is **not** upgraded by the handover itself.

## 4. Structured Review-Receipt JSON

Emit a machine-checkable receipt verified by `python scripts/pre_pr_check.py --review-receipt <path>`. **Schema 1** (below) remains valid for Track 1 and legacy receipts:

```json
{
  "schema": 1,
  "reviewed_commit": "<git-sha>",
  "builder_family": "google-gemini",
  "builder_model": "<builder-model-id>",
  "reviewer_family": "anthropic-claude",
  "reviewer_model": "<reviewer-model-id>",
  "fresh_context": true,
  "verdict": "ACCEPT",
  "open_blockers": 0,
  "open_majors": 0,
  "open_minors": 0,
  "independent_recomputations": ["<metric-1>", "<metric-2>", "<metric-3>"],
  "files_reviewed": ["<path-1>", "<path-2>"]
}
```

**Schema 2** (required for Track 2 merges and extraordinary claims; a strict superset of schema 1):

```json
{
  "schema": 2,
  "reviewed_commit": "<git-sha>",
  "builder_family": "google-gemini",
  "reviewer_family": "anthropic-claude",
  "fresh_context": true,
  "lanes": {
    "R-A": {"verdict": "CLEAR", "open_blockers": 0, "open_majors": 0},
    "R-B": {"verdict": "CLEAR", "controls": {"C2": "NOT-CLEARED", "C3": "FLAGGED"}},
    "R-0": {"rederived": true, "route": "<one-line description>", "agrees": true,
            "negation_attempted": true, "counterexample_found": false}
  },
  "first_unjustified_step": "<as located by the referee, or 'None' with citations>",
  "controls_rerun": ["C2", "C4"],
  "review_passes": 3,
  "new_findings_last_pass": 0,
  "saturation": "NOT_REACHED",
  "verdict": "ACCEPT",
  "open_blockers": 0,
  "open_majors": 0,
  "independent_recomputations": ["<metric-1>", "<metric-2>", "<metric-3>"],
  "files_reviewed": ["<path-1>"]
}
```

Schema-2 checks enforced by `scripts/pre_pr_check.py` (in addition to every schema-1 check): non-empty `first_unjustified_step`; a `lanes` object whose keys are drawn from `R-A`…`R-F` and `R-0`, containing `R-A` and `R-0` (each an object, never `null`); every `R-A`…`R-F` lane `verdict == "CLEAR"`; `R-0` with `rederived == true`, `agrees == true`, `negation_attempted == true`, and `counterexample_found == false`; control results (top-level or inside any lane including `R-0`) drawn from `FLAGGED` / `NOT-CLEARED` / `N/A: <reason>` (a bare `N/A`, an empty `controls` map, or any `FALSELY-CLEARED` fails); an `R-E` lane must carry a `C8` result; `saturation` (if present) one of `NOT_REACHED` / `SATURATED_HANDOVER`; `review_passes` / `new_findings_last_pass` (if present) non-negative integers; `SATURATED_HANDOVER` never pairs with an accepted verdict. Any other `schema` value is rejected. Track 2 merges run `pre_pr_check.py --min-receipt-schema 2` (a receipt without `"schema"` then fails instead of silently downgrading to schema 1) and add `--require-c8` for stability or timestep claims. Bare model codenames count as their vendor's family (see `canonical_model_family` in `scripts/pre_pr_check.py`).
