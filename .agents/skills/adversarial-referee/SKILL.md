---
name: adversarial-referee
description: Run a fresh-context, cross-family adversarial review (Builder Family A != Referee Family B) with independent recomputation, zero-overclaim checks, BLOCKER/MAJOR/MINOR severity ledger, ACCEPT/REVISE/REJECT verdict, and structured review-receipt JSON.
---

# Adversarial Referee — Fresh-Context Cross-Family Audit

Use this skill before merging any **Track 2** PR or submitting any **Track 3** manuscript. The referee acts as an uncompromising hostile reviewer whose goal is to find real mathematical, empirical, code-fidelity, or citation flaws **before** external maintainers or journal referees see them.

## 1. Non-Negotiable Independence Rules

1. **Cross-family separation:** The referee MUST belong to a different model family from the builder/prover/author:
   ```text
   Builder Family A  !=  Referee Family B  !=  Deterministic Kernel
   ```
   - *Default reference pairing:* **Anthropic Claude (`Fable`)** auditing work built by **Google Gemini (`Neon`)** (or reversed / substituted with any independent model family in `.floodlean.site.toml`).
2. **Fresh context:** Launch the referee with **zero shared chain-of-thought or persuasive builder chat history**. Supply only the repository diff, frozen Lean specs, raw logs, manuscript, and review rubric.
3. **Audit EVERY touched file:** Never skip ported files, C++/Python bindings, test harnesses, or generated tables. Any untouched-in-review modified file is an automatic `BLOCKER`.

## 2. Mandatory Audit Checklist

1. **Blind Back-Translation (Track 2/3 Lean specs):** Read `Spec/*.lean` and `Challenge/*.lean` first, translate back to plain mathematical equations, and diff line-by-line against the real solver source code. Flag any hidden hypothesis strengthening, missing guard branch, or missing `Witness/` non-vacuity proof as `BLOCKER`.
2. **Independent Recomputation:** Independently recompute at least 3 key numerical figures (speedups, error deltas, mass-balance residuals, theorem counts, percentages) directly from raw logs (`SHA256SUMS.txt`). Any unlogged or mismatched number is a `BLOCKER`.
3. **Zero-Overclaim & Scope Audit:**
   - Confirm **`KERNEL-VERIFIED (EXACT ARITHMETIC)`** and explicit **`L1–L4`** badges on every theorem/table.
   - Confirm explicit **"What Lean Does NOT Prove"** table is present and accurate.
   - Flag any retired blanket-endorsement wording, FEMA/regulatory/PE approval overclaim, or unsubstantiated priority/novelty claim as `BLOCKER`.
4. **Negative-Result & Parity Audit:** Check whether unfavorable cases were omitted, whether legacy/v6 or CPU/GPU paths stay in parity, and whether edge cases (zero, NaN, overflow, dry bed) are covered.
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

## 4. Structured Review-Receipt JSON

Emit a machine-checkable receipt verified by `python scripts/pre_pr_check.py --review-receipt <path>`:

```json
{
  "schema": 1,
  "reviewed_commit": "<git-sha>",
  "builder_family": "google-gemini",
  "builder_model": "gemini-neon",
  "reviewer_family": "anthropic-claude",
  "reviewer_model": "claude-fable",
  "fresh_context": true,
  "verdict": "ACCEPT",
  "open_blockers": 0,
  "open_majors": 0,
  "open_minors": 0,
  "independent_recomputations": ["<metric-1>", "<metric-2>", "<metric-3>"],
  "files_reviewed": ["<path-1>", "<path-2>"]
}
```
