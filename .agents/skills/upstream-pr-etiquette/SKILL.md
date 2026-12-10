---
name: upstream-pr-etiquette
description: Prepare minimal, respectful upstream PRs with strict CLA/DCO discipline, zero-leak scans, honest before/after benchmark and caveat tables, zero fabricated review claims against untouched base code, and clean human+agent handoff.
---

# Upstream PR Etiquette & Maintainer Handoff

Use this skill before opening or updating any pull request on an external or community repository (Track 1 or Track 2). Upstream maintainers donate their review time — earn their trust with small diffs, verified facts, and zero hype.

## 1. Minimal Scope & Pre-Flight Checks

1. **Check repository status first:** Confirm the target repository is active (not archived), read `CONTRIBUTING.md`, check any project-specific AI-tooling policy, and inspect the default branch and recent commit style.
2. **Keep diffs small and cohesive:** For unsolicited upstream PRs, target `< 250` lines of focused functional change (or split cleanly into independent PRs). Never bundle unrelated formatting sweeps, drive-by refactors, or private research notes.
3. **Never fabricate review claims against untouched base code:** Only attribute bugs, defects, or performance deltas that were **actually reproduced on the unmodified base commit** with saved logs. Never speculate about bugs in files you did not inspect or test.

4. **Mandatory `CITATION.cff` check — lock the canonical name:** Before naming any upstream project in a PR, paper, or note, read its `CITATION.cff` **verbatim** and lock its canonical project name and preferred citation. Use that exact name everywhere, and describe merged PRs accurately as *contributions merged into* that project — never as a fork, a rewrite, or a rebrand. If no `CITATION.cff` exists, use the name in the project's own README/license header and record that fallback.
5. **Independent upstream PRs, sibling-aware:** When Stage 0 finds a defect in one operator, the sibling matrix ([`stage0-discovery`](../stage0-discovery/SKILL.md) §2a) may list several defective operators; still ship each as its **own small, independent PR**.

## 1a. Maintainer-Review-Data Consent Gate (`MAINTAINER-ATTRIBUTION-HOLD`)

Numbers, diagnostics, or design trade-offs that **originate in an upstream maintainer's PR review** (a requested sweep, a measured residual, a design argument, a rejected approach) belong to that maintainer's contribution until they say otherwise.

1. **Tag** every such item in notes, `CLAIM_MAP.md`, and drafts as **`MAINTAINER-ATTRIBUTION-HOLD`**, with the PR/comment link and date.
2. **Hold** every tagged item strictly out of any external journal or preprint (including arXiv) submission until the maintainer gives **explicit written consent** on attribution and co-authorship; record the consent (who, when, scope) beside the tag. Public PR threads remain public, but reusing their data in a paper is a separate act requiring consent.
3. **Release** the tag only by recording that consent; never infer it from silence, a merged PR, or a friendly comment.
4. A draft that still contains an unreleased `MAINTAINER-ATTRIBUTION-HOLD` item may live as a self-published living technical report, but is not eligible for formal submission ([`paper-claim-map-and-pdf`](../paper-claim-map-and-pdf/SKILL.md) §0).

## 2. CLA, DCO & AI-Use Transparency

- **DCO (`Signed-off-by:`):** Always commit with `git commit -s` using a valid contributor identity.
- **CLA Hard Stop:** **Never** auto-sign a Contributor License Agreement (CLA) on a human's behalf. If an upstream repo requires a CLA, stop and obtain explicit human maintainer sign-off first.
- **Concise AI disclosure:** Include a brief, honest 1–2 line disclosure stating which AI tools assisted (and that every touched line was compiled, tested, and reviewed by the submitter). Never hide AI assistance, and never spam maintainers with verbose AI logs.

## 3. Zero-Leak & Pre-PR Hygiene

Run before pushing any branch:

```bash
python scripts/pre_pr_check.py
```

Verify:
- `scripts/leak_scan.py` = `0` hits (zero internal hostnames, zero local drive paths, zero private repo URLs or credentials, zero retired blanket-endorsement words).
- Every commit ahead of base carries `Signed-off-by:`.
- Zero links to private repositories or internal-only portals in the PR description or code comments.

## 4. Honest Before/After Benchmark & Caveat Tables

Every numerical or performance PR description MUST include:

1. **Reproducible Before / After Table:** Exact command, compiler/runtime versions, matched tolerances, sample size, and both positive AND neutral/negative rows (zero cherry-picking).
2. **Explicit Scope & Limitations:** For Track 2 PRs citing Lean proofs, state **`KERNEL-VERIFIED (EXACT ARITHMETIC)`**, the `L1–L4` rung, a link to the public Tier A SLSA attestation, and a compact **"What Lean Does NOT Prove"** block.
3. **Output-Difference Disclosure:** If the fix changes numerical outputs on existing inputs, quantify the expected difference transparently so maintainers and downstream users can assess impact.

## 5. Respectful Human + Agent Handoff

Make review effortless for both human maintainers and collaborating review agents:

- Provide an inline-review-ready PR summary (what changed, why, how to verify in 1 command, and exact files touched).
- If accompanied by a Track 3 technical note, provide a 1-click PDF link and `REVIEW_GUIDE.md` clearly marked **"Pre-Submission Draft — Co-Author Consent Required"**.
- Wait for explicit human consent before posting external comments, merging, or submitting to any third-party venue.
