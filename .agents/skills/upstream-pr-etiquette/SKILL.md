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
