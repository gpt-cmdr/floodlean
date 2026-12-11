---
slug: zero-friction-preprints-for-coding-agents
title: Zero-Friction Preprints Built for Coding Agents (and Why AI Assistance Is Never a Strike)
category: editorial
date: 2026-12-11
read_minutes: 5
badge: SUBMISSION MODEL
summary: Why flood researchers should not fight LaTeX templates to share a 200-line reproducer or Lean proof, and how our GitHub-native screening workflow keeps friction low while keeping quality high.
pull_quote: Whether AI wrote the code, docs, or tests is never a strike against posting. What matters is whether the claims match the attached evidence.
anchored: submit.html | Submit Your Work | One prompt for your coding agent · 24-hour Review Panel answer | info ; screening.html | Screening Rules | Two independent model families + human editor + Option A default | human ; collab.html | Collaborate on FloodProofs | Right of reply for engine maintainers and open-source software welcome | ok
---

Most flood-science breakthroughs do not start as a 25-page formatted journal manuscript. They start as a failing culvert reproducer, a 90-line Python parity check, a Lean 4 proof of a unit-hydrograph conservation identity, or an open-source Rust crate that speeds up terrain preprocessing without drifting from the reference engine.

Historically, sharing that work meant either dropping it in an unindexed repository where nobody could verify its scope, or spending three weekends wrestling with LaTeX formatting and paywalled peer-review queues just to share a concrete, reproducible finding.

## Ask only for the work itself

We designed [FloodProofs Preprints](https://github.com/gpt-cmdr/floodproofs-preprints) around a single rule: **the only thing required from an author is the work itself, on a flood-science topic.**

- A single `.lean` file is a complete submission; no prose manuscript is required.
- A short Markdown note with a reproducible table or differential probe is a complete submission.
- An open-source flood-science software repository — including projects built with LLM assistance — is a first-class submission (`type: software`), where the public `https://` repository URL is enough to start.
- Optional fields (`CLAIM_MAP.md`, `references.bib`, pinned commit SHAs, test commands) stay optional. Leaving out what you do not have is always preferred over inventing boilerplate.

## Built for your coding agent to open the pull request

Instead of building a bespoke upload portal with twenty mandatory dropdowns, submissions flow directly through GitHub pull requests. You copy one short prompt from [/submit](../submit.html) into your coding agent; the agent clones the preprints repository, packs only the files you already have, runs the offline checks (`tools/check_submission.py`), shows you anything it was unsure about, asks how you want to be credited (real name, handle, or anonymous), and opens the PR only after you approve.

On GitHub, free public CI runners execute the read-only floor checks, reference verification, and clean-room Lean 4 replay — and a zero-checkout sticky bot posts the exact check table directly onto your pull request.

## Why Option A revision rounds are the default

When automated checks pass, the FloodProofs Review Panel screens the submission using AI reviewers from at least two independent model families alongside a human editor.

If a screener spots a concrete blocker — for example, a prose sentence that overstates what a Lean model covers, or a table whose input file was left out — we default to **Option A**: one low-friction revision round with an explicit, agent-actionable checklist directly in the PR thread. You can hand that checklist straight back to your coding agent, push one clean commit to the same pull request, and get a fresh rescreen without restarting from scratch.

> Whether AI wrote the code, docs, or tests is never a strike against posting. What matters is whether the claims match the attached evidence.

Transparency beats gatekeeping. Disclose how AI helped, attach the code or proof that backs the claim, state plainly what the work does *not* prove, and let the verification artifacts speak for themselves.
