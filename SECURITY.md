# Security Policy

## Scope

FloodProofs's (formerly FloodLean) security boundary covers:

1. **Verification gate & sandbox integrity (`gate/`):** Escape from `bubblewrap` (`bwrap --unshare-all`) or container isolation, bypass of `lake comparator --paranoid` / `leanchecker` / axiom checks, or forging of `FORMAL_TREE_SHA256` / SLSA provenance receipts.
2. **Pre-PR & CI scripts (`scripts/`, `.github/workflows/`):** Command injection, untrusted PR code execution with elevated token permissions, or supply-chain tampering in GitHub Actions workflows.
3. **Leak-scanner evasion:** Missed patterns that allow credentials or private infrastructure metadata into public repositories.

*Note:* FloodProofs theorems carry the label **`KERNEL-VERIFIED (EXACT ARITHMETIC)`** (mathematical code verification only) and are never a substitute for licensed Professional Engineer (P.E.) hydraulic validation or regulatory review. Hydraulic modeling limitations should be reported as normal GitHub issues rather than security vulnerabilities.

## Reporting a Vulnerability

Please **do not** open a public GitHub issue for suspected security or sandbox-bypass vulnerabilities. Instead:

1. Use GitHub's **Private Vulnerability Reporting** on [`gpt-cmdr/floodproofs`](https://github.com/gpt-cmdr/floodproofs) (Security → Advisories → Report a vulnerability), **or**
2. Contact the maintainer (`@gpt-cmdr`) through [CLB Engineering Corporation](https://clbengineering.com/).

Please include:
- A minimal reproducer (script, workflow, or Lean file)
- Affected commit SHA or release tag
- Expected vs. observed behavior

We aim to acknowledge reports within 5 business days and coordinate a fix before public disclosure.
