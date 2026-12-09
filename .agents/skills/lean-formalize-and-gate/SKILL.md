---
name: lean-formalize-and-gate
description: Author L1 exact-arithmetic Lean 4 (v4.36.0) specs, non-vacuity witnesses, Challenge/Solution separation, comparator.json, SHA256SUMS.txt, bubblewrap --paranoid verification, Tier A SLSA CI, and What Lean Does NOT Prove tables.
---

# Lean Formalize & Gate (`L1` Exact Arithmetic → Tier A SLSA Attestation)

Use this skill for **Track 2** and **Track 3** formalizations. Every domain lives in its own isolated Lean `v4.36.0` package under `domains/<name>/` so freezing one domain never invalidates another domain's `FORMAL_TREE_SHA256`.

## 1. Strict `Challenge/` vs. `Solution/` Separation

Every domain package MUST separate the frozen specification from proofs:

```text
domains/<name>/
├── lean-toolchain               # pinned: leanprover/lean4:v4.36.0
├── lakefile.toml                # isolated package definition
├── lake-manifest.json           # pinned Mathlib / dependency commits
├── FloodLean<Name>/Spec/*.lean  # pure definitions only (FROZEN)
├── Challenge/*.lean             # exact theorem signatures with `sorry` (FROZEN)
├── Challenge.lean               # root import of Challenge/*
├── FloodLean<Name>/Witness/*.lean # MANDATORY non-vacuity witnesses
├── FloodLean<Name>/Proof/*.lean   # zero-sorry proofs of frozen theorems
├── Solution.lean                # root import of Proof/* + Witness/*
├── comparator.json              # exact theorem_names + permitted_axioms
└── spec/
    ├── headline.txt             # theorem, hypothesis bundle, witness triples
    └── SHA256SUMS.txt           # LF-normalized SHA-256 hashes of frozen files
```

### Non-Negotiable Spec Rules
1. **Mandatory non-vacuity witness (`Witness/*.lean`):** Every theorem with nontrivial hypotheses MUST have a concrete proved witness demonstrating that the hypothesis bundle is satisfiable (prevents proving `False → P`).
2. **Allowed axioms only:** `propext`, `Quot.sound`, `Classical.choice`. Zero `sorry`, zero `sorryAx`, zero `axiom`, zero `native_decide`, zero `Lean.ofReduceBool`, zero `implemented_by` / `unsafe` / `partial`.
3. **Blind Back-Translation before proof freeze:** An independent reviewer from a different model family translates `Spec/` + `Challenge/` back to plain math and diffs line-by-line against the real C/C++/Rust/Fortran solver code.
4. **Hard budget cap:** If a proof lane fails `> 3` prover rounds or exceeds `15 min` gate wall-time, pause and escalate to a human maintainer rather than weakening the specification.

## 2. Claim-Ladder Discipline (`L1–L4`)

Declare the exact rung on every theorem and table:

- **`L1` (`Model-Proved`):** Exact real-arithmetic Lean `v4.36.0` theorem passing `GATE_PARANOID=1 bash gate/gate.sh --domain domains/swmm`.
- **`L2` (`Oracle-Tested`):** `L1` + compiled-engine differential/unit tests matching the frozen spec.
- **`L3` (`Trace-Replayed`):** `L2` + exact rational execution traces replayed through `lean --run`.
- **`L4` (`Float-Verified`):** `L1` + machine-checked IEEE-754 floating-point error bounds. When targeting `L4`, leverage Lean `v4.36.0` `Init.Data.Float.Model` and/or `FloatLib` (`arXiv:2609.19352`) rather than hand-waving rounding error.

## 3. Running the 7-Step Gate & Tier A SLSA Attestation

1. **Freeze hashes:** Update `domains/<name>/spec/SHA256SUMS.txt` (LF-normalized) and `domains/<name>/comparator.json` with every frozen theorem name.
2. **Tier B (local fast witness — always set `GATE_PARANOID=1` for direct `gate.sh` calls and pass `domains/<name>`, e.g. `domains/swmm`, never bare `swmm`):**
   ```bash
   GATE_PARANOID=1 bash gate/gate.sh --domain domains/swmm
   # or via native Linux bubblewrap wrapper / Docker (paranoid enabled by default):
   bash gate/runners/local_bwrap.sh --domain domains/swmm
   bash gate/runners/docker.sh --domain domains/swmm
   ```
   Confirm `GATE_SH_VERSION=2`, `mode=bubblewrap`, `rebuilt=1`, `0` `Sandbox disabled` warnings, `leanchecker` pass, and `lake comparator --paranoid` (5 independent kernel implementations, 6 checks) pass.
3. **Tier A (required for public PRs, releases, and papers):** Run `.github/workflows/verify-domain.yml` on GitHub Actions Linux (`ubuntu-24.04`) with `bubblewrap --paranoid` and `actions/attest-build-provenance@v2` (SLSA Build Provenance). Public label: **`KERNEL-VERIFIED (EXACT ARITHMETIC)`** (`TIER A — PUBLIC ATTESTED`).

## 4. Mandatory `"What Lean Does NOT Prove"` Table

Copy and customize this table into every domain `README.md`, Track 2 PR, and Track 3 paper:

| Aspect | Covered by `L1` Lean Proof? | Companion Evidence / Scope Note |
| :--- | :---: | :--- |
| IEEE-754 floating-point rounding & cancellation | No | `L2` compiled-engine tests (or `L4` via `Init.Data.Float.Model` / `FloatLib`) |
| Guard tolerances & floor clamps (`FUDGE`, `MinRouteStep`, wet/dry cutoffs) | No (outside modeled branch) | Explicit hypothesis boundary + `L2` boundary unit tests |
| Unmodeled solver branches & outer nonlinear loops | No | Stage 2 Blind Back-Translation diff against engine source |
| Convergence on arbitrary real-world meshes | No | Stage 4 empirical `ledger.json` (all runs disclosed) |
| Physical validation, PE seal, or regulatory approval | No | Out of scope for ASME V&V 20 / NASA-STD-7009B Code Verification |
