# FloodProofs Domain: `domains/hecras` (Stub)

**Status:** Planned public domain pack (Stage 0–2 staging).

## Planned Scope

Standalone Lean `v4.36.0` package for open subgrid 2D semi-implicit hydraulic solver and hydraulic-table invariants:

- Symmetric Stieltjes / M-matrix edge-weight assembly, Casulli-style monotone Newton well-posedness, safeguarded inexact Newton convergence, and hypsometric storage-table bounds.
- Isolated `lakefile.toml`, `comparator.json`, `spec/SHA256SUMS.txt`, and `FORMAL_TREE_SHA256` independent of `domains/swmm/` and all other FloodProofs domains.

## What Lean Does NOT Prove

Future `L1` proofs will cover exact real-arithmetic mathematical abstractions of semi-implicit subgrid solvers only — not proprietary software internals, floating-point rounding, physical validation, or FEMA/USACE regulatory approval.
