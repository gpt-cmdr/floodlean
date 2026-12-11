# FloodProofs Domain: `domains/taudem` (Stub)

**Status:** Planned domain pack (Stage 0–1).

## Planned Scope

Standalone Lean `v4.36.0` package for TauDEM and terrain-routing numerical invariants:

- **`D-Infinity` / `D8` flow-direction invariants:** Facet angle bounds, partition-of-unity flow proportions, and single- vs. double-precision boundary behavior (`L1` / `L4`).
- Isolated `lakefile.toml`, `comparator.json`, `spec/SHA256SUMS.txt`, and `FORMAL_TREE_SHA256` independent of all other FloodProofs domains.

## What Lean Does NOT Prove

Future `L1` proofs will cover exact mathematical terrain-routing definitions only — not DEM measurement accuracy, watershed physical validation, or regulatory approval.
